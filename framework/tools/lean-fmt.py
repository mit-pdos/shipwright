#!/usr/bin/env python3
'Reformat Lean files to lines of at most 80 columns, changing only layout.'

import argparse
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

WIDTH = 80

OPEN = set("([{⟨⦃⟦")
CLOSE = set(")]}⟩⦄⟧")

BLOCK_KW = {"by", "do", "then", "else", "·", ".", "calc", "with", "where",
            "=>", "from", "fun", "λ", "finally"}
OPENERS = {"by", "do", "then", "else", "·", "calc", "with", "where", "=>",
           "finally"}
COMBINATORS = {"decreasing_by", "all_goals", "any_goals", "repeat", "repeat'",
               "try", "focus", "first", "iterate", "classical", "on_goal",
               "case", "next", "conv", "trans", "constructor", "skip"}
NO_JOIN_START = {"|", "·", ".", "_", "where", "deriving", "termination_by",
                 "decreasing_by", "with", "then", "else", "let", "have",
                 "haveI", "letI", "show", "suffices", "calc", "match", "open",
                 "set_option", "case", "next", "<;>", "omit", "include",
                 "instance", "theorem", "lemma", "def", "abbrev", "example",
                 "structure", "inductive", "class", "namespace", "section",
                 "end", "variable", "universe", "mutual", "private",
                 "protected", "noncomputable", "partial", "unsafe", "import",
                 "attribute", "@[", "for", "unless", "return", "if"}
LETS = {"let", "have", "haveI", "letI", "show", "suffices", "obtain"}
BAD_LINE_END = {"fun", "λ", "∀", "∃", "∃!", "@", "←", "¬", "↑", "!", "at",
                "only", "using", "with", "Σ", "Π", "∑", "∏"}
BAD_LINE_START = {",", ":", ":=", "=>", "→", "↔", "∧", "∨", "=", "≠", "<;>",
                  "|>.", "<|", "|>", "∘", "+", "*", "++", "-", "/", "≤", "<",
                  "≥", ">", "∣", "×", "⊢", "by", "then", "else", "do", "∈",
                  "∉", "⊆", "∪", "∩", "\\", ";", "$", "%", "with", "<$>",
                  "<*>", ">>=", "^", "&&", "||", "↦"}
GOOD_LINE_END = {",": 12, ";": 12, ":=": 8, "→": 10, "↔": 10, "∧": 10,
                 "∨": 10, "=": 6, "<;>": 6, "≠": 5, "≤": 5, "<": 4, "++": 4,
                 "+": 4, "|>": 4, "<|": 4, "$": 4, ":": 4, "=>": 4, "∘": 3,
                 "&&": 4, "||": 4, "↦": 4, "×": 3}

IDENT_CHAR = re.compile(r"[\w'!?₀-₉ₐ-ₜᵢ-ᵪⱼ.]")
CHAR_LIT = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")

class Tok:
    __slots__ = ("kind", "text", "line", "col", "endline")

    def __init__(self, kind, text, line, col):
        self.kind = kind
        self.text = text
        self.line = line
        self.col = col
        self.endline = line + text.count("\n")

    def __repr__(self):
        return f"Tok({self.kind},{self.text!r},{self.line}:{self.col})"

def lex(src):
    toks = []
    i, n = 0, len(src)
    line, linestart = 0, 0
    while i < n:
        c = src[i]
        col = i - linestart
        if c == "\n":
            line += 1
            linestart = i + 1
            i += 1
            continue
        if c in " \t\r":
            i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            toks.append(Tok("lcomment", src[i:j], line, col))
            i = j
            continue
        if src.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/-", j):
                    depth += 1
                    j += 2
                elif src.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            kind = "bcomment"
            t = Tok(kind, src[i:j], line, col)
            toks.append(t)
            for k in range(i, j):
                if src[k] == "\n":
                    line += 1
                    linestart = k + 1
            i = j
            continue
        if c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j = min(j + 1, n)
            t = Tok("str", src[i:j], line, col)
            toks.append(t)
            for k in range(i, j):
                if src[k] == "\n":
                    line += 1
                    linestart = k + 1
            i = j
            continue
        if c == "'" and (i == 0 or not IDENT_CHAR.match(src[i - 1])):
            m = CHAR_LIT.match(src, i)
            if m:
                toks.append(Tok("char", m.group(0), line, col))
                i = m.end()
                continue
        if c in OPEN or c in CLOSE:
            toks.append(Tok("open" if c in OPEN else "close", c, line, col))
            i += 1
            continue
        j = i
        while j < n:
            d = src[j]
            if d in " \t\r\n\"" or d in OPEN or d in CLOSE:
                break
            if src.startswith("--", j) or src.startswith("/-", j):
                break
            if d == "«":
                k = src.find("»", j)
                j = n if k < 0 else k + 1
                continue
            j += 1
        toks.append(Tok("word", src[i:j], line, col))
        i = j
    return toks

class Code:

    def __init__(self, chunks, gaps, indent, comment=None):
        self.chunks = chunks
        self.gaps = gaps
        self.indent = indent
        self.comment = comment
        self.chain = None
        self.cont = False
        self.stmt = None
        self.mode = None
        self.sig = False
        self.carry = None
        self.floor = None

    def chunk_text(self, i):
        return "".join(t.text for t in self.chunks[i])

    def render(self):
        s = " " * self.indent
        for i in range(len(self.chunks)):
            if i:
                s += " " * self.gaps[i]
            s += self.chunk_text(i)
        if self.comment is not None:
            s += (" " if self.chunks else "") + self.comment
        return s

    def first(self):
        return self.chunks[0][0].text

    def words(self):
        return [t for ch in self.chunks for t in ch]

    def content_indent(self):
        if len(self.chunks) > 1 and self.chunk_text(0) in ("·", "."):
            return self.indent + len(self.chunk_text(0)) + self.gaps[1]
        return self.indent

class Verbatim:
    def __init__(self, lines):
        self.lines = lines

    def render_lines(self):
        return self.lines

class Blank:
    pass

def build(src):
    lines = src.split("\n")
    toks = lex(src)
    byline = {}
    for t in toks:
        byline.setdefault(t.line, []).append(t)
    items = []
    ln = 0
    nlines = len(lines)
    while ln < nlines:
        ts = byline.get(ln, [])
        if not ts:
            if lines[ln].strip():
                items.append(Verbatim([lines[ln]]))
            else:
                items.append(Blank())
            ln += 1
            continue
        last = ts[-1]
        if last.endline > ln:
            if len(ts) == 1 and last.kind == "bcomment" and \
                    lines[last.endline].rstrip().endswith("-/") and \
                    not byline.get(last.endline):
                items.append(BlockComment(lines[ln:last.endline + 1],
                                          last.col))
            else:
                items.append(Verbatim(lines[ln:last.endline + 1]))
            ln = last.endline + 1
            continue
        if len(ts) == 1 and ts[0].kind == "lcomment":
            items.append(LineComment(ts[0].col, ts[0].text))
            ln += 1
            continue
        if len(ts) == 1 and ts[0].kind == "bcomment":
            items.append(BlockComment([lines[ln]], ts[0].col))
            ln += 1
            continue
        comment = None
        if ts[-1].kind == "lcomment":
            comment = ts[-1].text
            ts = ts[:-1]
        chunks, gaps = [], []
        prev_end = None
        for t in ts:
            if prev_end is not None and t.col == prev_end:
                chunks[-1].append(t)
            else:
                gaps.append(0 if prev_end is None else t.col - prev_end)
                chunks.append([t])
            prev_end = t.col + len(t.text)
        items.append(Code(chunks, gaps, ts[0].col, comment))
        ln += 1
    return items

LIST_ITEM = re.compile(r"^([-*+]|\d+[.)]|\([a-z0-9]+\))\s")
NEW_PARA = re.compile(r"^([-*+>|#]|\d+[.)]\s|```|~~~)")
RULER = re.compile(r"^[-=*]{3,}|[-=*]{4,}$")
CODE_LIKE = re.compile(
    r"^(theorem|lemma|def|exact|simp|intro|rw|refine|apply|unfold|obtain|"
    r"rcases|·|#check|#eval|example|import|instance|noncomputable|@\[|"
    r"have\s+\w+\s*:|let\s+\w+\s*:=|termination_by|decreasing_by|"
    r"structure|inductive|namespace|end\s|open\s|cases\s|induction\s)")
SENTENCE_END = re.compile(r"[.?!][)\"'`]*$")

def join_sep(prev, nxt):
    if SENTENCE_END.search(prev) and re.match(r"[`(\"']*[A-Z]", nxt):
        return "  "
    return " "

def para_words(lines):
    words = []
    for l in lines:
        parts = re.split(r"( +)", l.strip())
        sep = None
        for p in parts:
            if not p:
                continue
            if p.startswith(" "):
                sep = p
                continue
            if words and sep is None:
                sep = join_sep(words[-1][1], p)
            words.append((sep or "", p))
            sep = None
    out = []
    k = 0
    while k < len(words):
        sep, w = words[k]
        if w.count("`") % 2 == 1:
            j, span = k + 1, w
            while j < len(words) and len(span) <= 40:
                span += words[j][0][:1] + words[j][1]
                if words[j][1].count("`") % 2 == 1:
                    break
                j += 1
            if j < len(words) and len(span) <= 40:
                out.append((sep, span))
                k = j + 1
                continue
        out.append((sep, w))
        k += 1
    return out

def fill(words, first_prefix, prefix, width):
    out = []
    cur = first_prefix
    cur_has = False
    for sep, w in words:
        if not cur_has:
            cur += w
            cur_has = True
            continue
        if len(cur) + len(sep) + len(w) <= width or \
                len(cur.rstrip()) <= len(prefix):
            cur += sep + w
            continue
        if NEW_PARA.match(w + " ") or re.fullmatch(r"\d+[.)]", w):
            head, _, tail = cur.rpartition(" ")
            if head.strip() and len(head) > len(prefix) and tail:
                out.append(head.rstrip())
                cur = prefix + tail + " " + w
                continue
            cur += sep + w
            continue
        out.append(cur.rstrip())
        cur = prefix + w
    if cur_has:
        out.append(cur.rstrip())
    return out

def segments(lines, base, lens=None):
    segs = []
    fence = False
    wrote = max(lens) if lens else 0

    def meant(k):
        if not lens or k == 0:
            return False
        nxt = lines[k].split()
        return bool(nxt) and lens[k - 1] + 1 + len(nxt[0]) <= 0.85 * wrote

    for k, l in enumerate(lines):
        s = l.strip()
        ind = len(l) - len(l.lstrip())
        if fence:
            segs.append(("fence", [l]))
            if s.startswith("```") or s.startswith("~~~"):
                fence = False
            continue
        if s.startswith("```") or s.startswith("~~~"):
            fence = True
            segs.append(("fence", [l]))
            continue
        if not s:
            segs.append(("blank", [l]))
            continue
        if RULER.search(s) and not re.search(r"\w{3}", s.replace("-", "")):
            segs.append(("keep", [l]))
            continue
        if ind == base:
            m = LIST_ITEM.match(s)
            if m:
                segs.append(("item", [l], ind + len(m.group(0))))
                continue
            if NEW_PARA.match(s) or meant(k) or \
                    (segs and segs[-1][0] not in ("para", "item")):
                segs.append(("para", [l]))
                continue
            if segs and segs[-1][0] == "para":
                segs[-1][1].append(l)
                continue
            if segs and segs[-1][0] == "item":
                segs.append(("para", [l]))
                continue
            segs.append(("para", [l]))
            continue
        if segs and segs[-1][0] == "item" and ind == segs[-1][2] and \
                not meant(k):
            segs[-1][1].append(l)
            continue
        segs.append(("keep", [l]))
    return hanging(segs)

def indent_of(l):
    return len(l) - len(l.lstrip())

def prose(l):
    t = re.sub(r"`[^`]*`", "", l).strip()
    if re.search(r"==>|<==>|&&|\|\||:=|[{};]$|\\$|^(--|\||//|#)|"
                 r"\S {3,}\S", t):
        return False
    return not any(re.match(r"--[a-z]", w) for w in t.split())

def hanging(segs):
    out = []
    k = 0
    while k < len(segs):
        seg = segs[k]
        if seg[0] in ("para", "item", "keep"):
            first = seg[1][0] if seg[0] == "item" else seg[1][-1]
            head = seg[1] if seg[0] == "item" else [first]
            j = k + 1
            if seg[0] == "keep" and k + 1 < len(segs) and \
                    segs[k + 1][0] == "keep" and \
                    indent_of(segs[k + 1][1][0]) == indent_of(first):
                head, d = [], indent_of(first)
                j = k
            elif j < len(segs) and segs[j][0] == "keep":
                d = indent_of(segs[j][1][0])
            else:
                d = -1
            run = []
            while j < len(segs) and segs[j][0] == "keep" and \
                    indent_of(segs[j][1][0]) == d:
                run.append(segs[j][1][0])
                j += 1
            label = re.sub(r"^(\s*\S.*?) {2,}", r"\1 ", first)
            ok = run and all(prose(l) for l in run)
            if head:
                ok = ok and d > indent_of(first) and prose(label)
            else:
                ok = ok and len(run) >= 2 and \
                    any(re.search(r"[.,;:] ", l) for l in run)
            if ok:
                if seg[0] == "para" and len(seg[1]) > 1:
                    out.append(("para", seg[1][:-1]))
                out.append(("hang", head + run, d))
                k = j
                continue
        out.append(seg)
        k += 1
    return out

def reflow(lines, base, width, first_prefix=None, lens=None):
    out = []
    segs = segments(lines, base, lens)
    for k, seg in enumerate(segs):
        kind, ls = seg[0], seg[1]
        fp = None
        if k == 0 and first_prefix is not None:
            fp = first_prefix
        if kind == "hang":
            d = seg[2]
            first = ls[0]
            m = re.match(r"^(\s*\S.*?\s{2,})(\S.*)$", first)
            if fp is None and m and len(m.group(1)) == d:
                words = para_words([m.group(2)] + ls[1:])
                out.extend(fill(words, m.group(1), " " * d, width))
            else:
                words = para_words(ls)
                out.extend(fill(words, fp if fp is not None else
                                " " * indent_of(first), " " * d, width))
            continue
        if kind in ("keep", "blank", "fence"):
            for l in ls:
                if fp is not None:
                    out.append((fp + l.strip()).rstrip())
                    fp = None
                else:
                    out.append(l.rstrip())
            continue
        if kind == "item":
            hang = " " * seg[2]
            words = para_words(ls)
            out.extend(fill(words, fp if fp is not None else
                            " " * base, hang, width))
            continue
        words = para_words(ls)
        out.extend(fill(words, fp if fp is not None else " " * base,
                        " " * base, width))
    return out

class LineComment:
    def __init__(self, col, text):
        self.col = col
        self.text = text

class BlockComment:
    def __init__(self, lines, col):
        self.lines = lines
        self.col = col

def ruler_trim(line, width):
    if len(line) <= width:
        return line
    m = re.match(r"^(.*?)([-=*]{4,})$", line)
    if not m:
        return line
    keep = width - len(m.group(1))
    if keep >= 3:
        return m.group(1) + m.group(2)[:keep]
    return line

def format_line_comments(group, width):
    col = group[0].col
    pad = " " * col
    texts = [c.text[2:] for c in group]
    if any(t.startswith("-") or t.startswith("!") for t in texts) and \
            all(RULER.search(t.strip()) or not t.strip() for t in texts):
        return [ruler_trim(pad + c.text, width) for c in group]
    if any(CODE_LIKE.match(t.strip()) for t in texts):
        return [pad + c.text for c in group]
    out = []
    run = []

    def flush():
        if not run:
            return
        body = [t[1:] if t.startswith(" ") else t for t in run]
        nonblank = [b for b in body if b.strip()]
        base = min(len(b) - len(b.lstrip()) for b in nonblank) \
            if nonblank else 0
        lens = [len(pad) + 2 + len(t.rstrip()) for t in run]
        for l in reflow(body, base, width - col - 3, lens=lens):
            out.append((pad + "-- " + l).rstrip() if l.strip() else
                       pad + "--")
        run.clear()

    for c, t in zip(group, texts):
        s = t.strip()
        if s and RULER.search(s) and \
                not re.search(r"\w{3}", re.sub(r"[-=*]", "", s)) or \
                (s.startswith("-") and RULER.search(s)):
            flush()
            out.append(ruler_trim(pad + c.text, width))
        else:
            run.append(t)
    flush()
    return out

def format_block_comment(bc, width):
    lines = bc.lines
    first = lines[0]
    col = bc.col
    m = re.match(r"^(\s*)(/-[-!]?)( ?)(.*)$", first)
    if not m:
        return lines
    opener = m.group(2)
    rest0 = m.group(4)
    last = lines[-1].rstrip()
    assert last.endswith("-/")
    own_close = last.strip() == "-/" and len(lines) > 1
    body = [rest0] + [l.rstrip() for l in lines[1:]]
    if own_close:
        body = body[:-1]
        close_line = last
    else:
        body[-1] = body[-1][:-2].rstrip()
        if len(lines) == 1:
            body = [rest0[:-2].rstrip()]
    text0 = body[0]
    later = body[1:]
    first_text = " " * col + opener + (" " if text0 else "")
    if not text0 and not later:
        return lines
    if any(CODE_LIKE.match(l.strip()) for l in body if l.strip()) and \
            opener == "/-":
        return lines
    nonblank = [l for l in later if l.strip()]
    base = min(len(l) - len(l.lstrip()) for l in nonblank) if nonblank \
        else col
    if text0:
        body2 = [" " * base + text0] + later
        lens = [len(l.rstrip()) for l in lines[:len(body2)]]
        new = reflow(body2, base, width, first_prefix=first_text, lens=lens)
    else:
        lens = [len(l.rstrip()) for l in lines[1:1 + len(later)]]
        new = [(" " * col + opener).rstrip()] + \
            reflow(later, base, width, lens=lens)
    if own_close:
        new.append(close_line)
    else:
        if new[-1].strip() and len(new[-1]) + 3 <= width:
            new[-1] = new[-1] + " -/"
        elif new[-1].strip():
            head, _, tail = new[-1].rpartition(" ")
            if head.strip() and len(head) > base and \
                    head.strip() not in ("/--", "/-!", "/-"):
                new[-1] = head.rstrip()
                new.append(" " * base + tail + " -/")
            else:
                new[-1] = new[-1] + " -/"
        else:
            new[-1] = new[-1] + "-/"
    return new

class Frames:

    def __init__(self, base, mode="term", start=True):
        self.stack = [("blk", base, mode)]
        self.pending = None
        self.funs = [0]
        self.start = start
        self.ifs = 0
        self.pat = False

    def copy(self):
        f = Frames(0)
        f.stack = list(self.stack)
        f.pending = self.pending
        f.funs = list(self.funs)
        f.start = self.start
        f.ifs = self.ifs
        f.pat = self.pat
        return f

    def mode(self):
        return self.stack[-1][2]

    def feed(self, tok, col):
        start = self.start
        self.start = False
        if self.pending:
            self.stack.append(("blk", col, self.pending))
            self.pending = None
            start = True
        if tok.kind == "open":
            m = self.mode()
            kind = "br" if tok.text in "(⟨" else "nbr"
            self.stack.append((kind, col, m))
            self.funs.append(0)
            if tok.text == "{":
                self.pending = m
            elif tok.text == "(" and start and m != "term":
                self.pending = m
        elif tok.kind == "close":
            while len(self.stack) > 1:
                k = self.stack.pop()[0]
                if k in ("br", "nbr"):
                    break
            if len(self.funs) > 1:
                self.funs.pop()
        elif tok.kind == "word":
            w = tok.text
            m = self.mode()
            if w == "|":
                self.pat = True
                above = []
                for e in reversed(self.stack):
                    if e[0] in ("br", "nbr"):
                        break
                    above.append(e[0])
                if "alt" not in above and len(self.stack) > 1:
                    self.stack.append(("alt", col - 1, m))
            elif w == "=>":
                self.pat = False
            if w in ("tactic|", "tacticSeq|", "doElem|") and \
                    self.stack[-1][0] in ("br", "nbr"):
                k, c, _ = self.stack.pop()
                self.stack.append((k, c, "tactic" if w != "doElem|"
                                   else "do"))
                self.start = True
            elif w in LETS:
                self.stack.append(("let", col, m))
            elif w == "at" or (w == "|" and m != "term"):
                self.pending = m
                self.start = w == "|"
            elif (w in ("<;>", ";") or w.endswith(";") or w in COMBINATORS) \
                    and m != "term":
                self.start = True
            elif w in ("fun", "λ"):
                self.funs[-1] += 1
            elif w == "=>" and self.funs[-1] > 0:
                self.funs[-1] -= 1
            elif w == "by":
                self.pending = "tactic"
            elif w == "do":
                self.pending = "do"
            elif w == "if" and start and m != "term":
                self.ifs += 1
            elif w in ("then", "else") and start and m != "term":
                self.pending = m
                self.start = True
            elif w == "then" and self.ifs:
                self.pending = m
            elif w == "else" and self.ifs:
                self.ifs -= 1
                self.pending = m
                self.start = True
            elif w == "=>":
                if m != "term":
                    self.pending = m
            elif w in BLOCK_KW and w not in ("fun", "λ", "from"):
                self.pending = m

    def mincol(self):
        cols = [c for k, c, _ in self.stack if k in ("blk", "let", "alt")]
        return max(cols) + 1 if cols else 0

    def floor(self):
        cols = [c for k, c, _ in self.stack[1:] if k in ("blk", "let", "alt")]
        return max(cols) if cols else None

    def depth(self):
        return sum(1 for e in self.stack if e[0] in ("br", "nbr"))

    def top_block(self):
        k, c, _ = self.stack[-1]
        return c if k in ("blk", "let", "alt") else None

def analyze(line):
    fr = Frames(-1, line.mode or "term")
    col = line.indent
    opens = 0
    for i, ch in enumerate(line.chunks):
        if i:
            col += line.gaps[i]
        for t in ch:
            if t.kind == "open":
                opens += 1
            elif t.kind == "close" and opens:
                opens -= 1
            fr.feed(t, col)
            col += len(t.text)
    lastw = line.chunks[-1][-1].text if line.chunks else ""
    texts = [line.chunk_text(i) for i in range(len(line.chunks))]
    opener = lastw in OPENERS and line.chunks[-1][-1].kind == "word"
    if lastw == "=>" and fr.funs[-1] < 0:
        opener = False
    if texts and all(t in COMBINATORS or t.isdigit() for t in texts) and \
            texts[0] in COMBINATORS:
        opener = True
    if texts and texts[-1] == "=>" and fr.funs and fr.pending is False:
        opener = False
    if fr.pending:
        opener = True
    top = fr.top_block()
    midblock = None
    if not fr.pending:
        blocks = [e[1] for e in fr.stack[1:] if e[0] == "blk"]
        if fr.stack[-1][0] in ("blk", "let", "alt") and len(fr.stack) > 1:
            midblock = fr.stack[-1][1]
        elif blocks and fr.stack[-1][0] == "br":
            midblock = None
    openblk = bool(fr.pending) or \
        any(e[0] in ("blk", "let", "alt") for e in fr.stack[1:])
    lets = [e[1] for e in fr.stack[1:] if e[0] in ("blk", "let", "alt")]
    return {"opener": opener, "unclosed": opens > 0, "midblock": midblock,
            "openblk": openblk, "lets": lets,
            "top": top, "lastw": lastw}

def merge(a, b):
    m = Code(a.chunks + b.chunks, a.gaps + [1] + b.gaps[1:], a.indent,
             b.comment)
    m.chain = a.chain
    m.cont = a.cont
    m.stmt = a.stmt
    m.mode = a.mode
    m.floor = a.floor
    return m

def can_join(a, b, c, width):
    if a.comment is not None or not b.chunks or not a.chunks:
        return False
    first = b.chunk_text(0)
    if first in NO_JOIN_START or first.startswith("@[") or \
            first.startswith("#") or b.chunks[0][0].kind in ("str",) and \
            False:
        return False
    if b.indent == 0:
        return False
    if len(a.render()) + 1 + len(b.render()) - b.indent > width:
        return False
    if a.floor is not None and b.indent <= a.floor:
        return False
    fa, fb = analyze(a), analyze(b)
    chain = a.chain if a.chain is not None else a.content_indent()
    if b.sig and b.stmt is not None:
        chain = min(chain, b.stmt)
    if fb["openblk"] and c is not None and c.indent > b.indent:
        return False
    if c is not None and c.indent > b.indent:
        col = b.indent
        for i, ch in enumerate(b.chunks):
            if i:
                col += b.gaps[i]
                if col == c.indent:
                    return False
            col += sum(len(t.text) for t in ch)
    if fa["opener"]:
        if fa["lastw"] not in ("by", "=>", "then", "else", "·", "do"):
            return False
        if a.chain == 0 or (a.chain is None and a.indent == 0):
            return False
        if fa["lastw"] in ("then", "else", "do"):
            return False
        if b.indent <= chain:
            return False
        if c is not None and c.indent >= b.indent:
            return False
        if fb["opener"] or fb["midblock"] is not None:
            return False
        return True
    texts = [a.chunk_text(i) for i in range(len(a.chunks))]
    if texts[0] in COMBINATORS and len(texts) <= 2:
        return False
    if chain == 0 and fa["lastw"] in (":=", "where"):
        return False
    col = a.indent
    for i, ch in enumerate(a.chunks):
        if i:
            col += a.gaps[i]
        for t in ch:
            if t.kind == "word" and t.text in LETS and b.indent <= col:
                return False
            col += len(t.text)
    if fa["midblock"] is not None:
        return b.indent > fa["midblock"]
    if fa["unclosed"] and fa["top"] is None:
        return True
    return b.indent > chain

def join_pass(items, width):
    out = []
    i = 0
    n = len(items)

    def next_code(j):
        j += 1
        while j < n:
            if isinstance(items[j], Code):
                return items[j]
            if isinstance(items[j], Verbatim):
                return None
            j += 1
        return None

    changed = False
    while i < n:
        it = items[i]
        if not isinstance(it, Code):
            out.append(it)
            i += 1
            continue
        cur = it
        if cur.chain is None:
            cur.chain = cur.content_indent()
        while i + 1 < n and isinstance(items[i + 1], Code):
            b = items[i + 1]
            c = next_code(i + 1)
            if can_join(cur, b, c, width):
                cur = merge(cur, b)
                i += 1
                changed = True
            else:
                break
        out.append(cur)
        i += 1
    return out, changed

def mark_conts(items):
    prev = None
    modes = [(-1, "term")]
    assigned = False
    for it in items:
        if isinstance(it, Code):
            it.cont = False
            if prev is not None and prev.chunks:
                fa = analyze(prev)
                if not fa["opener"] and (it.indent > prev.stmt or
                                         fa["unclosed"]):
                    it.cont = True
            if it.chain is None:
                it.chain = it.content_indent()
            it.stmt = prev.stmt if it.cont else it.content_indent()
            if not it.cont:
                assigned = False
            it.sig = it.cont and it.stmt == 0 and not assigned
            if any(it.chunk_text(i) in (":=", "where", "|")
                   for i in range(len(it.chunks))):
                assigned = True
            it.carry = None
            if prev is not None and prev.chunks:
                fp = analyze(prev)
                lets = fp["lets"] if it.cont or fp["unclosed"] else []
                if lets:
                    it.carry = max(lets)
            if modes[-1][0] is None:
                modes[-1] = (it.indent, modes[-1][1])
            while len(modes) > 1 and it.indent < modes[-1][0]:
                modes.pop()
            it.mode = modes[-1][1]
            fa = analyze(it)
            if fa["opener"] or fa["lastw"] in (":=", "←"):
                kw = fa["lastw"]
                m = {"by": "tactic", "do": "do", ":=": "term",
                     "←": "term", "calc": "term", "where": "term",
                     "with": "term" if it.mode == "term" else it.mode}.get(
                         kw, it.mode)
                modes.append((None, m))
            prev = it
        elif isinstance(it, Blank) or isinstance(it, Verbatim):
            prev = None

def split_line(line, nxt, width):
    if len(line.render()) <= width or len(line.chunks) < 2:
        return [line]
    ci = line.content_indent()
    chain = line.stmt if line.stmt is not None else ci
    base = max(ci, line.carry) if line.carry is not None else ci
    if line.sig and line.carry is None:
        base = line.stmt

    fa = analyze(line)
    follow = nxt.indent if nxt is not None and nxt.cont and \
        ci < nxt.indent <= ci + 8 and not fa["opener"] and \
        fa["lastw"] not in (":=", "where") else None

    def style_at(depth, mc=0):
        if follow is not None and follow >= mc:
            return follow
        if not line.cont:
            return max(ci + 4, chain + 4)
        if line.sig:
            return line.indent + (4 if depth > 0 else 2)
        return line.indent + (4 if depth > 0 else 2)
    texts = [line.chunk_text(i) for i in range(len(line.chunks))]
    n = len(texts)
    commentw = (1 + len(line.comment)) if line.comment is not None else 0

    end_fr = Frames(base, line.mode or "term", not line.cont)
    col = line.indent
    for i, ch in enumerate(line.chunks):
        if i:
            col += line.gaps[i]
        for t in ch:
            end_fr.feed(t, col)
            col += len(t.text)
    open_blocks_at_end = {e[1] for e in end_fr.stack[1:]
                          if e[0] in ("blk", "let", "alt")}
    block_cols = {}
    col = line.indent
    for i in range(n):
        if i:
            col += line.gaps[i]
        block_cols[i] = col
        col += len(texts[i])

    def block_continues(k):
        c = block_cols[k]
        if c not in open_blocks_at_end:
            return False
        return nxt is not None and nxt.indent >= c

    first_ok = 1
    if nxt is not None and nxt.indent > line.indent:
        for i in range(1, n):
            if block_cols[i] == nxt.indent:
                first_ok = i + 1
    if nxt is not None and nxt.cont:
        for i in range(1, n):
            if block_cols[i] in open_blocks_at_end:
                first_ok = max(first_ok, i + 1)

    out = []
    floors = [line.floor]
    fr = Frames(base, line.mode or "term", not line.cont)
    depth0 = fr.depth()
    start = 0
    startcol = line.indent
    while True:
        widths = []
        col = startcol
        for i in range(start, n):
            if i > start:
                col += line.gaps[i]
            col += len(texts[i])
            widths.append(col)
        total = widths[-1] + commentw
        if total <= width:
            break
        best = None
        f = fr.copy()
        col = startcol
        cands = []
        for i in range(start, n):
            if i > start and i >= first_ok:
                prefix_end = col
                pending = f.pending
                if pending:
                    if block_continues(i):
                        mc = None
                    else:
                        under = f.copy()
                        under.pending = False
                        mc = under.mincol()
                else:
                    mc = f.mincol()
                if f.pat:
                    mc = None
                if mc is not None:
                    d = f.depth() - depth0
                    if pending:
                        ind = max(ci + 2 if d == 0 else style_at(d, mc), mc)
                    else:
                        ind = max(style_at(d, mc), mc)
                    if line.sig and d == 0 and texts[i][0] in "({[⦃" \
                            and texts[i - 1][-1] in ")}]⦄" and follow is None:
                        ind = max(line.indent, mc)
                    cands.append((i, prefix_end, ind, d, pending))
            if i > start:
                col += line.gaps[i]
            for t in line.chunks[i]:
                f.feed(t, col)
                col += len(t.text)
        fitting = [cd for cd in cands if cd[1] <= width]

        def score(cd):
            i, pe, ind, depth, pending = cd
            prev, cur = texts[i - 1], texts[i]
            s = pe * 0.5 - 30 * depth
            s += GOOD_LINE_END.get(prev, 0) * (3 if depth == 0 else 1)
            if depth == 0 and prev in (":", ":=") and not line.cont:
                s += 20
            if prev.endswith(","):
                s += 10
            if cur[0] in OPEN:
                s += 3
            if prev[-1] in OPEN:
                s -= 15
            if cur in BAD_LINE_START or cur[0] in CLOSE:
                s -= 60
            if ind > style_at(depth) + 4:
                s -= ind - style_at(depth)
            if prev in BAD_LINE_END:
                s -= 25
            if pending and prev not in ("by", "=>"):
                s -= 10
            rest = widths[-1] - widths[i - start - 1] + ind
            if ind >= width - 10:
                s -= 40
            if rest + commentw <= width:
                s += 2
            if widths[-1] - widths[i - start - 1] < 16:
                s -= 15
            return s

        if fitting:
            best = max(fitting, key=score)
        elif cands:
            best = min(cands, key=lambda cd: cd[1])
            if best[2] >= best[1] or best[1] > width:
                break
        else:
            break
        i, pe, ind, depth, pending = best
        piece = Code(line.chunks[start:i], [0] + line.gaps[start + 1:i],
                     startcol)
        out.append(piece)
        col = startcol
        for k in range(start, i):
            if k > start:
                col += line.gaps[k]
            for t in line.chunks[k]:
                fr.feed(t, col)
                col += len(t.text)
        start = i
        startcol = ind
        blks = [e[1] for e in fr.stack[1:] if e[0] in ("blk", "let", "alt")]
        floors.append(max([ci] + blks))
    last = Code(line.chunks[start:], [0] + line.gaps[start + 1:], startcol,
                line.comment)
    out.append(last)
    if len(out) == 1:
        return [line]
    for k, piece in enumerate(out):
        piece.chain = line.chain
        piece.stmt = line.stmt
        piece.mode = line.mode
        piece.floor = floors[k]
        piece.cont = k > 0 or line.cont
    return out

def split_pass(items, width):
    out = []
    changed = False
    codes = [k for k, it in enumerate(items) if isinstance(it, Code)]
    nextc = {}
    for a, b in zip(codes, codes[1:]):
        nextc[a] = items[b]
    for k, it in enumerate(items):
        if isinstance(it, Code):
            pieces = split_line(it, nextc.get(k), width)
            if len(pieces) > 1:
                changed = True
            out.extend(pieces)
        else:
            out.append(it)
    return out, changed

def render(items, width):
    out = []
    k = 0
    while k < len(items):
        it = items[k]
        if isinstance(it, Code):
            out.append(it.render().rstrip())
        elif isinstance(it, Blank):
            out.append("")
        elif isinstance(it, Verbatim):
            out.extend(it.lines)
        elif isinstance(it, LineComment):
            group = [it]
            while k + 1 < len(items) and \
                    isinstance(items[k + 1], LineComment) and \
                    items[k + 1].col == it.col:
                k += 1
                group.append(items[k])
            out.extend(format_line_comments(group, width))
        elif isinstance(it, BlockComment):
            out.extend(format_block_comment(it, width))
        k += 1
    return "\n".join(out)

def format_once(src, width):
    items = build(src)
    mark_conts(items)
    for _ in range(4):
        items, _ = join_pass(items, width)
        mark_conts(items)
        items, c2 = split_pass(items, width)
        if not c2:
            break
    return render(items, width)

def format_text(src, width=WIDTH):
    cur = src
    for _ in range(4):
        new = format_once(cur, width)
        if new == cur:
            break
        cur = new
    return cur

def signature(src):
    out = []
    prev_end = None
    for t in lex(src):
        if t.kind in ("lcomment", "bcomment"):
            text = t.text[2:] if t.kind == "lcomment" else t.text
            for w in text.split():
                if not re.fullmatch(r"[-=*]{3,}", w):
                    w = re.sub(r"([-=*]{4,})$", "----", w)
                    out.append(("c", w))
            prev_end = None
            continue
        spaced = prev_end is None or (t.line, t.col) != prev_end
        out.append(("t", t.text, spaced))
        lines = t.text.split("\n")
        prev_end = (t.endline, (t.col if len(lines) == 1 else 0) +
                    len(lines[-1]))
    return out

def package_dir(path):
    d = os.path.dirname(os.path.abspath(path))
    while d != "/":
        if os.path.exists(os.path.join(d, "lakefile.lean")):
            return d
        d = os.path.dirname(d)
    return None

def lake_env(pkg):
    r = subprocess.run(["lake", "env"], cwd=pkg, capture_output=True,
                       text=True, check=True)
    env = dict(os.environ)
    for l in r.stdout.splitlines():
        k, eq, v = l.partition("=")
        if eq:
            env[k] = v
    return env

def lean_check(pairs, jobs, timeout=600):
    checker = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "LeanFmtCheck.lean")
    envs = {}
    for _, _, path in pairs:
        pkg = package_dir(path)
        if pkg not in envs:
            envs[pkg] = lake_env(pkg)

    def run(triple):
        orig, new, path = triple
        pkg = package_dir(path)
        env = envs[pkg]
        try:
            r = subprocess.run([env.get("LEAN", "lean"), "--run", checker,
                                orig, new], cwd=pkg, env=env,
                               capture_output=True, text=True,
                               timeout=timeout)
        except subprocess.TimeoutExpired:
            return path, f"the Lean check took over {timeout}s"
        for l in r.stdout.splitlines():
            if l.startswith("ok "):
                return path, None
            if l.startswith("FAIL "):
                return path, l[5:].partition(": ")[2]
        err = (r.stderr.strip() or r.stdout.strip()).splitlines()
        return path, "the Lean check failed: " + (err[-1] if err else "?")

    failed = {}
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        for path, why in ex.map(run, pairs):
            if why is not None:
                failed[path] = why
    return failed

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("files", nargs="+")
    ap.add_argument("--width", type=int, default=WIDTH)
    ap.add_argument("--check-only", action="store_true")
    ap.add_argument("--no-lean-check", action="store_true")
    ap.add_argument("-j", type=int, default=os.cpu_count() or 4)
    args = ap.parse_args()

    changed = {}
    bad = {}
    for path in args.files:
        with open(path, encoding="utf-8") as f:
            src = f.read()
        new = format_text(src, args.width)
        if src.endswith("\n") and not new.endswith("\n"):
            new += "\n"
        if new == src:
            continue
        if signature(new) != signature(src):
            bad[path] = "the tokens changed (a bug in lean-fmt.py)"
            continue
        if format_text(new, args.width) != new:
            bad[path] = "formatting again changes it (a bug in lean-fmt.py)"
            continue
        changed[path] = (src, new)

    if args.check_only:
        for p in sorted(changed):
            print(f"would reformat {p}")
        for p, why in sorted(bad.items()):
            print(f"cannot reformat {p}: {why}")
        return 1 if changed or bad else 0

    if changed and not args.no_lean_check:
        with tempfile.TemporaryDirectory(prefix="lean-fmt-") as tmp:
            pairs = []
            for k, (path, (src, new)) in enumerate(sorted(changed.items())):
                np = os.path.join(tmp, f"{k}.lean")
                with open(np, "w", encoding="utf-8") as f:
                    f.write(new)
                pairs.append((os.path.abspath(path), np, path))
            for path, why in lean_check(pairs, args.j).items():
                bad[path] = why
                changed.pop(path, None)

    for path, (src, new) in sorted(changed.items()):
        with open(path, "w", encoding="utf-8") as f:
            f.write(new)
        print(f"reformatted {path}")
    for path, why in sorted(bad.items()):
        print(f"left as it was {path}: {why}", file=sys.stderr)
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
