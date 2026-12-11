#!/usr/bin/python3

import argparse
import os
import re
import subprocess
import sys
import tempfile

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

DIAGNOSTIC = re.compile(r"^(?P<severity>error|warning|info): "
                        r"(?P<file>[^:\s][^:]*\.lean):(?P<line>\d+):(?P<col>\d+): "
                        r"(?P<message>.*)$")
BARE_DIAGNOSTIC = re.compile(r"^(?P<severity>error|warning): (?P<message>.*)$")
LAKE_LINE = re.compile(r"^(\S+ )?\[\d+/\d+\] "
                       r"|^trace: "
                       r"|^Build completed"
                       r"|^Some required targets logged failures:"
                       r"|^- \S+$")
SORRY_WARNING = re.compile(r"^declaration uses [`']sorry[`']")

AXIOM_DECL = re.compile(r"^\s*(@\[[^\]]*\]\s*)?"
                        r"((private|protected|noncomputable|unsafe)\s+)*"
                        r"axiom\s+")
SORRY_TOKEN = re.compile(r"(?<![\w.'])(sorry|(?<!let )admit(?!\s*[.:=]))(?![\w'?!])")
THEOREM_SPEC = re.compile(r"^(?P<module>[A-Za-z_][\w']*(\.[A-Za-z_][\w']*)*)"
                          r":(?P<name>[A-Za-z_][\w'!?]*(\.[A-Za-z_][\w'!?]*)*)$")

def plural(count, word, words=None):
    return "%d %s" % (count, word if count == 1 else (words or word + "s"))

def module_targets(roots):

    return ["+" + os.path.splitext(path)[0].replace(os.sep, ".")
            for root in roots for path in lean_files(root)]

def run_build(roots, console_path):

    targets = module_targets(roots)
    command = ["lake", "--no-ansi", "build"] + list(roots) + targets
    print("lean-verify: lake build %s and its %s"
          % (" ".join(roots), plural(len(targets), "module")))
    sys.stdout.flush()
    diagnostics, current = [], None
    with open(console_path, "w") as console:
        process = subprocess.Popen(command, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT,
                                   encoding="utf-8", errors="replace")
        for raw in process.stdout:
            console.write(raw)
            sys.stdout.write(raw)
            sys.stdout.flush()
            line = raw.rstrip("\n")
            match = DIAGNOSTIC.match(line)
            if match:
                current = dict(severity=match.group("severity"),
                               file=os.path.normpath(match.group("file")),
                               line=int(match.group("line")),
                               col=int(match.group("col")),
                               message=[match.group("message")])
                diagnostics.append(current)
                continue
            match = BARE_DIAGNOSTIC.match(line)
            if match:
                current = dict(severity=match.group("severity"), file=None,
                               line=0, col=0, message=[match.group("message")])
                diagnostics.append(current)
                continue
            if LAKE_LINE.match(line) or line.startswith(("info: ", "note: ")):
                current = None
            elif current is not None:
                current["message"].append(line)
        status = process.wait()
    for diagnostic in diagnostics:
        while diagnostic["message"] and not diagnostic["message"][-1].strip():
            diagnostic["message"].pop()
    return status, diagnostics

def declaration_at(path, line, col, cache):
    lines = read_lines(path, cache)
    if not 1 <= line <= len(lines):
        return None
    match = re.match(r"[^\s(:]+", lines[line - 1][col:])
    return match.group(0) if match else None

def write_failures(path, status, diagnostics, cache):
    errors = [d for d in diagnostics if d["severity"] == "error"
              and not (d["file"] is None and d["message"][0] == "build failed")]
    sorries = [d for d in diagnostics if d["severity"] == "warning"
               and d["file"] is not None and SORRY_WARNING.match(d["message"][0])]
    if status != 0 and not errors:
        errors.append(dict(severity="error", file=None, line=0, col=0,
                           message=["lake build failed (exit %d) without a "
                                    "parsed diagnostic; see console.txt"
                                    % status]))

    sorry_ids = set(id(d) for d in sorries)
    failures = sorted(errors + sorries,
                      key=lambda d: (d["file"] or "", d["line"], d["col"]))
    files = sorted(set(d["file"] or "(build)" for d in failures))
    if failures:
        summary = "%s, %s, in %s" % (
            plural(len(errors), "error"),
            plural(len(sorries), "declaration") + " with sorry",
            plural(len(files), "file"))
    else:
        summary = "0 errors, 0 sorries"

    with open(path, "w") as out:
        out.write(summary + "\n")
        current = None
        for d in failures:
            name = d["file"] or "(build)"
            if name != current:
                current = name
                out.write("\n")
            message = list(d["message"])
            if id(d) in sorry_ids:
                decl = declaration_at(d["file"], d["line"], d["col"], cache)
                if decl:
                    message[0] += ": " + decl
            where = "%s:%d" % (d["file"], d["line"]) if d["file"] else "(build)"
            out.write("%s: %s\n" % (where, message[0]))
            for more in message[1:]:
                out.write("    %s\n" % more)
    return summary, not failures and status == 0

def read_lines(path, cache):
    if path not in cache:
        try:
            with open(path, encoding="utf-8", errors="replace") as handle:
                cache[path] = handle.read().splitlines()
        except OSError:
            cache[path] = []
    return cache[path]

def strip_comments(text):
    out = []
    i, n = 0, len(text)
    depth = 0
    while i < n:
        c = text[i]
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif c == '"':
            out.append(c)
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out.append(" ")
                    i += 1
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            if i < n:
                out.append(text[i])
                i += 1
        elif c == "'" and (i == 0 or not (text[i - 1].isalnum()
                                          or text[i - 1] in "_'.!?")):
            match = re.match(r"'(\\.[^']*|[^\\'])'", text[i:])
            if match:
                out.append(" " * len(match.group(0)))
                i += len(match.group(0))
            else:
                out.append(c)
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)

def lean_files(root):
    files = []
    if os.path.isfile(root + ".lean"):
        files.append(root + ".lean")
    for directory, subdirs, names in os.walk(root):
        subdirs.sort()
        for name in sorted(names):
            if name.endswith(".lean"):
                files.append(os.path.normpath(os.path.join(directory, name)))
    return files

def comment_above(lines, code_lines, index):
    start = index
    while start > 0 and lines[start - 1].strip() \
            and not code_lines[start - 1].strip():
        start -= 1
    return lines[start:index]

def scan_sources(roots, cache):
    findings = []
    files = [f for root in roots for f in lean_files(root)]
    for path in files:
        lines = read_lines(path, cache)
        code_lines = strip_comments("\n".join(lines)).split("\n")
        for index, code in enumerate(code_lines):
            if AXIOM_DECL.match(code):
                findings.append((path, index + 1, "axiom", lines[index].strip(),
                                 comment_above(lines, code_lines, index)))
            elif SORRY_TOKEN.search(code):
                findings.append((path, index + 1, "sorry", lines[index].strip(),
                                 []))
    return files, findings

AXIOM_SCRIPT = """\
import Lean
import %(module)s
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modName : Name := %(module_name)s
  let modConsts : Array Name := match env.getModuleIdx? modName with
    | some idx => env.header.moduleData[idx.toNat]!.constNames
    | none => #[]
  for (label, given) in (%(theorems)s : List (String × String)) do
    let n := given.toName
    let exact := [n, modName ++ n].filter env.contains
    let found := if exact.isEmpty then
        (modConsts.filter fun c => !c.isInternal && n.isSuffixOf c).toList
      else exact.take 1
    match found with
    | [] => IO.println s!"LEANVERIFY\\t{label}\\tnotfound"
    | [c] =>
      let axs ← liftCoreM (collectAxioms c)
      let names := axs.toList.map toString
      IO.println s!"LEANVERIFY\\t{label}\\tfound\\t{c}\\t{String.intercalate "," names}"
    | cs => IO.println s!"LEANVERIFY\\t{label}\\tambiguous\\t{String.intercalate ", " (cs.map toString)}"
"""

def lean_string(text):
    return '"%s"' % text.replace("\\", "\\\\").replace('"', '\\"')

def print_axioms(specs, outdir):
    by_module = {}
    results = {}
    for spec in specs:
        match = THEOREM_SPEC.match(spec)
        if not match:
            results[spec] = "%s: not a Module.Path:TheoremName" % spec
            continue
        by_module.setdefault(match.group("module"), []).append(
            (spec, match.group("module"), match.group("name")))

    for module, theorems in by_module.items():
        labels = {spec: "%s.%s" % (mod, name) for spec, mod, name in theorems}
        names = {spec: name for spec, _, name in theorems}
        script = AXIOM_SCRIPT % dict(
            module=module,
            module_name="`" + module,
            theorems="[%s]" % ", ".join(
                "(%s, %s)" % (lean_string(spec), lean_string(name))
                for spec, _, name in theorems))
        handle, path = tempfile.mkstemp(prefix="axioms-", suffix=".lean",
                                        dir=outdir)
        with os.fdopen(handle, "w") as out:
            out.write(script)
        try:
            process = subprocess.run(["lake", "env", "lean", path],
                                     stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT,
                                     encoding="utf-8", errors="replace")
        finally:
            os.remove(path)

        seen = set()
        for line in process.stdout.splitlines():
            fields = line.split("\t")
            if fields[0] != "LEANVERIFY" or len(fields) < 3:
                continue
            spec = fields[1]
            seen.add(spec)
            label = labels.get(spec, spec)
            if fields[2] == "notfound":
                results[spec] = "%s: theorem not found" % label
            elif fields[2] == "ambiguous":
                results[spec] = ("%s: ambiguous, could be any of %s"
                                 % (label, fields[3]))
            else:
                resolved = fields[3]
                axioms = [a for a in fields[4].split(",") if a] \
                    if len(fields) > 4 else []
                text = "%s depends on axioms: [%s]" % (
                    label if resolved in (label, names[spec])
                    else "%s (%s)" % (label, resolved), ", ".join(axioms))
                if set(axioms) - STANDARD_AXIOMS:
                    text += "  !! NON-STANDARD"
                results[spec] = text
        if process.returncode != 0 or len(seen) < len(theorems):
            reason = next((l for l in process.stdout.splitlines()
                           if "error" in l), "lean exited %d"
                          % process.returncode)
            reason = reason.replace(path, "<axioms query>")
            for spec, _, _ in theorems:
                if spec not in seen:
                    results[spec] = "%s: could not be checked: %s" % (
                        labels[spec], reason)
    return [results[spec] for spec in specs]

def write_axioms(path, roots, files, findings, theorem_lines):
    axioms = [f for f in findings if f[2] == "axiom"]
    sorries = [f for f in findings if f[2] == "sorry"]
    with open(path, "w") as report:
        report.write("Assumptions in the library %s\n" % ", ".join(roots))
        report.write("%s scanned: %s and %s, in %s.\n\n" % (
            plural(len(files), "file"), plural(len(axioms), "axiom"),
            plural(len(sorries), "sorry", "sorries"),
            plural(len(set(f[0] for f in findings)), "file")))
        report.write("Each axiom is a place Lean was told to believe something "
                     "rather than made\nto prove it, and each sorry a proof "
                     "not yet written.  This is a report,\nnot a gate; the "
                     "sorries also fail the build's check in failures.txt.\n")
        current = None
        for path_, line, kind, source, comment in findings:
            if path_ != current:
                current = path_
                report.write("\n")
            report.write("%s:%d: %s\n" % (path_, line, source))
            for text in comment:
                report.write("    | %s\n" % text.strip())
        if not findings:
            report.write("\nNo axioms or sorries found in the source.\n")

        report.write("\n#print axioms, for the theorems the stack is checked "
                     "against\n(standard: %s)\n\n"
                     % ", ".join(sorted(STANDARD_AXIOMS)))
        for line in theorem_lines:
            report.write(line + "\n")
        if not theorem_lines:
            report.write("No theorems named (--theorems).\n")

def main():
    parser = argparse.ArgumentParser(
        description="Build the Lean library and report its failures and axioms.")
    parser.add_argument("--outdir", required=True,
                        help="where to write console.txt, failures.txt and "
                             "axioms.txt")
    parser.add_argument("--root", action="append",
                        help="a library (lake target and source directory) "
                             "to build and scan; repeatable (default Lib4)")
    parser.add_argument("--theorems", default="",
                        help="comma-separated Module.Path:TheoremName list "
                             "whose axioms to print")
    parser.add_argument("--scan-only", action="store_true",
                        help="only the source scan (seconds, no build): "
                             "fail on a sorry")
    parser.add_argument("--keep-going", action="store_true",
                        default=os.environ.get("KEEP_GOING", "") not in ("", "0"),
                        help="build and check even when the source scan "
                             "already failed (default: the environment's "
                             "KEEP_GOING)")
    args = parser.parse_args()
    args.root = args.root or ["Lib4"]

    os.makedirs(args.outdir, exist_ok=True)
    cache = {}

    files, findings = scan_sources(args.root, cache)
    sorries = [f for f in findings if f[2] == "sorry"]
    if args.scan_only or (sorries and not args.keep_going):
        for path, line, _, source, _ in sorries:
            print("scan: %s:%d: sorry: %s" % (path, line, source))
        print("scan: %s in the source of %s%s"
              % (plural(len(sorries), "sorry", "sorries"),
                 plural(len(files), "file"),
                 "" if args.scan_only or not sorries else
                 "; not building (KEEP_GOING=1 builds anyway)"))
        return 1 if sorries else 0

    status, diagnostics = run_build(args.root,
                                    os.path.join(args.outdir, "console.txt"))
    summary, clean = write_failures(os.path.join(args.outdir, "failures.txt"),
                                    status, diagnostics, cache)

    specs = [s.strip() for s in args.theorems.split(",") if s.strip()]
    theorem_lines = print_axioms(specs, args.outdir) if specs else []
    write_axioms(os.path.join(args.outdir, "axioms.txt"), args.root, files,
                 findings, theorem_lines)

    axioms = sum(1 for f in findings if f[2] == "axiom")
    sorries = sum(1 for f in findings if f[2] == "sorry")
    print("axioms: %s and %s in the source of %s (%s)"
          % (plural(axioms, "axiom"), plural(sorries, "sorry", "sorries"),
             plural(len(files), "file"), os.path.join(args.outdir, "axioms.txt")))
    for path, line, kind, source, _ in findings:
        if kind == "axiom":
            print("axioms:   %s:%d: %s" % (path, line, source))
    for line in theorem_lines:
        print("axioms: %s" % line)
    print("verify: %s (%s)" % (summary, os.path.join(args.outdir, "failures.txt")))
    if status != 0:
        print("verify: lake build failed (exit %d)" % status)
    return 0 if clean else 1

if __name__ == "__main__":
    sys.exit(main())
