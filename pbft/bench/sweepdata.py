import json
import pathlib

NAME = "sweep-data.json"
DATA_VERSION = 1

def path_of(raw):
    return pathlib.Path(raw) / NAME

def load(path):
    p = pathlib.Path(path)
    if p.is_dir():
        p = p / NAME
    try:
        d = json.loads(p.read_text())
    except (OSError, ValueError):
        return None
    return d if d.get("version") == DATA_VERSION else None

def rows(data):
    fields = data["fields"]
    return [{k: "" if r["row"].get(k) is None else str(r["row"][k]) for k in fields}
            for r in data["runs"]]
