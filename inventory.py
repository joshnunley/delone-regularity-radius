"""Offline content checks. This file never runs Lean."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
REPORTS = {"Audit": "evidence/dependencies.txt", "Statements": "evidence/statements.txt"}
SOURCES = {"Audit", "Delone", "Statements"}
ROOTS = {
    "main_results", "order", "radius_lower", "maxDrops_lower", "quadratic_radius", "cap_finite",
    "Controls.lattice_window", "Controls.endpoints", "Controls.tangent", "Controls.missed_last",
    "Controls.decreasing", "Controls.unrelated", "Controls.joint_only", "Controls.forward_fails",
    "Exec.reconstruct_correct", "Exec.observable", "finite_search", "prescribed_window", "window",
    "criterion", "linear_bound", "primitive_linear", "perm_linear", "nearby_index",
    "natural_action", "central_index", "product_short", "cap_card", "match_iff",
    "Data.local_commute", "separation", "stabilize", "radius", "uniform_radius", "transitivity",
    "regular_drops"
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(p, msg):
    if not p:
        raise SystemExit(msg)


def contents():
    result = {}
    for f in ROOT.rglob("*"):
        name = f.relative_to(ROOT)
        if name.parts[0] in {".git", ".lake", "__pycache__"} or str(name) == "SHA256SUMS":
            continue
        require(not f.is_symlink(), f"Unexpected symlink {f}")
        if f.is_file():
            result[name.as_posix()] = f.read_bytes()
    return result


def digest(data):
    return "".join(f"{hashlib.sha256(data[k]).hexdigest()}  {k}\n" for k in sorted(data))


def inspect(data):
    require(data["lean-toolchain"].strip() == b"leanprover/lean4:v4.34.1", "Unexpected toolchain")
    lock = json.loads(data["lake-manifest.json"])
    libs = [p["rev"] for p in lock["packages"] if p["name"] == "mathlib"]
    require(libs == [MATHLIB], "Unexpected Mathlib revision")
    modules = data["modules.txt"].decode().split()
    files = {name: name.replace(".", "/") + ".lean" for name in modules}
    require(len(files) == len(modules), "Duplicate module")
    require({k for k in data if k.endswith(".lean")} == set(files.values()), "Unexpected sources")
    require({n for n in files if "." not in n} == SOURCES, "Unexpected module roots")
    require(not any(k.endswith((".olean", ".ilean", ".so", ".o")) for k in data), "Binary found")
    for name, f in files.items():
        require(name in SOURCES or re.fullmatch(r"Delone\.[A-Za-z]+", name), "Bad name")
        require(not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",
                              data[f]), f"Disallowed token in {name}")
    check_audit(data[REPORTS["Audit"]].decode())
    return {k: Path(v) for k, v in files.items()}


def check_audit(text):
    roots = set()
    for line in text.splitlines():
        m = re.fullmatch(r"checked [1-9]\d* project constants for Delone\.([\w.]+), axioms \[([^\]]*)\]", line)
        require(m and m[1] not in roots, "Unexpected or repeated audit entry")
        require(set(m[2].split(", ")) <= AXIOMS, "Unexpected assumption")
        roots.add(m[1])
    require(roots == ROOTS, f"Changed audit targets {roots ^ ROOTS}")


def controls(data):
    key = "Delone/Match.lean"
    report = REPORTS["Audit"]
    manifest = "lake-manifest.json"
    bad = [
        {key: data[key] + b"\nexample : False := by sorry\n"},
        {key: data[key] + b"\naxiom extra : False\n"},
        {"Delone/Match.olean": b""},
        {"Unlisted.lean": b""},
        {"modules.txt": data["modules.txt"] + b"\nDelone.Match\n"},
        {"lean-toolchain": b"leanprover/lean4:nightly"},
        {manifest: data[manifest].replace(MATHLIB.encode(), b"0" * 40)},
        {report: data[report].split(b"\n", 1)[1]},
        {report: data[report].replace(b"propext", b"badAx", 1)}
    ]
    for i, change in enumerate(bad):
        try:
            inspect({**data, **change})
        except SystemExit:
            continue
        raise SystemExit(f"Failed to reject mutation {i+1}")
    print("PASS rejected", len(bad), "inventory mutations")


def inventory():
    data = contents()
    require(digest(data) == (ROOT / "SHA256SUMS").read_text(), "Release content changed")
    files = inspect(data)
    print("PASS inventory", len(files), "modules and", len(ROOTS), "audit targets")
    controls(data)
    return files


if __name__ == "__main__":
    inventory()
