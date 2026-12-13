"""Fail if the Lean sources contain sorry, admit, or an axiom declaration."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DIRS = [ROOT / "Sfc", ROOT / "Econlib"]
PATTERN = re.compile(r"\b(sorry|admit)\b|^\s*axiom\b", re.MULTILINE)

hits = []
for directory in DIRS:
    for path in sorted(directory.rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        for match in PATTERN.finditer(text):
            line = text.count("\n", 0, match.start()) + 1
            hits.append(f"{path.relative_to(ROOT)}:{line}: {match.group(0)}")

if hits:
    print("Found sorry/admit/axiom:")
    print("\n".join(hits))
    sys.exit(1)

print("Audit clean: no sorry/admit/axiom in Sfc or Econlib.")
