"""Prepare the repository for CI on a non-Windows runner.

Local development uses a Mathlib checkout at a Windows path. GitHub Actions
cannot see that path, so replace the path dependency with the same Mathlib
commit expressed as a git dependency, and drop the path-based manifest. The
committed `lakefile.lean` stays unchanged for local builds.
"""
import pathlib
import re
import sys

MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
MATHLIB_REV = "f1d23bf8abfec4356d6244d4312d37a6d53bc89a"

lakefile = pathlib.Path("lakefile.lean")
text = lakefile.read_text(encoding="utf-8")
pattern = re.compile(r'require\s+mathlib\s+from\s+"[^"]+"')
replacement = f'require mathlib from git "{MATHLIB_URL}" @ "{MATHLIB_REV}"'
new_text, count = pattern.subn(replacement, text)
if count != 1:
    print(f"expected exactly one path-based Mathlib require, found {count}", file=sys.stderr)
    sys.exit(1)
lakefile.write_text(new_text, encoding="utf-8")

manifest = pathlib.Path("lake-manifest.json")
if manifest.exists():
    manifest.unlink()

print("CI lakefile prepared: Mathlib pinned to", MATHLIB_REV)
