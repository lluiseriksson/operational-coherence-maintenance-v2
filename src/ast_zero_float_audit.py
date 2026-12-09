"""AST-level zero-float enforcement across src/ and tests/.

Forbids float/complex literals, float/complex constructors, SymPy floating
evaluation (.evalf / N), and numerical float libraries (numpy/scipy/math)
inside verified verification modules and tests.
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_CALLS = {"float", "complex", "evalf", "N"}
FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath"}


def audit_file(path: pathlib.Path) -> list[str]:
    errors: list[str] = []
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errors.append(f"{path}:{node.lineno}: forbidden numeric constant {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    errors.append(f"{path}:{node.lineno}: forbidden float module import {alias.name!r}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    errors.append(f"{path}:{node.lineno}: forbidden float module from-import {node.module!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden attribute call .{node.func.attr}()")
    return errors


def audit_directories(dirs: list[pathlib.Path]) -> list[str]:
    all_errors: list[str] = []
    for d in dirs:
        if not d.exists():
            continue
        for py_file in sorted(d.rglob("*.py")):
            all_errors.extend(audit_file(py_file))
    return all_errors


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    targets = [root / "src", root / "tests"]
    errors = audit_directories(targets)
    if errors:
        for err in errors:
            print(f"ZERO-FLOAT VIOLATION: {err}", file=sys.stderr)
        return 1
    checked = sum(len(list(d.rglob("*.py"))) for d in targets if d.exists())
    print(f"AST_ZERO_FLOAT_AUDIT PASS ({checked} files checked, 0 violations)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
