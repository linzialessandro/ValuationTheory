#!/usr/bin/env python3
"""Build every library and Examples module and check all declarations for axioms.

Usage: python3 scripts/check_axioms.py [--no-build]
--no-build reuses existing compiled modules; it does not build new ones.
"""

import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def discover():
    paths = [ROOT / "ValuationTheory.lean", ROOT / "Examples.lean"]
    for directory in ("ValuationTheory", "Examples"):
        paths.extend((ROOT / directory).rglob("*.lean"))
    return sorted(
        ".".join(path.relative_to(ROOT).with_suffix("").parts)
        for path in paths
        if path.is_file()
    )


def lean_path(module):
    return Path(*module.split(".")).with_suffix(".lean")


def lake_modules(modules):
    """Modules built by the two existing CI builds, including their local imports."""
    import re
    import tomllib

    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    roots = []
    known = set(modules)
    reached = set()
    for lib in config.get("lean_lib", []):
        name = lib["name"]
        if name == "ValuationTheory":
            roots.extend(m for m in modules if m == name or m.startswith(name + "."))
        else:
            roots.extend(lib.get("roots", [name]))
    stack = list(roots)
    pattern = re.compile(
        r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s-]+)"
    )
    while stack:
        module = stack.pop()
        if module in reached or module not in known:
            continue
        reached.add(module)
        source = (ROOT / lean_path(module)).read_text(encoding="utf-8")
        for line in source.splitlines():
            match = pattern.match(line)
            if match:
                stack.append(match.group(1))
    return reached


def compile_standalone(modules):
    """Compile modules outside Lake's roots, such as the Examples.Audit script.

    Dependencies are compiled first. The output of #print axioms is suppressed;
    the gate below checks every declaration.
    """
    import re

    remaining = set(modules)
    known = set(modules)
    pattern = re.compile(
        r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s-]+)"
    )

    def visit(module, active):
        if module not in remaining:
            return 0
        if module in active:
            print(f"Axiom gate: import cycle at {module}", file=sys.stderr)
            return 1
        active.add(module)
        src = ROOT / lean_path(module)
        for line in src.read_text(encoding="utf-8").splitlines():
            match = pattern.match(line)
            if match and match.group(1) in known:
                code = visit(match.group(1), active)
                if code:
                    return code
        active.remove(module)
        out = (ROOT / ".lake" / "build" / "lib" / "lean" / lean_path(module)).with_suffix(
            ".olean"
        )
        out.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lake", "env", "lean", "--root=.", str(lean_path(module)), "-o", str(out)]
        result = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        skipping = False
        for line in result.stdout.splitlines():
            if skipping:
                if "]" in line:
                    skipping = False
                continue
            if line.startswith("'") and " depends on axioms:" in line:
                if "]" not in line:
                    skipping = True
                continue
            if line.startswith("'") and line.endswith(" does not depend on any axioms"):
                continue
            print(line)
        if result.returncode:
            return result.returncode
        remaining.remove(module)
        return 0

    for module in sorted(modules):
        code = visit(module, set())
        if code:
            return code
    return 0


def main():
    args = sys.argv[1:]
    if args not in ([], ["--no-build"]):
        print(__doc__, file=sys.stderr)
        return 2
    modules = discover()
    if not modules:
        print("Axiom gate: no project modules found", file=sys.stderr)
        return 1

    # The library roots do not import every module. Build each discovered module,
    # including Examples.Audit, so that none can escape the check or be stale.
    if not args:
        built = lake_modules(modules)
        targets = ["+" + module for module in modules if module in built]
        result = subprocess.run(["lake", "build", *targets], cwd=ROOT)
        if result.returncode:
            return result.returncode
        standalone = [module for module in modules if module not in built]
        code = compile_standalone(standalone)
        if code:
            return code

    body = (ROOT / "scripts" / "AxiomGate.lean").read_text(encoding="utf-8")
    imports = ["import " + module for module in modules]
    with tempfile.TemporaryDirectory(prefix="axiom-gate-") as tmp:
        generated = Path(tmp) / "AxiomGateAll.lean"
        generated.write_text(os.linesep.join(imports) + os.linesep + body, encoding="utf-8")
        return subprocess.run(
            ["lake", "env", "lean", str(generated)], cwd=ROOT
        ).returncode


if __name__ == "__main__":
    sys.exit(main())
