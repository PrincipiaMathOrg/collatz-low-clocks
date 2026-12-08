#!/usr/bin/env python3
"""Reject Lean that could cheat or run code at build time (the rules of Principia's build server).

Usage: prefilter.py FILE...   (CI passes the .lean files a pull request adds or changes)
Exit 1 with one line per problem.
"""
import re
import sys

# Files whose `sorry` is part of the statement, not a proof: the official conjecture and the route draft that names the
# open branch steps. Nothing on the main theorem's path may use them (CI checks its axioms).
SORRY_OK = {"Challenge.lean", "Collatz/Community/Routes/TriplingDescent.lean"}

FORBIDDEN = [
    (r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*axiom\b", "`axiom` declarations are not allowed"),
    (r"#eval\b", "#eval is not allowed"), (r"\brun_cmd\b", "run_cmd is not allowed"), (r"\brun_elab\b", "run_elab is not allowed"),
    (r"\brun_meta\b", "run_meta is not allowed"), (r"#exit\b", "#exit is not allowed"), (r"\bunsafe\b", "unsafe is not allowed"),
    (r"@\[\s*extern", "@[extern] is not allowed"), (r"\bimplemented_by\b", "implemented_by is not allowed"),
    (r"set_option\s+debug\.", "set_option debug.* is not allowed"), (r"\bIO\.", "IO is not allowed"),
    (r"\bnative_decide\b", "native_decide is not allowed (it adds the axiom Lean.ofReduceBool)"),
    (r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:local\s+|scoped\s+)?(?:elab|elab_rules|macro|macro_rules|syntax|initialize|builtin_initialize)\b",
     "defining syntax, macros, elaborators or initializers is not allowed"),
    (r"\b(?:CommandElabM|TermElabM|TacticM|MetaM|CoreM)\b", "meta-level code is not allowed"),
    (r"\bLean\.(?:Elab|Meta|Environment|addDecl)", "meta-level code is not allowed"),
    (r"\bsorryAx\b", "sorryAx is not allowed"),
    (r"\bofReduceBool\b|\bLean\.trustCompiler\b", "compiler-trusting axioms are not allowed"),
]
IMPORT_OK = re.compile(r"^(Mathlib(\..+)?|Collatz(\..+)?|Erdos1135(\..+)?|FormalConjectures(\..+)?)$")


def strip_comments(src):
    src = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def check(path):
    problems = []
    body = strip_comments(open(path, encoding="utf-8").read())
    for pat, why in FORBIDDEN:
        if re.search(pat, body):
            problems.append(why)
    if path not in SORRY_OK and re.search(r"(?<![\w.'])sorry(?![\w'])", body):
        problems.append("`sorry` is not allowed")
    for m in re.finditer(r"(?m)^\s*import\s+(.+)$", body):
        for mod in m.group(1).split():
            if not IMPORT_OK.match(mod):
                problems.append(f"import {mod} is not allowed")
    return problems


def main(paths):
    bad = 0
    for p in paths:
        if not p.endswith(".lean"):
            continue
        for why in check(p):
            print(f"{p}: {why}")
            bad += 1
    if bad:
        sys.exit(1)
    print(f"prefilter: {len([p for p in paths if p.endswith('.lean')])} file(s) clean")


if __name__ == "__main__":
    main(sys.argv[1:])
