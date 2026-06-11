# Generate THE single-file, copy-paste-able version of the Lean project for
# lean4web (https://live.lean-lang.org): strip internal `import Erdos425.*`
# lines, hoist and dedupe the Mathlib imports, concatenate ALL module bodies
# in dependency order, and append `#print axioms` lines so the axiom audit
# shows up right in the browser.
#
# `Instance` is placed last: its file-scope `set_option maxRecDepth` then
# only affects the audit section.
#
# Output: ../lean4web/erdos425.lean   (verified locally with `lake env lean`)

import os

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "lean", "Erdos425")
OUT = os.path.join(HERE, "..", "lean4web")
os.makedirs(OUT, exist_ok=True)

ORDER = ["Sidon", "Coefficient", "CoefficientExt", "Asymptotic",
         "Embedding", "Gluing", "PolarityGraph", "Bands", "Pieces",
         "PNT", "PNTPairs", "Instance"]

AUDIT = [
    "Erdos425.erdosF_lower_3499_PNT",
    "Erdos425.windowPrimeCount_of_PNT",
    "Erdos425.windowPairCount_of_PNT",
    "Erdos425.shortIntervalPrimes_of_PNT",
    "Erdos425.BandFamily.productSidon_carrier",
    "Erdos425.Polarity.exists_dense_c4free",
    "Erdos425.exists_band_of_graph",
    "Erdos425.C12_gt_3499",
    "Erdos425.C20_gt_3499",
    "Erdos425.erdosF_ge_primeCounting",
    "Erdos425.Instance425.instance_productSidon",
]

# Imports to skip in the combined file: deprecated names in newer mathlib
# whose content is transitively provided by another import we already have.
# (Mathlib.Data.Real.Sqrt -> covered by Mathlib.Analysis.Complex.Exponential;
# verified with `#check Real.sqrt` etc. against the pinned v4.30.)
SKIP_IMPORTS = {"import Mathlib.Data.Real.Sqrt"}

def read_module(name: str):
    with open(os.path.join(SRC, name + ".lean"), encoding="utf-8") as f:
        text = f.read()
    mathlib_imports, body_lines = [], []
    for line in text.split("\n"):
        if line.startswith("import Mathlib"):
            if line.strip() not in SKIP_IMPORTS:
                mathlib_imports.append(line)
        elif line.startswith("import Erdos425"):
            continue
        else:
            body_lines.append(line)
    return mathlib_imports, "\n".join(body_lines).strip("\n")

imports, bodies = [], []
for m in ORDER:
    mi, body = read_module(m)
    for imp in mi:
        if imp not in imports:
            imports.append(imp)
    bodies.append(f"/-! ### From `Erdos425/{m}.lean` -/\n\n{body}")

audit = "\n".join(f"#print axioms {t}" for t in AUDIT)
header = """/-
Erdős #425 — the full Lean project in ONE file:

  theorem erdosF_lower_3499_PNT :
      PrimeNumberTheorem → ∀ c < 3.499,
        ∀ᶠ n in atTop, π(n) + c·n^(3/4)/(log n)^(3/2) ≤ F(n)

with the prime number theorem as the single hypothesis.

Single-file version for lean4web (https://live.lean-lang.org), generated
from https://github.com/KitaKen1/erdos-425-lower-bound-3499-attempt
by exp/08_lean4web.py.  Lean 4.30.0 / mathlib v4.30.0.

All ~5,400 lines of the project are concatenated here in dependency order
(structural theorem, coefficient certificates, KST transfer, gluing,
polarity graph, band data, ε-arithmetic, PNT derivations, finite instance).
The `#print axioms` commands at the very end display the audit: every
theorem depends only on [propext, Classical.choice, Quot.sound] — no
project axioms, no `sorry`.

Note: compiling this file takes ~13 minutes locally; the lean4web server
may time out.  The authoritative check is the local build of the project
(`lake build`), or `lake env lean` on this file.
-/
"""
preamble = """/- Style linters (unused variables / unused simp args / unused tactics)
are silenced below: in this concatenated showcase they only add noise.
Nothing substantive is suppressed — errors are errors regardless of
linter settings, and the `#print axioms` audit at the end is the ground
truth. -/
set_option linter.all false
"""
out = (header + "\n".join(imports) + "\n\n" + preamble + "\n"
       + "\n\n".join(bodies)
       + "\n\n/-! ### Axiom audit -/\n\n" + audit + "\n")
path = os.path.join(OUT, "erdos425.lean")
with open(path, "w", encoding="utf-8") as f:
    f.write(out)
print(f"erdos425.lean: {out.count(chr(10))+1} lines")
