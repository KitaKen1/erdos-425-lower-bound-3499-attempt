# Copy-paste verification in the browser (lean4web)

[`erdos425.lean`](erdos425.lean) is the **entire Lean project in one
self-contained file** (~5,400 lines, only `Mathlib` imports): all twelve
modules concatenated in dependency order, ending with the final theorem

```lean
theorem erdosF_lower_3499_PNT (hPNT : PrimeNumberTheorem) {c : ℝ} (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ)
```

and with `#print axioms` commands for all key theorems, so the audit is
displayed right in the editor: every theorem reports

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

i.e. only mathlib's three standard axioms — no project axioms, no `sorry`.

## How to use it

Paste the file into the Lean web editor at https://live.lean-lang.org,
or open it directly via the editor's `#url=` parameter:

> **[Open erdos425.lean in the web editor](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ferdos-425-lower-bound-3499-attempt%2Fmain%2Flean4web%2Ferdos425.lean)**

Compiling the whole file takes ~13 minutes locally (Apple Silicon, mathlib
cache); the web server is slower. **Checked on the playground on
2026-06-10** ("Latest Mathlib with Lean v4.31.0-rc2"): the file compiles
with zero errors and zero warnings, and the message panel shows exactly
the eleven axiom-audit lines. If the server ever times out, the
authoritative check is the local build:

```bash
cd ../lean
lake exe cache get && lake build               # whole project (parallel, faster)
lake env lean ../lean4web/erdos425.lean        # or this single file as-is
```

What to look at: the absence of errors, and the `#print axioms` output at
the very end of the file. The file sets `linter.all false` so that style
linters (unused variables, unused simp args, …) don't flood the message
panel; this suppresses nothing substantive — errors are unaffected, and
the axiom audit is the ground truth.

This file is generated from the project sources by
[`../exp/08_lean4web.py`](../exp/08_lean4web.py) — it contains no code that
is not in [`../lean/Erdos425/`](../lean/Erdos425/).
