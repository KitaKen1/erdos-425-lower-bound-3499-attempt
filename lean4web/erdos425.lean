/-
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
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum.Prime

/- Style linters (unused variables / unused simp args / unused tactics)
are silenced below: in this concatenated showcase they only add noise.
Nothing substantive is suppressed — errors are errors regardless of
linter settings, and the `#print axioms` audit at the end is the ground
truth. -/
set_option linter.all false

/-! ### From `Erdos425/Sidon.lean` -/

/-
# Erdős Problem #425 — core structural theorem of the band construction

**Theorem.** Let `B` be a set of primes (the *baseline*), and let `F` be a
family of graphs (*bands*) indexed by an arbitrary type `ι`, where each band
is a symmetric, loopless, C₄-free adjacency relation on `ℕ` whose edge
endpoints (*support*) are primes, such that

* supports of distinct bands are disjoint  (*separated supports*), and
* no baseline prime lies in any band's support  (*safe baseline*).

Then `A := B ∪ { p*q | (p,q) an edge of some band }` is **product-Sidon** in
the strong sense: any equality `a*b = c*d` between products of elements of
`A` forces `{a,b} = {c,d}`.

This is the mathematical core of the "12-band polarity-cascade" construction
for the lower bound of Erdős #425; the number 12 plays no role here, so the
theorem is proven for an arbitrary index type.

The three hypotheses are each necessary (see `exp/02_structure_sanity.py`);
in particular, dropping the safe-baseline condition recreates the collision
`2*15 = 3*10` that was discovered (in Lean) at report v241 of the previous
3.499 attempt.

No axioms beyond Lean's kernel and mathlib; no `sorry`.
-/

namespace Erdos425

/-- Strong product-Sidon property: all products of two (not necessarily
distinct) elements are distinct as unordered pairs.  This implies the
`a < b` convention used in Erdős #425. -/
def ProductSidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-! ## Multiset preliminaries -/

/-- A prime dividing a product of primes is one of them. -/
lemma mem_of_prime_dvd_prod {p : ℕ} (hp : p.Prime) :
    ∀ {t : Multiset ℕ}, (∀ q ∈ t, Nat.Prime q) → p ∣ t.prod → p ∈ t := by
  intro t
  induction t using Multiset.induction_on with
  | empty =>
      intro _ hdvd
      rw [Multiset.prod_zero] at hdvd
      exact absurd (Nat.le_of_dvd one_pos hdvd) (by have := hp.two_le; omega)
  | cons a s ih =>
      intro ht hdvd
      rw [Multiset.prod_cons] at hdvd
      rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
      · have hpa : p = a :=
          (Nat.prime_dvd_prime_iff_eq hp (ht a (Multiset.mem_cons_self a s))).1 h
        rw [hpa]; exact Multiset.mem_cons_self a s
      · exact Multiset.mem_cons_of_mem
          (ih (fun q hq => ht q (Multiset.mem_cons_of_mem hq)) h)

/-- Unique factorization, multiset form: two multisets of primes with the
same product are equal. -/
lemma prime_multiset_prod_inj :
    ∀ (s t : Multiset ℕ), (∀ p ∈ s, Nat.Prime p) → (∀ p ∈ t, Nat.Prime p) →
      s.prod = t.prod → s = t := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
      intro t _ ht h
      rw [Multiset.prod_zero] at h
      by_contra hne
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (fun h0 => hne h0.symm)
      have hdvd : a ∣ t.prod := Multiset.dvd_prod ha
      rw [← h] at hdvd
      exact absurd (Nat.le_of_dvd one_pos hdvd) (by have := (ht a ha).two_le; omega)
  | cons p s' ih =>
      intro t hs ht h
      have hp : p.Prime := hs p (Multiset.mem_cons_self p s')
      have hpt : p ∈ t := by
        apply mem_of_prime_dvd_prod hp ht
        rw [← h, Multiset.prod_cons]
        exact Dvd.intro _ rfl
      have ht' : t = p ::ₘ t.erase p := (Multiset.cons_erase hpt).symm
      rw [ht', Multiset.prod_cons, Multiset.prod_cons] at h
      have hprod : s'.prod = (t.erase p).prod :=
        Nat.eq_of_mul_eq_mul_left hp.pos h
      have hs' : s' = t.erase p :=
        ih (t.erase p) (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
          (fun q hq => ht q (Multiset.mem_of_mem_erase hq)) hprod
      rw [ht', hs']

/-- Equality of pair multisets. -/
lemma pair_eq_pair {p q r s : ℕ} (h : ({p, q} : Multiset ℕ) = {r, s}) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons] at h
  rcases Multiset.cons_eq_cons.1 h with ⟨h1, h2⟩ | ⟨_, cs, h1, h2⟩
  · exact Or.inl ⟨h1, Multiset.singleton_inj.1 h2⟩
  · obtain ⟨hqr, hcs⟩ := (Multiset.singleton_eq_cons_iff _).1 h1
    subst hcs
    rw [Multiset.cons_zero] at h2
    exact Or.inr ⟨(Multiset.singleton_inj.1 h2).symm, hqr⟩

/-- Canonical cons form of a pair-plus-pair multiset. -/
lemma quad_form (p q r s : ℕ) :
    ({p, q} : Multiset ℕ) + {r, s} = p ::ₘ q ::ₘ r ::ₘ {s} := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_add,
    Multiset.singleton_add]

/-- Membership in a pair-plus-pair multiset. -/
lemma quad_mem {x p q r s : ℕ} (h : x ∈ ({p, q} : Multiset ℕ) + {r, s}) :
    x = p ∨ x = q ∨ x = r ∨ x = s := by
  rw [quad_form] at h
  simpa [Multiset.mem_cons, Multiset.mem_singleton] using h

private lemma rot3 (x y z : ℕ) (s : Multiset ℕ) :
    x ::ₘ y ::ₘ z ::ₘ s = z ::ₘ x ::ₘ y ::ₘ s := by
  rw [Multiset.cons_swap y z, Multiset.cons_swap x z]

/-- Case `e = a` of `pair4`. -/
private lemma pair4_first {a b c d f g h : ℕ}
    (H : ({a, b} : Multiset ℕ) + {c, d} = {a, f} + {g, h}) :
    (({a, b} : Multiset ℕ) = {a, f} ∧ ({c, d} : Multiset ℕ) = {g, h}) ∨
    (({a, b} : Multiset ℕ) = {g, h} ∧ ({c, d} : Multiset ℕ) = {a, f}) ∨
    (∃ w x y z : ℕ, ({a, b} : Multiset ℕ) = {w, x} ∧ ({c, d} : Multiset ℕ) = {y, z} ∧
        ({a, f} : Multiset ℕ) = {w, y} ∧ ({g, h} : Multiset ℕ) = {x, z}) := by
  rw [quad_form, quad_form] at H
  have H1 : b ::ₘ c ::ₘ ({d} : Multiset ℕ) = f ::ₘ g ::ₘ {h} :=
    (Multiset.cons_inj_right a).1 H
  have hf : f = b ∨ f = c ∨ f = d := by
    have hmem : f ∈ b ::ₘ c ::ₘ ({d} : Multiset ℕ) := by
      rw [H1]; exact Multiset.mem_cons_self f _
    simpa [Multiset.mem_cons, Multiset.mem_singleton] using hmem
  rcases hf with hf | hf | hf
  · -- f = b : pairings agree
    subst hf
    have H2 : c ::ₘ ({d} : Multiset ℕ) = g ::ₘ {h} := (Multiset.cons_inj_right f).1 H1
    refine Or.inl ⟨rfl, ?_⟩
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons]
    exact H2
  · -- f = c : crossing with w=a, x=b, y=c(=f), z=d
    subst hf
    have H1' : f ::ₘ b ::ₘ ({d} : Multiset ℕ) = f ::ₘ g ::ₘ {h} := by
      rw [← H1, Multiset.cons_swap]
    have H2 : b ::ₘ ({d} : Multiset ℕ) = g ::ₘ {h} := (Multiset.cons_inj_right f).1 H1'
    refine Or.inr (Or.inr ⟨a, b, f, d, rfl, rfl, rfl, ?_⟩)
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons]
    exact H2.symm
  · -- f = d : crossing with w=a, x=b, y=d(=f), z=c
    subst hf
    have H1' : f ::ₘ b ::ₘ c ::ₘ (0 : Multiset ℕ) = f ::ₘ g ::ₘ {h} := by
      rw [← Multiset.cons_zero f] at H1
      rw [← H1, rot3 b c f]
    have H2 : b ::ₘ c ::ₘ (0 : Multiset ℕ) = g ::ₘ {h} := (Multiset.cons_inj_right f).1 H1'
    refine Or.inr (Or.inr ⟨a, b, f, c, rfl, Multiset.pair_comm c f, rfl, ?_⟩)
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, ← Multiset.cons_zero c]
    exact H2.symm

/-- **Crossing lemma.**  Two ways of splitting a 4-element multiset into two
pairs: either the pairings agree (possibly swapped), or there is a common
crossing quadruple `w,x,y,z` with `{a,b}={w,x}`, `{c,d}={y,z}`,
`{e,f}={w,y}`, `{g,h}={x,z}`. -/
lemma pair4 {a b c d e f g h : ℕ}
    (H : ({a, b} : Multiset ℕ) + {c, d} = {e, f} + {g, h}) :
    (({a, b} : Multiset ℕ) = {e, f} ∧ ({c, d} : Multiset ℕ) = {g, h}) ∨
    (({a, b} : Multiset ℕ) = {g, h} ∧ ({c, d} : Multiset ℕ) = {e, f}) ∨
    (∃ w x y z : ℕ, ({a, b} : Multiset ℕ) = {w, x} ∧ ({c, d} : Multiset ℕ) = {y, z} ∧
        ({e, f} : Multiset ℕ) = {w, y} ∧ ({g, h} : Multiset ℕ) = {x, z}) := by
  have he : e = a ∨ e = b ∨ e = c ∨ e = d := by
    apply quad_mem (p := a) (q := b) (r := c) (s := d)
    rw [H]
    exact Multiset.mem_add.2 (Or.inl (by
      rw [Multiset.insert_eq_cons]; exact Multiset.mem_cons_self e _))
  rcases he with he | he | he | he
  · subst he; exact pair4_first H
  · -- e = b : swap a and b on the left pair
    subst he
    rw [Multiset.pair_comm a e] at H
    rcases pair4_first H with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨w, x, y, z, h1, h2, h3, h4⟩
    · exact Or.inl ⟨by rw [Multiset.pair_comm a e]; exact h1, h2⟩
    · exact Or.inr (Or.inl ⟨by rw [Multiset.pair_comm a e]; exact h1, h2⟩)
    · exact Or.inr (Or.inr ⟨w, x, y, z,
        by rw [Multiset.pair_comm a e]; exact h1, h2, h3, h4⟩)
  · -- e = c : swap the two left pairs
    subst he
    have H' : ({e, d} : Multiset ℕ) + {a, b} = {e, f} + {g, h} := by
      rw [add_comm]; exact H
    rcases pair4_first H' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨w, x, y, z, h1, h2, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · refine Or.inr (Or.inr ⟨y, z, w, x, h2, h1, ?_, ?_⟩)
      · rw [h3]; exact Multiset.pair_comm w y
      · rw [h4]; exact Multiset.pair_comm x z
  · -- e = d : both swaps
    subst he
    have H' : ({e, c} : Multiset ℕ) + {a, b} = {e, f} + {g, h} := by
      rw [Multiset.pair_comm e c, add_comm]
      exact H
    rcases pair4_first H' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨w, x, y, z, h1, h2, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h2, by rw [Multiset.pair_comm c e]; exact h1⟩)
    · exact Or.inl ⟨h2, by rw [Multiset.pair_comm c e]; exact h1⟩
    · refine Or.inr (Or.inr ⟨y, z, w, x, h2, ?_, ?_, ?_⟩)
      · rw [Multiset.pair_comm c e]; exact h1
      · rw [h3]; exact Multiset.pair_comm w y
      · rw [h4]; exact Multiset.pair_comm x z

/-- Product of a pair-multiset equality. -/
lemma prod_of_pair_eq {p q r s : ℕ} (h : ({p, q} : Multiset ℕ) = {r, s}) :
    p * q = r * s := by
  have hc := congrArg Multiset.prod h
  rwa [Multiset.prod_pair, Multiset.prod_pair] at hc

/-! ## Band families -/

/-- A family of bands: symmetric, loopless, C₄-free graphs on `ℕ` whose
edge endpoints are prime. -/
structure BandFamily (ι : Type*) where
  /-- adjacency relation of band `i` -/
  Adj : ι → ℕ → ℕ → Prop
  symm : ∀ i p q, Adj i p q → Adj i q p
  loopless : ∀ i p, ¬ Adj i p p
  prime_of_adj : ∀ i p q, Adj i p q → Nat.Prime p
  c4free : ∀ (i : ι) (w x y z : ℕ), w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
      Adj i w x → Adj i x y → Adj i y z → Adj i z w → False

namespace BandFamily

variable {ι : Type*} {F : BandFamily ι}

/-- `p` is a vertex of band `i`. -/
def InSupport (F : BandFamily ι) (i : ι) (p : ℕ) : Prop := ∃ q, F.Adj i p q

/-- Supports of distinct bands are disjoint. -/
def Separated (F : BandFamily ι) : Prop :=
  ∀ i j p, F.InSupport i p → F.InSupport j p → i = j

/-- The baseline avoids all band supports. -/
def SafeBaseline (F : BandFamily ι) (B : Set ℕ) : Prop :=
  ∀ i p, p ∈ B → ¬ F.InSupport i p

/-- The set of semiprimes contributed by the bands. -/
def edgeProducts (F : BandFamily ι) : Set ℕ :=
  {m | ∃ i p q, F.Adj i p q ∧ m = p * q}

/-- The constructed set: baseline primes plus band semiprimes. -/
def carrier (F : BandFamily ι) (B : Set ℕ) : Set ℕ := B ∪ F.edgeProducts

lemma prime_right {i : ι} {p q : ℕ} (h : F.Adj i p q) : Nat.Prime q :=
  F.prime_of_adj i q p (F.symm i p q h)

lemma inSupport_left {i : ι} {p q : ℕ} (h : F.Adj i p q) : F.InSupport i p := ⟨q, h⟩

lemma inSupport_right {i : ι} {p q : ℕ} (h : F.Adj i p q) : F.InSupport i q :=
  ⟨p, F.symm i p q h⟩

/-- Transport adjacency along a pair-multiset equality. -/
lemma adj_of_pair_eq {i : ι} {p q w x : ℕ}
    (hpair : ({p, q} : Multiset ℕ) = {w, x}) (h : F.Adj i p q) : F.Adj i w x := by
  rcases pair_eq_pair hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact h
  · rw [← h2, ← h1]; exact F.symm i p q h

/-- **Same-band case**: two pairings of a 4-prime multiset by edges of one
C₄-free loopless band must agree up to swap. -/
lemma sameBand (i : ι) {p q r s p' q' r' s' : ℕ}
    (h1 : F.Adj i p q) (h2 : F.Adj i r s) (h3 : F.Adj i p' q') (h4 : F.Adj i r' s')
    (H : ({p, q} : Multiset ℕ) + {r, s} = {p', q'} + {r', s'}) :
    (p * q = p' * q' ∧ r * s = r' * s') ∨ (p * q = r' * s' ∧ r * s = p' * q') := by
  rcases pair4 H with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨w, x, y, z, hpq, hrs, hef, hgh⟩
  · exact Or.inl ⟨prod_of_pair_eq h5, prod_of_pair_eq h6⟩
  · exact Or.inr ⟨prod_of_pair_eq h5, prod_of_pair_eq h6⟩
  · -- crossing: edges wx, yz, wy, xz are all present
    have h_wx : F.Adj i w x := adj_of_pair_eq hpq h1
    have h_yz : F.Adj i y z := adj_of_pair_eq hrs h2
    have h_wy : F.Adj i w y := adj_of_pair_eq hef h3
    have h_xz : F.Adj i x z := adj_of_pair_eq hgh h4
    have hwx : w ≠ x := fun h => F.loopless i w (h ▸ h_wx)
    have hyz : y ≠ z := fun h => F.loopless i y (h ▸ h_yz)
    have hwy : w ≠ y := fun h => F.loopless i w (h ▸ h_wy)
    have hxz : x ≠ z := fun h => F.loopless i x (h ▸ h_xz)
    by_cases hwz : w = z
    · -- degenerate diagonal w = z : the pairings are swapped
      subst hwz
      refine Or.inr ⟨?_, ?_⟩
      · rw [prod_of_pair_eq hpq, prod_of_pair_eq hgh, Nat.mul_comm]
      · rw [prod_of_pair_eq hrs, prod_of_pair_eq hef, Nat.mul_comm]
    by_cases hxy : x = y
    · -- degenerate diagonal x = y : the pairings agree
      subst hxy
      refine Or.inl ⟨?_, ?_⟩
      · rw [prod_of_pair_eq hpq, prod_of_pair_eq hef]
      · rw [prod_of_pair_eq hrs, prod_of_pair_eq hgh]
    · -- four distinct vertices: genuine C₄  w–x–z–y–w
      exact absurd rfl fun (_ : w = w) => F.c4free i w x z y hwx hwz hwy hxz hxy
        (fun h => hyz h.symm) h_wx h_xz (F.symm i y z h_yz) (F.symm i w y h_wy)

/-- **Aligned cross-band case**: bands `i ≠ j`, primed edges in the same
bands respectively. -/
lemma crossBandAligned (hsep : F.Separated) {i j : ι} (hij : i ≠ j)
    {p q r s p' q' r' s' : ℕ}
    (h1 : F.Adj i p q) (h2 : F.Adj j r s) (h3 : F.Adj i p' q') (h4 : F.Adj j r' s')
    (H : ({p, q} : Multiset ℕ) + {r, s} = {p', q'} + {r', s'}) :
    p * q = p' * q' ∧ r * s = r' * s' := by
  have hsep' : ∀ x, F.InSupport i x → F.InSupport j x → False :=
    fun x hxi hxj => hij (hsep i j x hxi hxj)
  -- p' is among p,q,r,s; the j-side options contradict separation
  have hp' : p' = p ∨ p' = q ∨ p' = r ∨ p' = s := by
    apply quad_mem (p := p) (q := q) (r := r) (s := s)
    rw [H]
    exact Multiset.mem_add.2 (Or.inl (by
      rw [Multiset.insert_eq_cons]; exact Multiset.mem_cons_self p' _))
  have hp'i : F.InSupport i p' := inSupport_left h3
  have hq'i : F.InSupport i q' := inSupport_right h3
  rcases hp' with hp' | hp' | hp' | hp'
  · -- p' = p
    subst hp'
    rw [quad_form, quad_form] at H
    have H1 : q ::ₘ r ::ₘ ({s} : Multiset ℕ) = q' ::ₘ r' ::ₘ {s'} :=
      (Multiset.cons_inj_right p').1 H
    have hq' : q' = q ∨ q' = r ∨ q' = s := by
      have hmem : q' ∈ q ::ₘ r ::ₘ ({s} : Multiset ℕ) := by
        rw [H1]; exact Multiset.mem_cons_self q' _
      simpa [Multiset.mem_cons, Multiset.mem_singleton] using hmem
    rcases hq' with hq' | hq' | hq'
    · subst hq'
      have H2 : r ::ₘ ({s} : Multiset ℕ) = r' ::ₘ {s'} :=
        (Multiset.cons_inj_right q').1 H1
      refine ⟨rfl, prod_of_pair_eq ?_⟩
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons]
      exact H2
    · exact absurd (hq' ▸ inSupport_left h2) (fun h => hsep' q' hq'i h)
    · exact absurd (hq' ▸ inSupport_right h2) (fun h => hsep' q' hq'i h)
  · -- p' = q
    subst hp'
    rw [quad_form, quad_form] at H
    rw [Multiset.cons_swap] at H
    have H1 : p ::ₘ r ::ₘ ({s} : Multiset ℕ) = q' ::ₘ r' ::ₘ {s'} :=
      (Multiset.cons_inj_right p').1 H
    have hq' : q' = p ∨ q' = r ∨ q' = s := by
      have hmem : q' ∈ p ::ₘ r ::ₘ ({s} : Multiset ℕ) := by
        rw [H1]; exact Multiset.mem_cons_self q' _
      simpa [Multiset.mem_cons, Multiset.mem_singleton] using hmem
    rcases hq' with hq' | hq' | hq'
    · subst hq'
      have H2 : r ::ₘ ({s} : Multiset ℕ) = r' ::ₘ {s'} :=
        (Multiset.cons_inj_right q').1 H1
      refine ⟨Nat.mul_comm _ _, prod_of_pair_eq ?_⟩
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons]
      exact H2
    · exact absurd (hq' ▸ inSupport_left h2) (fun h => hsep' q' hq'i h)
    · exact absurd (hq' ▸ inSupport_right h2) (fun h => hsep' q' hq'i h)
  · exact absurd (hp' ▸ inSupport_left h2) (fun h => hsep' p' hp'i h)
  · exact absurd (hp' ▸ inSupport_right h2) (fun h => hsep' p' hp'i h)

/-- **Edge–edge case**: two pairings of a 4-prime multiset by edges of a
separated band family must agree up to swap. -/
lemma edgeEdge (hsep : F.Separated) {i j k l : ι} {p q r s p' q' r' s' : ℕ}
    (h1 : F.Adj i p q) (h2 : F.Adj j r s) (h3 : F.Adj k p' q') (h4 : F.Adj l r' s')
    (H : ({p, q} : Multiset ℕ) + {r, s} = {p', q'} + {r', s'}) :
    (p * q = p' * q' ∧ r * s = r' * s') ∨ (p * q = r' * s' ∧ r * s = p' * q') := by
  -- locate the bands of the primed edges
  have hp'_mem : p' = p ∨ p' = q ∨ p' = r ∨ p' = s := by
    apply quad_mem (p := p) (q := q) (r := r) (s := s)
    rw [H]
    exact Multiset.mem_add.2 (Or.inl (by
      rw [Multiset.insert_eq_cons]; exact Multiset.mem_cons_self p' _))
  have hr'_mem : r' = p ∨ r' = q ∨ r' = r ∨ r' = s := by
    apply quad_mem (p := p) (q := q) (r := r) (s := s)
    rw [H]
    exact Multiset.mem_add.2 (Or.inr (by
      rw [Multiset.insert_eq_cons]; exact Multiset.mem_cons_self r' _))
  have hk : k = i ∨ k = j := by
    rcases hp'_mem with h | h | h | h
    · exact Or.inl (hsep k i p' (inSupport_left h3) (h ▸ inSupport_left h1))
    · exact Or.inl (hsep k i p' (inSupport_left h3) (h ▸ inSupport_right h1))
    · exact Or.inr (hsep k j p' (inSupport_left h3) (h ▸ inSupport_left h2))
    · exact Or.inr (hsep k j p' (inSupport_left h3) (h ▸ inSupport_right h2))
  have hl : l = i ∨ l = j := by
    rcases hr'_mem with h | h | h | h
    · exact Or.inl (hsep l i r' (inSupport_left h4) (h ▸ inSupport_left h1))
    · exact Or.inl (hsep l i r' (inSupport_left h4) (h ▸ inSupport_right h1))
    · exact Or.inr (hsep l j r' (inSupport_left h4) (h ▸ inSupport_left h2))
    · exact Or.inr (hsep l j r' (inSupport_left h4) (h ▸ inSupport_right h2))
  by_cases hij : i = j
  · -- all four edges live in band i
    have hk' : k = i := by
      rcases hk with h | h
      · exact h
      · exact h.trans hij.symm
    have hl' : l = i := by
      rcases hl with h | h
      · exact h
      · exact h.trans hij.symm
    rw [← hij] at h2
    rw [hk'] at h3
    rw [hl'] at h4
    exact sameBand i h1 h2 h3 h4 H
  · -- i ≠ j
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · -- k = i, l = i : impossible, the multiset must contain r ∈ supp j
      exfalso
      rw [hk] at h3
      rw [hl] at h4
      have hr_mem : r = p' ∨ r = q' ∨ r = r' ∨ r = s' := by
        apply quad_mem (p := p') (q := q') (r := r') (s := s')
        rw [← H]
        exact Multiset.mem_add.2 (Or.inr (by
          rw [Multiset.insert_eq_cons]; exact Multiset.mem_cons_self r _))
      have hrj : F.InSupport j r := inSupport_left h2
      rcases hr_mem with h | h | h | h
      · exact hij (hsep i j r (h ▸ inSupport_left h3) hrj)
      · exact hij (hsep i j r (h ▸ inSupport_right h3) hrj)
      · exact hij (hsep i j r (h ▸ inSupport_left h4) hrj)
      · exact hij (hsep i j r (h ▸ inSupport_right h4) hrj)
    · -- k = i, l = j : aligned
      rw [hk] at h3
      rw [hl] at h4
      exact Or.inl (crossBandAligned hsep hij h1 h2 h3 h4 H)
    · -- k = j, l = i : crossed
      rw [hk] at h3
      rw [hl] at h4
      have H' : ({p, q} : Multiset ℕ) + {r, s} = {r', s'} + {p', q'} := by
        rw [H, add_comm]
      have hres := crossBandAligned hsep hij h1 h2 h4 h3 H'
      exact Or.inr ⟨hres.1, hres.2⟩
    · -- k = j, l = j : impossible, the multiset must contain p ∈ supp i
      exfalso
      rw [hk] at h3
      rw [hl] at h4
      have hp_mem : p = p' ∨ p = q' ∨ p = r' ∨ p = s' := by
        apply quad_mem (p := p') (q := q') (r := r') (s := s')
        rw [← H]
        exact Multiset.mem_add.2 (Or.inl (by
          rw [Multiset.insert_eq_cons]; exact Multiset.mem_cons_self p _))
      have hpi : F.InSupport i p := inSupport_left h1
      rcases hp_mem with h | h | h | h
      · exact hij (hsep i j p hpi (h ▸ inSupport_left h3))
      · exact hij (hsep i j p hpi (h ▸ inSupport_right h3))
      · exact hij (hsep i j p hpi (h ▸ inSupport_left h4))
      · exact hij (hsep i j p hpi (h ▸ inSupport_right h4))

/-- **Baseline–edge case**: a baseline prime times an edge product equals a
baseline prime times an edge product only trivially. -/
lemma baselineEdge {B : Set ℕ} (hsafe : F.SafeBaseline B) {i j : ι}
    {a c p q p' q' : ℕ} (ha : a ∈ B) (hc : c ∈ B)
    (h1 : F.Adj i p q) (h2 : F.Adj j p' q')
    (H : ({a} : Multiset ℕ) + {p, q} = {c} + {p', q'}) :
    a = c ∧ p * q = p' * q' := by
  rw [Multiset.singleton_add, Multiset.singleton_add] at H
  have hac : a = c ∨ a = p' ∨ a = q' := by
    have hmem : a ∈ c ::ₘ ({p', q'} : Multiset ℕ) := by
      rw [← H]; exact Multiset.mem_cons_self a _
    simpa [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] using hmem
  rcases hac with hac | hac | hac
  · subst hac
    have H1 : ({p, q} : Multiset ℕ) = {p', q'} := (Multiset.cons_inj_right a).1 H
    exact ⟨rfl, prod_of_pair_eq H1⟩
  · exact absurd (hac ▸ inSupport_left h2) (hsafe j a ha)
  · exact absurd (hac ▸ inSupport_right h2) (hsafe j a ha)

/-! ## Main theorem -/

/-- **Main structural theorem.**  For any band family with separated supports
and a safe prime baseline, the constructed set is product-Sidon. -/
theorem productSidon_carrier (F : BandFamily ι) {B : Set ℕ}
    (hB : ∀ p ∈ B, Nat.Prime p) (hsep : F.Separated) (hsafe : F.SafeBaseline B) :
    ProductSidon (F.carrier B) := by
  have prime_pair : ∀ {i : ι} {p q : ℕ}, F.Adj i p q →
      ∀ x ∈ ({p, q} : Multiset ℕ), Nat.Prime x := by
    intro i p q h x hx
    rw [Multiset.insert_eq_cons] at hx
    rcases Multiset.mem_cons.1 hx with hx | hx
    · rw [hx]; exact F.prime_of_adj i p q h
    · rw [Multiset.mem_singleton.1 hx]; exact prime_right h
  have prime_single : ∀ {a : ℕ}, a ∈ B → ∀ x ∈ ({a} : Multiset ℕ), Nat.Prime x := by
    intro a ha x hx
    rw [Multiset.mem_singleton.1 hx]; exact hB a ha
  have prime_add : ∀ {s t : Multiset ℕ},
      (∀ x ∈ s, Nat.Prime x) → (∀ x ∈ t, Nat.Prime x) →
      ∀ x ∈ s + t, Nat.Prime x := by
    intro s t hs ht x hx
    rcases Multiset.mem_add.1 hx with h | h
    · exact hs x h
    · exact ht x h
  intro a ha b hb c hc d hd heq
  simp only [carrier, edgeProducts, Set.mem_union, Set.mem_setOf_eq] at ha hb hc hd
  rcases ha with ha | ⟨i, p, q, hadj_a, rfl⟩ <;>
    rcases hb with hb | ⟨j, r, s, hadj_b, rfl⟩ <;>
      rcases hc with hc | ⟨k, p', q', hadj_c, rfl⟩ <;>
        rcases hd with hd | ⟨l, r', s', hadj_d, rfl⟩
  -- 1. BBBB
  · have key : ({a} : Multiset ℕ) + {b} = {c} + {d} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_single ha) (prime_single hb))
        (prime_add (prime_single hc) (prime_single hd))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    rw [Multiset.singleton_add, Multiset.singleton_add] at key
    have key' : ({a, b} : Multiset ℕ) = {c, d} := by
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons]; exact key
    exact pair_eq_pair key'
  -- 2. BBBE : card 2 = 3, impossible
  · exfalso
    have key : ({a} : Multiset ℕ) + {b} = {c} + {r', s'} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_single ha) (prime_single hb))
        (prime_add (prime_single hc) (prime_pair hadj_d))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hcard := congrArg Multiset.card key
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Nat.reduceAdd] at hcard
    omega
  -- 3. BBEB : card 2 = 3, impossible
  · exfalso
    have key : ({a} : Multiset ℕ) + {b} = {p', q'} + {d} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_single ha) (prime_single hb))
        (prime_add (prime_pair hadj_c) (prime_single hd))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hcard := congrArg Multiset.card key
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Nat.reduceAdd] at hcard
    omega
  -- 4. BBEE : card 2 = 4, impossible
  · exfalso
    have key : ({a} : Multiset ℕ) + {b} = {p', q'} + {r', s'} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_single ha) (prime_single hb))
        (prime_add (prime_pair hadj_c) (prime_pair hadj_d))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hcard := congrArg Multiset.card key
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Nat.reduceAdd] at hcard
    omega
  -- 5. BEBB : card 3 = 2, impossible
  · exfalso
    have key : ({a} : Multiset ℕ) + {r, s} = {c} + {d} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_single ha) (prime_pair hadj_b))
        (prime_add (prime_single hc) (prime_single hd))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hcard := congrArg Multiset.card key
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Nat.reduceAdd] at hcard
    omega
  -- 6. BEBE
  · have key : ({a} : Multiset ℕ) + {r, s} = {c} + {r', s'} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_single ha) (prime_pair hadj_b))
        (prime_add (prime_single hc) (prime_pair hadj_d))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hres := baselineEdge hsafe ha hc hadj_b hadj_d key
    exact Or.inl ⟨hres.1, hres.2⟩
  -- 7. BEEB
  · have key : ({a} : Multiset ℕ) + {r, s} = {d} + {p', q'} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_single ha) (prime_pair hadj_b))
        (prime_add (prime_single hd) (prime_pair hadj_c))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hres := baselineEdge hsafe ha hd hadj_b hadj_c key
    exact Or.inr ⟨hres.1, hres.2⟩
  -- 8. BEEE : card 3 = 4, impossible
  · exfalso
    have key : ({a} : Multiset ℕ) + {r, s} = {p', q'} + {r', s'} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_single ha) (prime_pair hadj_b))
        (prime_add (prime_pair hadj_c) (prime_pair hadj_d))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hcard := congrArg Multiset.card key
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Nat.reduceAdd] at hcard
    omega
  -- 9. EBBB : card 3 = 2, impossible
  · exfalso
    have key : ({p, q} : Multiset ℕ) + {b} = {c} + {d} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_pair hadj_a) (prime_single hb))
        (prime_add (prime_single hc) (prime_single hd))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hcard := congrArg Multiset.card key
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Nat.reduceAdd] at hcard
    omega
  -- 10. EBBE
  · have key : ({b} : Multiset ℕ) + {p, q} = {c} + {r', s'} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_single hb) (prime_pair hadj_a))
        (prime_add (prime_single hc) (prime_pair hadj_d))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hres := baselineEdge hsafe hb hc hadj_a hadj_d key
    exact Or.inr ⟨hres.2, hres.1⟩
  -- 11. EBEB
  · have key : ({b} : Multiset ℕ) + {p, q} = {d} + {p', q'} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_single hb) (prime_pair hadj_a))
        (prime_add (prime_single hd) (prime_pair hadj_c))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hres := baselineEdge hsafe hb hd hadj_a hadj_c key
    exact Or.inl ⟨hres.2, hres.1⟩
  -- 12. EBEE : card 3 = 4, impossible
  · exfalso
    have key : ({p, q} : Multiset ℕ) + {b} = {p', q'} + {r', s'} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_pair hadj_a) (prime_single hb))
        (prime_add (prime_pair hadj_c) (prime_pair hadj_d))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hcard := congrArg Multiset.card key
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Nat.reduceAdd] at hcard
    omega
  -- 13. EEBB : card 4 = 2, impossible
  · exfalso
    have key : ({p, q} : Multiset ℕ) + {r, s} = {c} + {d} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_pair hadj_a) (prime_pair hadj_b))
        (prime_add (prime_single hc) (prime_single hd))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hcard := congrArg Multiset.card key
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Nat.reduceAdd] at hcard
    omega
  -- 14. EEBE : card 4 = 3, impossible
  · exfalso
    have key : ({p, q} : Multiset ℕ) + {r, s} = {c} + {r', s'} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_pair hadj_a) (prime_pair hadj_b))
        (prime_add (prime_single hc) (prime_pair hadj_d))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hcard := congrArg Multiset.card key
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Nat.reduceAdd] at hcard
    omega
  -- 15. EEEB : card 4 = 3, impossible
  · exfalso
    have key : ({p, q} : Multiset ℕ) + {r, s} = {p', q'} + {d} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_pair hadj_a) (prime_pair hadj_b))
        (prime_add (prime_pair hadj_c) (prime_single hd))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    have hcard := congrArg Multiset.card key
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Nat.reduceAdd] at hcard
    omega
  -- 16. EEEE
  · have key : ({p, q} : Multiset ℕ) + {r, s} = {p', q'} + {r', s'} :=
      prime_multiset_prod_inj _ _
        (prime_add (prime_pair hadj_a) (prime_pair hadj_b))
        (prime_add (prime_pair hadj_c) (prime_pair hadj_d))
        (by
          simp only [Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_pair]
          first
          | exact heq
          | (rw [heq]; ring)
          | (rw [← heq]; ring)
          | rw [heq]
          | rw [← heq]
          | exact (Nat.mul_comm _ _).trans (heq.trans (Nat.mul_comm _ _)))
    exact edgeEdge hsep hadj_a hadj_b hadj_c hadj_d key

/-- The `a < b` convention of Erdős #425 follows. -/
theorem strict_pairs_distinct (F : BandFamily ι) {B : Set ℕ}
    (hB : ∀ p ∈ B, Nat.Prime p) (hsep : F.Separated) (hsafe : F.SafeBaseline B)
    {a b c d : ℕ} (ha : a ∈ F.carrier B) (hb : b ∈ F.carrier B)
    (hc : c ∈ F.carrier B) (hd : d ∈ F.carrier B)
    (hab : a < b) (hcd : c < d) (heq : a * b = c * d) : a = c ∧ b = d := by
  rcases F.productSidon_carrier hB hsep hsafe a ha b hb c hc d hd heq with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · subst h1 h2; omega

end BandFamily

end Erdos425

/-! ### From `Erdos425/Coefficient.lean` -/

/-
# The 12-band coefficient:  C12 > 3.499  (a real-number theorem)

`C12` is the leading coefficient of the 12-band polarity-cascade
construction for the lower bound of Erdős #425:

  C12 = tail + Σ_{i=0}^{11} G(aᵢ, bᵢ; cᵢ, dᵢ)

with
  G(a,b;c,d)  = √2/√(P+D) · (P² + 2J),  P = b-a, D = d-c,
  J (mid case, c < 1/b < d) = (b-a)(1/b - c) + log(db) - a(d - 1/b),
  J (top case, 1/b ≤ c)     = log(d/c) - a(d - c),
  tail = 2√2·√(a₀(2 - a₀B₁₂)).

The band parameters are the exact decimal values of the v23 certificate of
the 3.499 attempt.  We prove `C12 > 3.499` in ℝ: every logarithm is bounded
below through `Real.exp_bound'` (degree-10 Taylor polynomial of `exp` with
explicit remainder), every square root through squaring, and all remaining
arithmetic is exact rational evaluation by `norm_num`.

The witnesses (λᵢ, sᵢ, t) were generated and pre-verified in exact rational
arithmetic by `exp/04_coeff_witness.py`; the value of `C12` itself was
re-computed with rigorous interval arithmetic by `exp/01_interval_c12.py`:

  C12 = 3.499017788035398704607695…

This file is auto-generated by `exp/04_coeff_witness.py`.
No axioms beyond mathlib's standard three; no `sorry`.
-/

namespace Erdos425

/-- The layered-tail contribution `2√2·√(t(2-tB))`. -/
noncomputable def layeredTail (t B : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.sqrt (t * (2 - t * B))

/-- Candidate-area integral, middle case `c < 1/b < d ≤ 1/a`. -/
noncomputable def bandJmid (a b c d : ℝ) : ℝ :=
  (b - a) * (1 / b - c) + Real.log (d * b) - a * (d - 1 / b)

/-- Candidate-area integral, top case `1/b ≤ c < d ≤ 1/a`. -/
noncomputable def bandJtop (a b c d : ℝ) : ℝ :=
  Real.log (d / c) - a * (d - c)

/-- Single-band leading coefficient `√2/√(P+D)·(P²+2J)`. -/
noncomputable def bandG (a b c d J : ℝ) : ℝ :=
  Real.sqrt 2 / Real.sqrt ((b - a) + (d - c)) * ((b - a) ^ 2 + 2 * J)

/-- The full 12-band coefficient (tail + 12 bands, v23 parameters). -/
noncomputable def C12 : ℝ :=
  layeredTail 2.198e-8 15190000
  + bandG 2.198e-8 1.183e-7 3076000 15190000 (bandJmid 2.198e-8 1.183e-7 3076000 15190000)
  + bandG 1.183e-7 5.521e-7 689800 3076000 (bandJmid 1.183e-7 5.521e-7 689800 3076000)
  + bandG 5.521e-7 2.395e-6 162600 689800 (bandJmid 5.521e-7 2.395e-6 162600 689800)
  + bandG 2.395e-6 1.002e-5 39290 162600 (bandJmid 2.395e-6 1.002e-5 39290 162600)
  + bandG 1.002e-5 4.120e-5 9609 39290 (bandJmid 1.002e-5 4.120e-5 9609 39290)
  + bandG 4.120e-5 1.679e-4 2365 9609 (bandJmid 4.120e-5 1.679e-4 2365 9609)
  + bandG 1.679e-4 6.811e-4 583.6 2365 (bandJmid 1.679e-4 6.811e-4 583.6 2365)
  + bandG 6.811e-4 2.757e-3 144.3 583.6 (bandJmid 6.811e-4 2.757e-3 144.3 583.6)
  + bandG 2.757e-3 1.115e-2 35.69 144.3 (bandJmid 2.757e-3 1.115e-2 35.69 144.3)
  + bandG 1.115e-2 4.509e-2 8.838 35.69 (bandJmid 1.115e-2 4.509e-2 8.838 35.69)
  + bandG 4.509e-2 1.837e-1 2.221 8.838 (bandJmid 4.509e-2 1.837e-1 2.221 8.838)
  + bandG 1.837e-1 1 1 2.221 (bandJtop 1.837e-1 1 1 2.221)

/-! ## Certified lower-bound helpers -/

/-- Taylor lower bound for the logarithm: if the degree-10 Taylor upper
bound of `exp l` is at most `x`, then `l ≤ log x`. -/
lemma le_log_of_taylor {l x : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hx : 0 < x)
    (h : (∑ m ∈ Finset.range 10, l ^ m / m.factorial) + l ^ 10 * 11 / 36288000 ≤ x) :
    l ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le hx]
  refine le_trans (le_trans (Real.exp_bound' h0 h1 (n := 10) (by norm_num)) ?_) h
  norm_num [Nat.factorial]

/-- Square-root ratio lower bound via squaring. -/
lemma sqrt_ratio_lower {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c)
    (h : s ^ 2 * c ≤ 2) : s ≤ Real.sqrt 2 / Real.sqrt c := by
  have hsc : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 hc
  rw [le_div_iff₀ hsc]
  have hnn : 0 ≤ s * Real.sqrt c := mul_nonneg hs hsc.le
  rw [Real.le_sqrt hnn (by norm_num)]
  calc (s * Real.sqrt c) ^ 2 = s ^ 2 * Real.sqrt c ^ 2 := by ring
    _ = s ^ 2 * c := by rw [Real.sq_sqrt hc.le]
    _ ≤ 2 := h

/-- Tail lower bound via squaring: `t² ≤ 8m → t ≤ 2√2·√m`. -/
lemma tail_lower {t a B : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ a * (2 - a * B))
    (h : t ^ 2 ≤ 8 * (a * (2 - a * B))) : t ≤ layeredTail a B := by
  unfold layeredTail
  set m := a * (2 - a * B) with hmdef
  have key : 2 * Real.sqrt 2 * Real.sqrt m = Real.sqrt (8 * m) := by
    rw [show (8 : ℝ) * m = (2 * Real.sqrt 2) ^ 2 * m by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring]
    rw [Real.sqrt_mul (by positivity) m, Real.sqrt_sq (by positivity)]
  rw [key, Real.le_sqrt ht (by positivity)]
  exact h

/-- Band lower bound: a rational `s ≤ √2/√(P+D)` and a rational `j ≤ J`
give a rational lower bound for `bandG`. -/
lemma bandG_lower {a b c d J s j : ℝ} (hs : 0 ≤ s)
    (hc : 0 < (b - a) + (d - c)) (hsq : s ^ 2 * ((b - a) + (d - c)) ≤ 2)
    (hJ : j ≤ J) (hj : 0 ≤ (b - a) ^ 2 + 2 * j) :
    s * ((b - a) ^ 2 + 2 * j) ≤ bandG a b c d J := by
  unfold bandG
  have h1 : s ≤ Real.sqrt 2 / Real.sqrt ((b - a) + (d - c)) :=
    sqrt_ratio_lower hs hc hsq
  have h2 : (b - a) ^ 2 + 2 * j ≤ (b - a) ^ 2 + 2 * J := by linarith
  exact mul_le_mul h1 h2 hj (by positivity)

/-- Transport a log lower bound into `bandJmid`. -/
lemma bandJmid_lower {a b c d l : ℝ} (h : l ≤ Real.log (d * b)) :
    (b - a) * (1 / b - c) + l - a * (d - 1 / b) ≤ bandJmid a b c d := by
  unfold bandJmid; linarith

/-- Transport a log lower bound into `bandJtop`. -/
lemma bandJtop_lower {a b c d l : ℝ} (h : l ≤ Real.log (d / c)) :
    l - a * (d - c) ≤ bandJtop a b c d := by
  unfold bandJtop; linarith

/-! ## The main numeric theorem -/

set_option maxHeartbeats 4000000 in
/-- **Certified coefficient bound**: the 12-band polarity-cascade
coefficient exceeds 3.499. -/
theorem C12_gt_3499 : (3.499 : ℝ) < C12 := by
  -- tail: t = 0.000541268,  t² ≤ 8·a₀(2-a₀B₁₂)
  have htail : (0.000541268 : ℝ) ≤ layeredTail 2.198e-8 15190000 := by
    apply tail_lower (by norm_num) (by norm_num)
    norm_num
  -- band_0: λ = 0.586105808, s = 0.000406322
  have hlog0 : (0.586105808 : ℝ) ≤ Real.log ((15190000 : ℝ) * 1.183e-7) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ0 : (((1.183e-7 : ℝ) - 2.198e-8) * (1/1.183e-7 - 3076000) + 0.586105808 - 2.198e-8 * (15190000 - 1/1.183e-7) : ℝ) ≤ bandJmid 2.198e-8 1.183e-7 3076000 15190000 := bandJmid_lower hlog0
  have hG0 : (0.000406322 : ℝ) * (((1.183e-7 : ℝ) - 2.198e-8) ^ 2 + 2 * (((1.183e-7 : ℝ) - 2.198e-8) * (1/1.183e-7 - 3076000) + 0.586105808 - 2.198e-8 * (15190000 - 1/1.183e-7))) ≤
      bandG 2.198e-8 1.183e-7 3076000 15190000 (bandJmid 2.198e-8 1.183e-7 3076000 15190000) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ0 (by norm_num)
  -- band_1: λ = 0.529603961, s = 0.000915506
  have hlog1 : (0.529603961 : ℝ) ≤ Real.log ((3076000 : ℝ) * 5.521e-7) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ1 : (((5.521e-7 : ℝ) - 1.183e-7) * (1/5.521e-7 - 689800) + 0.529603961 - 1.183e-7 * (3076000 - 1/5.521e-7) : ℝ) ≤ bandJmid 1.183e-7 5.521e-7 689800 3076000 := bandJmid_lower hlog1
  have hG1 : (0.000915506 : ℝ) * (((5.521e-7 : ℝ) - 1.183e-7) ^ 2 + 2 * (((5.521e-7 : ℝ) - 1.183e-7) * (1/5.521e-7 - 689800) + 0.529603961 - 1.183e-7 * (3076000 - 1/5.521e-7))) ≤
      bandG 1.183e-7 5.521e-7 689800 3076000 (bandJmid 1.183e-7 5.521e-7 689800 3076000) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ1 (by norm_num)
  -- band_2: λ = 0.502029652, s = 0.001947723
  have hlog2 : (0.502029652 : ℝ) ≤ Real.log ((689800 : ℝ) * 2.395e-6) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ2 : (((2.395e-6 : ℝ) - 5.521e-7) * (1/2.395e-6 - 162600) + 0.502029652 - 5.521e-7 * (689800 - 1/2.395e-6) : ℝ) ≤ bandJmid 5.521e-7 2.395e-6 162600 689800 := bandJmid_lower hlog2
  have hG2 : (0.001947723 : ℝ) * (((2.395e-6 : ℝ) - 5.521e-7) ^ 2 + 2 * (((2.395e-6 : ℝ) - 5.521e-7) * (1/2.395e-6 - 162600) + 0.502029652 - 5.521e-7 * (689800 - 1/2.395e-6))) ≤
      bandG 5.521e-7 2.395e-6 162600 689800 (bandJmid 5.521e-7 2.395e-6 162600 689800) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ2 (by norm_num)
  -- band_3: λ = 0.488121013, s = 0.004027317
  have hlog3 : (0.488121013 : ℝ) ≤ Real.log ((162600 : ℝ) * 1.002e-5) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ3 : (((1.002e-5 : ℝ) - 2.395e-6) * (1/1.002e-5 - 39290) + 0.488121013 - 2.395e-6 * (162600 - 1/1.002e-5) : ℝ) ≤ bandJmid 2.395e-6 1.002e-5 39290 162600 := bandJmid_lower hlog3
  have hG3 : (0.004027317 : ℝ) * (((1.002e-5 : ℝ) - 2.395e-6) ^ 2 + 2 * (((1.002e-5 : ℝ) - 2.395e-6) * (1/1.002e-5 - 39290) + 0.488121013 - 2.395e-6 * (162600 - 1/1.002e-5))) ≤
      bandG 2.395e-6 1.002e-5 39290 162600 (bandJmid 2.395e-6 1.002e-5 39290 162600) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ3 (by norm_num)
  -- band_4: λ = 0.48165301, s = 0.008208725
  have hlog4 : (0.48165301 : ℝ) ≤ Real.log ((39290 : ℝ) * 4.120e-5) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ4 : (((4.120e-5 : ℝ) - 1.002e-5) * (1/4.120e-5 - 9609) + 0.48165301 - 1.002e-5 * (39290 - 1/4.120e-5) : ℝ) ≤ bandJmid 1.002e-5 4.120e-5 9609 39290 := bandJmid_lower hlog4
  have hG4 : (0.008208725 : ℝ) * (((4.120e-5 : ℝ) - 1.002e-5) ^ 2 + 2 * (((4.120e-5 : ℝ) - 1.002e-5) * (1/4.120e-5 - 9609) + 0.48165301 - 1.002e-5 * (39290 - 1/4.120e-5))) ≤
      bandG 1.002e-5 4.120e-5 9609 39290 (bandJmid 1.002e-5 4.120e-5 9609 39290) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ4 (by norm_num)
  -- band_5: λ = 0.478313444, s = 0.016615972
  have hlog5 : (0.478313444 : ℝ) ≤ Real.log ((9609 : ℝ) * 1.679e-4) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ5 : (((1.679e-4 : ℝ) - 4.120e-5) * (1/1.679e-4 - 2365) + 0.478313444 - 4.120e-5 * (9609 - 1/1.679e-4) : ℝ) ≤ bandJmid 4.120e-5 1.679e-4 2365 9609 := bandJmid_lower hlog5
  have hG5 : (0.016615972 : ℝ) * (((1.679e-4 : ℝ) - 4.120e-5) ^ 2 + 2 * (((1.679e-4 : ℝ) - 4.120e-5) * (1/1.679e-4 - 2365) + 0.478313444 - 4.120e-5 * (9609 - 1/1.679e-4))) ≤
      bandG 4.120e-5 1.679e-4 2365 9609 (bandJmid 4.120e-5 1.679e-4 2365 9609) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ5 (by norm_num)
  -- band_6: λ = 0.476731881, s = 0.033506897
  have hlog6 : (0.476731881 : ℝ) ≤ Real.log ((2365 : ℝ) * 6.811e-4) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ6 : (((6.811e-4 : ℝ) - 1.679e-4) * (1/6.811e-4 - 583.6) + 0.476731881 - 1.679e-4 * (2365 - 1/6.811e-4) : ℝ) ≤ bandJmid 1.679e-4 6.811e-4 583.6 2365 := bandJmid_lower hlog6
  have hG6 : (0.033506897 : ℝ) * (((6.811e-4 : ℝ) - 1.679e-4) ^ 2 + 2 * (((6.811e-4 : ℝ) - 1.679e-4) * (1/6.811e-4 - 583.6) + 0.476731881 - 1.679e-4 * (2365 - 1/6.811e-4))) ≤
      bandG 1.679e-4 6.811e-4 583.6 2365 (bandJmid 1.679e-4 6.811e-4 583.6 2365) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ6 (by norm_num)
  -- band_7: λ = 0.475603669, s = 0.06747352
  have hlog7 : (0.475603669 : ℝ) ≤ Real.log ((583.6 : ℝ) * 2.757e-3) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ7 : (((2.757e-3 : ℝ) - 6.811e-4) * (1/2.757e-3 - 144.3) + 0.475603669 - 6.811e-4 * (583.6 - 1/2.757e-3) : ℝ) ≤ bandJmid 6.811e-4 2.757e-3 144.3 583.6 := bandJmid_lower hlog7
  have hG7 : (0.06747352 : ℝ) * (((2.757e-3 : ℝ) - 6.811e-4) ^ 2 + 2 * (((2.757e-3 : ℝ) - 6.811e-4) * (1/2.757e-3 - 144.3) + 0.475603669 - 6.811e-4 * (583.6 - 1/2.757e-3))) ≤
      bandG 6.811e-4 2.757e-3 144.3 583.6 (bandJmid 6.811e-4 2.757e-3 144.3 583.6) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ7 (by norm_num)
  -- band_8: λ = 0.475578684, s = 0.135694833
  have hlog8 : (0.475578684 : ℝ) ≤ Real.log ((144.3 : ℝ) * 1.115e-2) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ8 : (((1.115e-2 : ℝ) - 2.757e-3) * (1/1.115e-2 - 35.69) + 0.475578684 - 2.757e-3 * (144.3 - 1/1.115e-2) : ℝ) ≤ bandJmid 2.757e-3 1.115e-2 35.69 144.3 := bandJmid_lower hlog8
  have hG8 : (0.135694833 : ℝ) * (((1.115e-2 : ℝ) - 2.757e-3) ^ 2 + 2 * (((1.115e-2 : ℝ) - 2.757e-3) * (1/1.115e-2 - 35.69) + 0.475578684 - 2.757e-3 * (144.3 - 1/1.115e-2))) ≤
      bandG 2.757e-3 1.115e-2 35.69 144.3 (bandJmid 2.757e-3 1.115e-2 35.69 144.3) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ8 (by norm_num)
  -- band_9: λ = 0.47577575, s = 0.272742228
  have hlog9 : (0.47577575 : ℝ) ≤ Real.log ((35.69 : ℝ) * 4.509e-2) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ9 : (((4.509e-2 : ℝ) - 1.115e-2) * (1/4.509e-2 - 8.838) + 0.47577575 - 1.115e-2 * (35.69 - 1/4.509e-2) : ℝ) ≤ bandJmid 1.115e-2 4.509e-2 8.838 35.69 := bandJmid_lower hlog9
  have hG9 : (0.272742228 : ℝ) * (((4.509e-2 : ℝ) - 1.115e-2) ^ 2 + 2 * (((4.509e-2 : ℝ) - 1.115e-2) * (1/4.509e-2 - 8.838) + 0.47577575 - 1.115e-2 * (35.69 - 1/4.509e-2))) ≤
      bandG 1.115e-2 4.509e-2 8.838 35.69 (bandJmid 1.115e-2 4.509e-2 8.838 35.69) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ9 (by norm_num)
  -- band_10: λ = 0.484609319, s = 0.544104995
  have hlog10 : (0.484609319 : ℝ) ≤ Real.log ((8.838 : ℝ) * 1.837e-1) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ10 : (((1.837e-1 : ℝ) - 4.509e-2) * (1/1.837e-1 - 2.221) + 0.484609319 - 4.509e-2 * (8.838 - 1/1.837e-1) : ℝ) ≤ bandJmid 4.509e-2 1.837e-1 2.221 8.838 := bandJmid_lower hlog10
  have hG10 : (0.544104995 : ℝ) * (((1.837e-1 : ℝ) - 4.509e-2) ^ 2 + 2 * (((1.837e-1 : ℝ) - 4.509e-2) * (1/1.837e-1 - 2.221) + 0.484609319 - 4.509e-2 * (8.838 - 1/1.837e-1))) ≤
      bandG 4.509e-2 1.837e-1 2.221 8.838 (bandJmid 4.509e-2 1.837e-1 2.221 8.838) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ10 (by norm_num)
  -- band_11: λ = 0.797957544, s = 0.990803438
  have hlog11 : (0.797957544 : ℝ) ≤ Real.log ((2.221 : ℝ) / 1) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ11 : ((0.797957544 : ℝ) - 1.837e-1 * (2.221 - 1) : ℝ) ≤ bandJtop 1.837e-1 1 1 2.221 := bandJtop_lower hlog11
  have hG11 : (0.990803438 : ℝ) * (((1 : ℝ) - 1.837e-1) ^ 2 + 2 * ((0.797957544 : ℝ) - 1.837e-1 * (2.221 - 1))) ≤
      bandG 1.837e-1 1 1 2.221 (bandJtop 1.837e-1 1 1 2.221) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ11 (by norm_num)
  -- exact rational total: 3.499017773994193 > 3.499
  have hnum : (3.499 : ℝ) <
      (0.000541268 : ℝ)
      + (0.000406322 : ℝ) * (((1.183e-7 : ℝ) - 2.198e-8) ^ 2 + 2 * (((1.183e-7 : ℝ) - 2.198e-8) * (1/1.183e-7 - 3076000) + 0.586105808 - 2.198e-8 * (15190000 - 1/1.183e-7)))
      + (0.000915506 : ℝ) * (((5.521e-7 : ℝ) - 1.183e-7) ^ 2 + 2 * (((5.521e-7 : ℝ) - 1.183e-7) * (1/5.521e-7 - 689800) + 0.529603961 - 1.183e-7 * (3076000 - 1/5.521e-7)))
      + (0.001947723 : ℝ) * (((2.395e-6 : ℝ) - 5.521e-7) ^ 2 + 2 * (((2.395e-6 : ℝ) - 5.521e-7) * (1/2.395e-6 - 162600) + 0.502029652 - 5.521e-7 * (689800 - 1/2.395e-6)))
      + (0.004027317 : ℝ) * (((1.002e-5 : ℝ) - 2.395e-6) ^ 2 + 2 * (((1.002e-5 : ℝ) - 2.395e-6) * (1/1.002e-5 - 39290) + 0.488121013 - 2.395e-6 * (162600 - 1/1.002e-5)))
      + (0.008208725 : ℝ) * (((4.120e-5 : ℝ) - 1.002e-5) ^ 2 + 2 * (((4.120e-5 : ℝ) - 1.002e-5) * (1/4.120e-5 - 9609) + 0.48165301 - 1.002e-5 * (39290 - 1/4.120e-5)))
      + (0.016615972 : ℝ) * (((1.679e-4 : ℝ) - 4.120e-5) ^ 2 + 2 * (((1.679e-4 : ℝ) - 4.120e-5) * (1/1.679e-4 - 2365) + 0.478313444 - 4.120e-5 * (9609 - 1/1.679e-4)))
      + (0.033506897 : ℝ) * (((6.811e-4 : ℝ) - 1.679e-4) ^ 2 + 2 * (((6.811e-4 : ℝ) - 1.679e-4) * (1/6.811e-4 - 583.6) + 0.476731881 - 1.679e-4 * (2365 - 1/6.811e-4)))
      + (0.06747352 : ℝ) * (((2.757e-3 : ℝ) - 6.811e-4) ^ 2 + 2 * (((2.757e-3 : ℝ) - 6.811e-4) * (1/2.757e-3 - 144.3) + 0.475603669 - 6.811e-4 * (583.6 - 1/2.757e-3)))
      + (0.135694833 : ℝ) * (((1.115e-2 : ℝ) - 2.757e-3) ^ 2 + 2 * (((1.115e-2 : ℝ) - 2.757e-3) * (1/1.115e-2 - 35.69) + 0.475578684 - 2.757e-3 * (144.3 - 1/1.115e-2)))
      + (0.272742228 : ℝ) * (((4.509e-2 : ℝ) - 1.115e-2) ^ 2 + 2 * (((4.509e-2 : ℝ) - 1.115e-2) * (1/4.509e-2 - 8.838) + 0.47577575 - 1.115e-2 * (35.69 - 1/4.509e-2)))
      + (0.544104995 : ℝ) * (((1.837e-1 : ℝ) - 4.509e-2) ^ 2 + 2 * (((1.837e-1 : ℝ) - 4.509e-2) * (1/1.837e-1 - 2.221) + 0.484609319 - 4.509e-2 * (8.838 - 1/1.837e-1)))
      + (0.990803438 : ℝ) * (((1 : ℝ) - 1.837e-1) ^ 2 + 2 * ((0.797957544 : ℝ) - 1.837e-1 * (2.221 - 1)))
      := by norm_num
  unfold C12
  linarith [htail, hG0, hG1, hG2, hG3, hG4, hG5, hG6, hG7, hG8, hG9, hG10, hG11, hnum]

end Erdos425

/-! ### From `Erdos425/CoefficientExt.lean` -/

/-
# The tail-free 20-band coefficient:  C20 > 3.499

The closed-form layered tail of `C12` is replaced here by **8 explicit
cascade bands** (windows `(tₗ, tₗ₋₁] × (1/tₗ₋₂, 1/tₗ₋₁]` with `tₗ = 1/Nₗ`
for integers `Nₗ`, so that `d·b = 1` exactly and the log term vanishes).
The resulting construction uses only the uniform band type — **no separate
tail object remains** — and still clears the target:

  C20 = 3.499012635397… > 3.499 .

Truncation deficit vs. the closed form: ≈ 4.7·10⁻⁶, well inside the margin
(found by exp/05_tail_bands.py; this file is generated and pre-verified in
exact rational arithmetic by exp/06_extended_certificate.py).

No axioms beyond mathlib's standard three; no `sorry`.
-/

namespace Erdos425

/-- The fully explicit 20-band coefficient (12 main + 8 tail-cascade bands,
no closed-form tail). -/
noncomputable def C20 : ℝ :=
  bandG 0.00000002198 0.0000001183 3076000 15190000 (bandJmid 0.00000002198 0.0000001183 3076000 15190000)
  + bandG 0.0000001183 0.0000005521 689800 3076000 (bandJmid 0.0000001183 0.0000005521 689800 3076000)
  + bandG 0.0000005521 0.000002395 162600 689800 (bandJmid 0.0000005521 0.000002395 162600 689800)
  + bandG 0.000002395 0.00001002 39290 162600 (bandJmid 0.000002395 0.00001002 39290 162600)
  + bandG 0.00001002 0.0000412 9609 39290 (bandJmid 0.00001002 0.0000412 9609 39290)
  + bandG 0.0000412 0.0001679 2365 9609 (bandJmid 0.0000412 0.0001679 2365 9609)
  + bandG 0.0001679 0.0006811 583.6 2365 (bandJmid 0.0001679 0.0006811 583.6 2365)
  + bandG 0.0006811 0.002757 144.3 583.6 (bandJmid 0.0006811 0.002757 144.3 583.6)
  + bandG 0.002757 0.01115 35.69 144.3 (bandJmid 0.002757 0.01115 35.69 144.3)
  + bandG 0.01115 0.04509 8.838 35.69 (bandJmid 0.01115 0.04509 8.838 35.69)
  + bandG 0.04509 0.1837 2.221 8.838 (bandJmid 0.04509 0.1837 2.221 8.838)
  + bandG 0.1837 1 1 2.221 (bandJtop 0.1837 1 1 2.221)
  + bandG (1/136108124) 0.00000002198 15190000 (50000000000/1099) (bandJmid (1/136108124) 0.00000002198 15190000 (50000000000/1099))
  + bandG (1/408113292) (1/136108124) (50000000000/1099) 136108124 (bandJmid (1/408113292) (1/136108124) (50000000000/1099) 136108124)
  + bandG (1/1229271411) (1/408113292) 136108124 408113292 (bandJmid (1/1229271411) (1/408113292) 136108124 408113292)
  + bandG (1/3933600818) (1/1229271411) 408113292 1229271411 (bandJmid (1/3933600818) (1/1229271411) 408113292 1229271411)
  + bandG (1/13653927552) (1/3933600818) 1229271411 3933600818 (bandJmid (1/13653927552) (1/3933600818) 1229271411 3933600818)
  + bandG (1/54614964500) (1/13653927552) 3933600818 13653927552 (bandJmid (1/54614964500) (1/13653927552) 3933600818 13653927552)
  + bandG (1/319928336053) (1/54614964500) 13653927552 54614964500 (bandJmid (1/319928336053) (1/54614964500) 13653927552 54614964500)
  + bandG (1/3333333333333) (1/319928336053) 54614964500 319928336053 (bandJmid (1/3333333333333) (1/319928336053) 54614964500 319928336053)

set_option maxHeartbeats 8000000 in
/-- **Certified tail-free coefficient bound**: twenty explicit bands of the
uniform type already exceed 3.499. -/
theorem C20_gt_3499 : (3.499 : ℝ) < C20 := by
  -- band_0: λ = 0.586105808, s = 0.000406322
  have hlog0 : (0.586105808 : ℝ) ≤ Real.log ((15190000 : ℝ) * 0.0000001183) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ0 : (((0.0000001183 : ℝ) - 0.00000002198) * (1/0.0000001183 - 3076000) + 0.586105808 - 0.00000002198 * (15190000 - 1/0.0000001183) : ℝ) ≤ bandJmid 0.00000002198 0.0000001183 3076000 15190000 := bandJmid_lower hlog0
  have hG0 : (0.000406322 : ℝ) * (((0.0000001183 : ℝ) - 0.00000002198) ^ 2 + 2 * (((0.0000001183 : ℝ) - 0.00000002198) * (1/0.0000001183 - 3076000) + 0.586105808 - 0.00000002198 * (15190000 - 1/0.0000001183))) ≤
      bandG 0.00000002198 0.0000001183 3076000 15190000 (bandJmid 0.00000002198 0.0000001183 3076000 15190000) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ0 (by norm_num)
  -- band_1: λ = 0.529603961, s = 0.000915506
  have hlog1 : (0.529603961 : ℝ) ≤ Real.log ((3076000 : ℝ) * 0.0000005521) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ1 : (((0.0000005521 : ℝ) - 0.0000001183) * (1/0.0000005521 - 689800) + 0.529603961 - 0.0000001183 * (3076000 - 1/0.0000005521) : ℝ) ≤ bandJmid 0.0000001183 0.0000005521 689800 3076000 := bandJmid_lower hlog1
  have hG1 : (0.000915506 : ℝ) * (((0.0000005521 : ℝ) - 0.0000001183) ^ 2 + 2 * (((0.0000005521 : ℝ) - 0.0000001183) * (1/0.0000005521 - 689800) + 0.529603961 - 0.0000001183 * (3076000 - 1/0.0000005521))) ≤
      bandG 0.0000001183 0.0000005521 689800 3076000 (bandJmid 0.0000001183 0.0000005521 689800 3076000) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ1 (by norm_num)
  -- band_2: λ = 0.502029652, s = 0.001947723
  have hlog2 : (0.502029652 : ℝ) ≤ Real.log ((689800 : ℝ) * 0.000002395) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ2 : (((0.000002395 : ℝ) - 0.0000005521) * (1/0.000002395 - 162600) + 0.502029652 - 0.0000005521 * (689800 - 1/0.000002395) : ℝ) ≤ bandJmid 0.0000005521 0.000002395 162600 689800 := bandJmid_lower hlog2
  have hG2 : (0.001947723 : ℝ) * (((0.000002395 : ℝ) - 0.0000005521) ^ 2 + 2 * (((0.000002395 : ℝ) - 0.0000005521) * (1/0.000002395 - 162600) + 0.502029652 - 0.0000005521 * (689800 - 1/0.000002395))) ≤
      bandG 0.0000005521 0.000002395 162600 689800 (bandJmid 0.0000005521 0.000002395 162600 689800) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ2 (by norm_num)
  -- band_3: λ = 0.488121013, s = 0.004027317
  have hlog3 : (0.488121013 : ℝ) ≤ Real.log ((162600 : ℝ) * 0.00001002) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ3 : (((0.00001002 : ℝ) - 0.000002395) * (1/0.00001002 - 39290) + 0.488121013 - 0.000002395 * (162600 - 1/0.00001002) : ℝ) ≤ bandJmid 0.000002395 0.00001002 39290 162600 := bandJmid_lower hlog3
  have hG3 : (0.004027317 : ℝ) * (((0.00001002 : ℝ) - 0.000002395) ^ 2 + 2 * (((0.00001002 : ℝ) - 0.000002395) * (1/0.00001002 - 39290) + 0.488121013 - 0.000002395 * (162600 - 1/0.00001002))) ≤
      bandG 0.000002395 0.00001002 39290 162600 (bandJmid 0.000002395 0.00001002 39290 162600) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ3 (by norm_num)
  -- band_4: λ = 0.48165301, s = 0.008208725
  have hlog4 : (0.48165301 : ℝ) ≤ Real.log ((39290 : ℝ) * 0.0000412) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ4 : (((0.0000412 : ℝ) - 0.00001002) * (1/0.0000412 - 9609) + 0.48165301 - 0.00001002 * (39290 - 1/0.0000412) : ℝ) ≤ bandJmid 0.00001002 0.0000412 9609 39290 := bandJmid_lower hlog4
  have hG4 : (0.008208725 : ℝ) * (((0.0000412 : ℝ) - 0.00001002) ^ 2 + 2 * (((0.0000412 : ℝ) - 0.00001002) * (1/0.0000412 - 9609) + 0.48165301 - 0.00001002 * (39290 - 1/0.0000412))) ≤
      bandG 0.00001002 0.0000412 9609 39290 (bandJmid 0.00001002 0.0000412 9609 39290) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ4 (by norm_num)
  -- band_5: λ = 0.478313444, s = 0.016615972
  have hlog5 : (0.478313444 : ℝ) ≤ Real.log ((9609 : ℝ) * 0.0001679) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ5 : (((0.0001679 : ℝ) - 0.0000412) * (1/0.0001679 - 2365) + 0.478313444 - 0.0000412 * (9609 - 1/0.0001679) : ℝ) ≤ bandJmid 0.0000412 0.0001679 2365 9609 := bandJmid_lower hlog5
  have hG5 : (0.016615972 : ℝ) * (((0.0001679 : ℝ) - 0.0000412) ^ 2 + 2 * (((0.0001679 : ℝ) - 0.0000412) * (1/0.0001679 - 2365) + 0.478313444 - 0.0000412 * (9609 - 1/0.0001679))) ≤
      bandG 0.0000412 0.0001679 2365 9609 (bandJmid 0.0000412 0.0001679 2365 9609) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ5 (by norm_num)
  -- band_6: λ = 0.476731881, s = 0.033506897
  have hlog6 : (0.476731881 : ℝ) ≤ Real.log ((2365 : ℝ) * 0.0006811) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ6 : (((0.0006811 : ℝ) - 0.0001679) * (1/0.0006811 - 583.6) + 0.476731881 - 0.0001679 * (2365 - 1/0.0006811) : ℝ) ≤ bandJmid 0.0001679 0.0006811 583.6 2365 := bandJmid_lower hlog6
  have hG6 : (0.033506897 : ℝ) * (((0.0006811 : ℝ) - 0.0001679) ^ 2 + 2 * (((0.0006811 : ℝ) - 0.0001679) * (1/0.0006811 - 583.6) + 0.476731881 - 0.0001679 * (2365 - 1/0.0006811))) ≤
      bandG 0.0001679 0.0006811 583.6 2365 (bandJmid 0.0001679 0.0006811 583.6 2365) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ6 (by norm_num)
  -- band_7: λ = 0.475603669, s = 0.06747352
  have hlog7 : (0.475603669 : ℝ) ≤ Real.log ((583.6 : ℝ) * 0.002757) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ7 : (((0.002757 : ℝ) - 0.0006811) * (1/0.002757 - 144.3) + 0.475603669 - 0.0006811 * (583.6 - 1/0.002757) : ℝ) ≤ bandJmid 0.0006811 0.002757 144.3 583.6 := bandJmid_lower hlog7
  have hG7 : (0.06747352 : ℝ) * (((0.002757 : ℝ) - 0.0006811) ^ 2 + 2 * (((0.002757 : ℝ) - 0.0006811) * (1/0.002757 - 144.3) + 0.475603669 - 0.0006811 * (583.6 - 1/0.002757))) ≤
      bandG 0.0006811 0.002757 144.3 583.6 (bandJmid 0.0006811 0.002757 144.3 583.6) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ7 (by norm_num)
  -- band_8: λ = 0.475578684, s = 0.135694833
  have hlog8 : (0.475578684 : ℝ) ≤ Real.log ((144.3 : ℝ) * 0.01115) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ8 : (((0.01115 : ℝ) - 0.002757) * (1/0.01115 - 35.69) + 0.475578684 - 0.002757 * (144.3 - 1/0.01115) : ℝ) ≤ bandJmid 0.002757 0.01115 35.69 144.3 := bandJmid_lower hlog8
  have hG8 : (0.135694833 : ℝ) * (((0.01115 : ℝ) - 0.002757) ^ 2 + 2 * (((0.01115 : ℝ) - 0.002757) * (1/0.01115 - 35.69) + 0.475578684 - 0.002757 * (144.3 - 1/0.01115))) ≤
      bandG 0.002757 0.01115 35.69 144.3 (bandJmid 0.002757 0.01115 35.69 144.3) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ8 (by norm_num)
  -- band_9: λ = 0.47577575, s = 0.272742228
  have hlog9 : (0.47577575 : ℝ) ≤ Real.log ((35.69 : ℝ) * 0.04509) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ9 : (((0.04509 : ℝ) - 0.01115) * (1/0.04509 - 8.838) + 0.47577575 - 0.01115 * (35.69 - 1/0.04509) : ℝ) ≤ bandJmid 0.01115 0.04509 8.838 35.69 := bandJmid_lower hlog9
  have hG9 : (0.272742228 : ℝ) * (((0.04509 : ℝ) - 0.01115) ^ 2 + 2 * (((0.04509 : ℝ) - 0.01115) * (1/0.04509 - 8.838) + 0.47577575 - 0.01115 * (35.69 - 1/0.04509))) ≤
      bandG 0.01115 0.04509 8.838 35.69 (bandJmid 0.01115 0.04509 8.838 35.69) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ9 (by norm_num)
  -- band_10: λ = 0.484609319, s = 0.544104995
  have hlog10 : (0.484609319 : ℝ) ≤ Real.log ((8.838 : ℝ) * 0.1837) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ10 : (((0.1837 : ℝ) - 0.04509) * (1/0.1837 - 2.221) + 0.484609319 - 0.04509 * (8.838 - 1/0.1837) : ℝ) ≤ bandJmid 0.04509 0.1837 2.221 8.838 := bandJmid_lower hlog10
  have hG10 : (0.544104995 : ℝ) * (((0.1837 : ℝ) - 0.04509) ^ 2 + 2 * (((0.1837 : ℝ) - 0.04509) * (1/0.1837 - 2.221) + 0.484609319 - 0.04509 * (8.838 - 1/0.1837))) ≤
      bandG 0.04509 0.1837 2.221 8.838 (bandJmid 0.04509 0.1837 2.221 8.838) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ10 (by norm_num)
  -- band_11: λ = 0.797957544, s = 0.990803438
  have hlog11 : (0.797957544 : ℝ) ≤ Real.log ((2.221 : ℝ) / 1) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ11 : ((0.797957544 : ℝ) - 0.1837 * (2.221 - 1) : ℝ) ≤ bandJtop 0.1837 1 1 2.221 := bandJtop_lower hlog11
  have hG11 : (0.990803438 : ℝ) * (((1 : ℝ) - 0.1837) ^ 2 + 2 * ((0.797957544 : ℝ) - 0.1837 * (2.221 - 1))) ≤
      bandG 0.1837 1 1 2.221 (bandJtop 0.1837 1 1 2.221) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ11 (by norm_num)
  -- tail_1: λ = 0, s = 0.000256892
  have hlog12 : (0 : ℝ) ≤ Real.log (((50000000000/1099) : ℝ) * 0.00000002198) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ12 : (((0.00000002198 : ℝ) - (1/136108124)) * (1/0.00000002198 - 15190000) + 0 - (1/136108124) * ((50000000000/1099) - 1/0.00000002198) : ℝ) ≤ bandJmid (1/136108124) 0.00000002198 15190000 (50000000000/1099) := bandJmid_lower hlog12
  have hG12 : (0.000256892 : ℝ) * (((0.00000002198 : ℝ) - (1/136108124)) ^ 2 + 2 * (((0.00000002198 : ℝ) - (1/136108124)) * (1/0.00000002198 - 15190000) + 0 - (1/136108124) * ((50000000000/1099) - 1/0.00000002198))) ≤
      bandG (1/136108124) 0.00000002198 15190000 (50000000000/1099) (bandJmid (1/136108124) 0.00000002198 15190000 (50000000000/1099)) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ12 (by norm_num)
  -- tail_2: λ = 0, s = 0.000148566
  have hlog13 : (0 : ℝ) ≤ Real.log ((136108124 : ℝ) * (1/136108124)) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ13 : ((((1/136108124) : ℝ) - (1/408113292)) * (1/(1/136108124) - (50000000000/1099)) + 0 - (1/408113292) * (136108124 - 1/(1/136108124)) : ℝ) ≤ bandJmid (1/408113292) (1/136108124) (50000000000/1099) 136108124 := bandJmid_lower hlog13
  have hG13 : (0.000148566 : ℝ) * ((((1/136108124) : ℝ) - (1/408113292)) ^ 2 + 2 * ((((1/136108124) : ℝ) - (1/408113292)) * (1/(1/136108124) - (50000000000/1099)) + 0 - (1/408113292) * (136108124 - 1/(1/136108124)))) ≤
      bandG (1/408113292) (1/136108124) (50000000000/1099) 136108124 (bandJmid (1/408113292) (1/136108124) (50000000000/1099) 136108124) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ13 (by norm_num)
  -- tail_3: λ = 0, s = 0.000085748
  have hlog14 : (0 : ℝ) ≤ Real.log ((408113292 : ℝ) * (1/408113292)) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ14 : ((((1/408113292) : ℝ) - (1/1229271411)) * (1/(1/408113292) - 136108124) + 0 - (1/1229271411) * (408113292 - 1/(1/408113292)) : ℝ) ≤ bandJmid (1/1229271411) (1/408113292) 136108124 408113292 := bandJmid_lower hlog14
  have hG14 : (0.000085748 : ℝ) * ((((1/408113292) : ℝ) - (1/1229271411)) ^ 2 + 2 * ((((1/408113292) : ℝ) - (1/1229271411)) * (1/(1/408113292) - 136108124) + 0 - (1/1229271411) * (408113292 - 1/(1/408113292)))) ≤
      bandG (1/1229271411) (1/408113292) 136108124 408113292 (bandJmid (1/1229271411) (1/408113292) 136108124 408113292) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ14 (by norm_num)
  -- tail_4: λ = 0, s = 0.000049351
  have hlog15 : (0 : ℝ) ≤ Real.log ((1229271411 : ℝ) * (1/1229271411)) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ15 : ((((1/1229271411) : ℝ) - (1/3933600818)) * (1/(1/1229271411) - 408113292) + 0 - (1/3933600818) * (1229271411 - 1/(1/1229271411)) : ℝ) ≤ bandJmid (1/3933600818) (1/1229271411) 408113292 1229271411 := bandJmid_lower hlog15
  have hG15 : (0.000049351 : ℝ) * ((((1/1229271411) : ℝ) - (1/3933600818)) ^ 2 + 2 * ((((1/1229271411) : ℝ) - (1/3933600818)) * (1/(1/1229271411) - 408113292) + 0 - (1/3933600818) * (1229271411 - 1/(1/1229271411)))) ≤
      bandG (1/3933600818) (1/1229271411) 408113292 1229271411 (bandJmid (1/3933600818) (1/1229271411) 408113292 1229271411) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ15 (by norm_num)
  -- tail_5: λ = 0, s = 0.000027194
  have hlog16 : (0 : ℝ) ≤ Real.log ((3933600818 : ℝ) * (1/3933600818)) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ16 : ((((1/3933600818) : ℝ) - (1/13653927552)) * (1/(1/3933600818) - 1229271411) + 0 - (1/13653927552) * (3933600818 - 1/(1/3933600818)) : ℝ) ≤ bandJmid (1/13653927552) (1/3933600818) 1229271411 3933600818 := bandJmid_lower hlog16
  have hG16 : (0.000027194 : ℝ) * ((((1/3933600818) : ℝ) - (1/13653927552)) ^ 2 + 2 * ((((1/3933600818) : ℝ) - (1/13653927552)) * (1/(1/3933600818) - 1229271411) + 0 - (1/13653927552) * (3933600818 - 1/(1/3933600818)))) ≤
      bandG (1/13653927552) (1/3933600818) 1229271411 3933600818 (bandJmid (1/13653927552) (1/3933600818) 1229271411 3933600818) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ16 (by norm_num)
  -- tail_6: λ = 0, s = 0.000014344
  have hlog17 : (0 : ℝ) ≤ Real.log ((13653927552 : ℝ) * (1/13653927552)) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ17 : ((((1/13653927552) : ℝ) - (1/54614964500)) * (1/(1/13653927552) - 3933600818) + 0 - (1/54614964500) * (13653927552 - 1/(1/13653927552)) : ℝ) ≤ bandJmid (1/54614964500) (1/13653927552) 3933600818 13653927552 := bandJmid_lower hlog17
  have hG17 : (0.000014344 : ℝ) * ((((1/13653927552) : ℝ) - (1/54614964500)) ^ 2 + 2 * ((((1/13653927552) : ℝ) - (1/54614964500)) * (1/(1/13653927552) - 3933600818) + 0 - (1/54614964500) * (13653927552 - 1/(1/13653927552)))) ≤
      bandG (1/54614964500) (1/13653927552) 3933600818 13653927552 (bandJmid (1/54614964500) (1/13653927552) 3933600818 13653927552) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ17 (by norm_num)
  -- tail_7: λ = 0, s = 0.000006987
  have hlog18 : (0 : ℝ) ≤ Real.log ((54614964500 : ℝ) * (1/54614964500)) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ18 : ((((1/54614964500) : ℝ) - (1/319928336053)) * (1/(1/54614964500) - 13653927552) + 0 - (1/319928336053) * (54614964500 - 1/(1/54614964500)) : ℝ) ≤ bandJmid (1/319928336053) (1/54614964500) 13653927552 54614964500 := bandJmid_lower hlog18
  have hG18 : (0.000006987 : ℝ) * ((((1/54614964500) : ℝ) - (1/319928336053)) ^ 2 + 2 * ((((1/54614964500) : ℝ) - (1/319928336053)) * (1/(1/54614964500) - 13653927552) + 0 - (1/319928336053) * (54614964500 - 1/(1/54614964500)))) ≤
      bandG (1/319928336053) (1/54614964500) 13653927552 54614964500 (bandJmid (1/319928336053) (1/54614964500) 13653927552 54614964500) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ18 (by norm_num)
  -- tail_8: λ = 0, s = 0.000002745
  have hlog19 : (0 : ℝ) ≤ Real.log ((319928336053 : ℝ) * (1/319928336053)) := by
    apply le_log_of_taylor (by norm_num) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hJ19 : ((((1/319928336053) : ℝ) - (1/3333333333333)) * (1/(1/319928336053) - 54614964500) + 0 - (1/3333333333333) * (319928336053 - 1/(1/319928336053)) : ℝ) ≤ bandJmid (1/3333333333333) (1/319928336053) 54614964500 319928336053 := bandJmid_lower hlog19
  have hG19 : (0.000002745 : ℝ) * ((((1/319928336053) : ℝ) - (1/3333333333333)) ^ 2 + 2 * ((((1/319928336053) : ℝ) - (1/3333333333333)) * (1/(1/319928336053) - 54614964500) + 0 - (1/3333333333333) * (319928336053 - 1/(1/319928336053)))) ≤
      bandG (1/3333333333333) (1/319928336053) 54614964500 319928336053 (bandJmid (1/3333333333333) (1/319928336053) 54614964500 319928336053) :=
    bandG_lower (by norm_num) (by norm_num) (by norm_num) hJ19 (by norm_num)
  -- exact rational total: 3.499012616862 > 3.499
  have hnum : (3.499 : ℝ) <
      (0.000406322 : ℝ) * (((0.0000001183 : ℝ) - 0.00000002198) ^ 2 + 2 * (((0.0000001183 : ℝ) - 0.00000002198) * (1/0.0000001183 - 3076000) + 0.586105808 - 0.00000002198 * (15190000 - 1/0.0000001183)))
      + (0.000915506 : ℝ) * (((0.0000005521 : ℝ) - 0.0000001183) ^ 2 + 2 * (((0.0000005521 : ℝ) - 0.0000001183) * (1/0.0000005521 - 689800) + 0.529603961 - 0.0000001183 * (3076000 - 1/0.0000005521)))
      + (0.001947723 : ℝ) * (((0.000002395 : ℝ) - 0.0000005521) ^ 2 + 2 * (((0.000002395 : ℝ) - 0.0000005521) * (1/0.000002395 - 162600) + 0.502029652 - 0.0000005521 * (689800 - 1/0.000002395)))
      + (0.004027317 : ℝ) * (((0.00001002 : ℝ) - 0.000002395) ^ 2 + 2 * (((0.00001002 : ℝ) - 0.000002395) * (1/0.00001002 - 39290) + 0.488121013 - 0.000002395 * (162600 - 1/0.00001002)))
      + (0.008208725 : ℝ) * (((0.0000412 : ℝ) - 0.00001002) ^ 2 + 2 * (((0.0000412 : ℝ) - 0.00001002) * (1/0.0000412 - 9609) + 0.48165301 - 0.00001002 * (39290 - 1/0.0000412)))
      + (0.016615972 : ℝ) * (((0.0001679 : ℝ) - 0.0000412) ^ 2 + 2 * (((0.0001679 : ℝ) - 0.0000412) * (1/0.0001679 - 2365) + 0.478313444 - 0.0000412 * (9609 - 1/0.0001679)))
      + (0.033506897 : ℝ) * (((0.0006811 : ℝ) - 0.0001679) ^ 2 + 2 * (((0.0006811 : ℝ) - 0.0001679) * (1/0.0006811 - 583.6) + 0.476731881 - 0.0001679 * (2365 - 1/0.0006811)))
      + (0.06747352 : ℝ) * (((0.002757 : ℝ) - 0.0006811) ^ 2 + 2 * (((0.002757 : ℝ) - 0.0006811) * (1/0.002757 - 144.3) + 0.475603669 - 0.0006811 * (583.6 - 1/0.002757)))
      + (0.135694833 : ℝ) * (((0.01115 : ℝ) - 0.002757) ^ 2 + 2 * (((0.01115 : ℝ) - 0.002757) * (1/0.01115 - 35.69) + 0.475578684 - 0.002757 * (144.3 - 1/0.01115)))
      + (0.272742228 : ℝ) * (((0.04509 : ℝ) - 0.01115) ^ 2 + 2 * (((0.04509 : ℝ) - 0.01115) * (1/0.04509 - 8.838) + 0.47577575 - 0.01115 * (35.69 - 1/0.04509)))
      + (0.544104995 : ℝ) * (((0.1837 : ℝ) - 0.04509) ^ 2 + 2 * (((0.1837 : ℝ) - 0.04509) * (1/0.1837 - 2.221) + 0.484609319 - 0.04509 * (8.838 - 1/0.1837)))
      + (0.990803438 : ℝ) * (((1 : ℝ) - 0.1837) ^ 2 + 2 * ((0.797957544 : ℝ) - 0.1837 * (2.221 - 1)))
      + (0.000256892 : ℝ) * (((0.00000002198 : ℝ) - (1/136108124)) ^ 2 + 2 * (((0.00000002198 : ℝ) - (1/136108124)) * (1/0.00000002198 - 15190000) + 0 - (1/136108124) * ((50000000000/1099) - 1/0.00000002198)))
      + (0.000148566 : ℝ) * ((((1/136108124) : ℝ) - (1/408113292)) ^ 2 + 2 * ((((1/136108124) : ℝ) - (1/408113292)) * (1/(1/136108124) - (50000000000/1099)) + 0 - (1/408113292) * (136108124 - 1/(1/136108124))))
      + (0.000085748 : ℝ) * ((((1/408113292) : ℝ) - (1/1229271411)) ^ 2 + 2 * ((((1/408113292) : ℝ) - (1/1229271411)) * (1/(1/408113292) - 136108124) + 0 - (1/1229271411) * (408113292 - 1/(1/408113292))))
      + (0.000049351 : ℝ) * ((((1/1229271411) : ℝ) - (1/3933600818)) ^ 2 + 2 * ((((1/1229271411) : ℝ) - (1/3933600818)) * (1/(1/1229271411) - 408113292) + 0 - (1/3933600818) * (1229271411 - 1/(1/1229271411))))
      + (0.000027194 : ℝ) * ((((1/3933600818) : ℝ) - (1/13653927552)) ^ 2 + 2 * ((((1/3933600818) : ℝ) - (1/13653927552)) * (1/(1/3933600818) - 1229271411) + 0 - (1/13653927552) * (3933600818 - 1/(1/3933600818))))
      + (0.000014344 : ℝ) * ((((1/13653927552) : ℝ) - (1/54614964500)) ^ 2 + 2 * ((((1/13653927552) : ℝ) - (1/54614964500)) * (1/(1/13653927552) - 3933600818) + 0 - (1/54614964500) * (13653927552 - 1/(1/13653927552))))
      + (0.000006987 : ℝ) * ((((1/54614964500) : ℝ) - (1/319928336053)) ^ 2 + 2 * ((((1/54614964500) : ℝ) - (1/319928336053)) * (1/(1/54614964500) - 13653927552) + 0 - (1/319928336053) * (54614964500 - 1/(1/54614964500))))
      + (0.000002745 : ℝ) * ((((1/319928336053) : ℝ) - (1/3333333333333)) ^ 2 + 2 * ((((1/319928336053) : ℝ) - (1/3333333333333)) * (1/(1/319928336053) - 54614964500) + 0 - (1/3333333333333) * (319928336053 - 1/(1/319928336053))))
      := by norm_num
  unfold C20
  linarith [hG0, hG1, hG2, hG3, hG4, hG5, hG6, hG7, hG8, hG9, hG10, hG11, hG12, hG13, hG14, hG15, hG16, hG17, hG18, hG19, hnum]

end Erdos425

/-! ### From `Erdos425/Asymptotic.lean` -/

/-
# The final asymptotic statement of Erdős #425, in Lean

This file formalizes the target inequality

  F(n) ≥ π(n) + (3.499 − o(1)) · n^{3/4} (log n)^{−3/2}

in its standard quantifier form: *for every c < 3.499, for all sufficiently
large n,*  `π(n) + c·n^{3/4}/(log n)^{3/2} ≤ F(n)`.

## What is proven here

* `erdosF` — the extremal function F of #425 (maximum size of a subset of
  {1,…,n} whose pair products a·b, a<b, are all distinct), defined directly.
* `erdosF_ge_primeCounting` — the **unconditional** baseline `F(n) ≥ π(n)`
  (the primes alone work), obtained from the structural theorem with an
  empty band family.
* `ConstructionWitness.card_le_erdosF` — any band-family construction with
  separated supports and a safe prime baseline contributes its full size to
  `F(n)`.  This packages the *combinatorial* half of the argument, fully
  proven (`productSidon_carrier`).
* `BandAssembly` / `assembleWitness` — the **baseline accounting is proven,
  not assumed**: given any band family whose supports are enclosed in a
  finite set `S`, taking `B := {primes ≤ n} \ S` is automatically a safe
  baseline with `|B| ≥ π(n) − |S|`.
* `erdosF_lower_of_bridge`, `erdosF_lower_3499` — the final statement,
  conditional on one explicitly named analytic hypothesis (below).

## What is assumed (the analytic bridge)

`AnalyticBridge` states: for every ε > 0 and all large n there is a band
assembly (separated C₄-free graphs on primes, supports enclosed in `S`) with

  |S| ≤ ε·X_n   and   |E| ≥ (C12 − ε)·X_n,   X_n := n^{3/4}/(log n)^{3/2}.

On paper this is exactly: the prime number theorem in the band windows +
the Kővári–Sós–Turán-density C₄-free graphs on the hyperbola-restricted
candidate pairs (polarity graphs of PG(2,q) + an averaging embedding) +
the layered tail.  In later files this hypothesis is *discharged* down to
the prime number theorem alone: `Gluing`/`Pieces` reduce it to three
counting statements, and `PNT`/`PNTPairs` derive those from
`PrimeNumberTheorem` (see `erdosF_lower_3499_PNT`).  No `axiom` is
declared anywhere: every conditional theorem takes its hypothesis as an
ordinary argument, so the conditionality is visible in every statement.
-/

namespace Erdos425

open Filter

/-! ## The extremal function of #425 -/

/-- The defining property of #425: all pair products `a·b` with `a < b`
are distinct. -/
def PairProductsDistinct (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a < b → c < d → a * b = c * d → a = c ∧ b = d

/-- `erdosF n` = the maximum size of a subset of `{1,…,n}` with distinct
pair products. -/
noncomputable def erdosF (n : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ PairProductsDistinct A ∧ k = A.card}

/-- Any valid witness bounds `erdosF` from below. -/
lemma erdosF_ge {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    (hP : PairProductsDistinct A) : A.card ≤ erdosF n := by
  apply le_csSup
  · refine ⟨n, fun k hk => ?_⟩
    obtain ⟨A', hA', -, rfl⟩ := hk
    calc A'.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hA'
      _ = n := by simp
  · exact ⟨A, hA, hP, rfl⟩

/-! ## Generic counting facts -/

/-- A semiprime is not prime. -/
lemma semiprime_not_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ (p * q).Prime := by
  intro h
  rcases (Nat.prime_mul_iff.1 h) with ⟨-, hq1⟩ | ⟨-, hp1⟩
  · exact hq.one_lt.ne' hq1
  · exact hp.one_lt.ne' hp1

/-- The primes in `{1,…,n}` number exactly `π(n)`. -/
lemma card_primes_Icc (n : ℕ) :
    ((Finset.Icc 1 n).filter Nat.Prime).card = Nat.primeCounting n := by
  have hset : (Finset.Icc 1 n).filter Nat.Prime
      = (Finset.range (n + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨-, h2⟩, hp⟩; exact ⟨h2, hp⟩
    · rintro ⟨h2, hp⟩; exact ⟨⟨hp.pos, h2⟩, hp⟩
  rw [hset, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-! ## From a construction to a lower bound for `erdosF` -/

/-- A full construction witness at level `n`: a band family with separated
supports, a safe prime baseline `B`, and a finite set `E` of edge products,
all inside `{1,…,n}`. -/
structure ConstructionWitness (n : ℕ) where
  /-- the band family (C₄-free, loopless, prime endpoints — all packaged
  in `BandFamily`) -/
  family : BandFamily ℕ
  /-- baseline primes -/
  B : Finset ℕ
  /-- semiprimes contributed by the bands -/
  E : Finset ℕ
  hBprime : ∀ p ∈ B, Nat.Prime p
  hsep : family.Separated
  hsafe : family.SafeBaseline ↑B
  hE : ∀ m ∈ E, m ∈ family.edgeProducts
  hBn : ∀ p ∈ B, p ∈ Finset.Icc 1 n
  hEn : ∀ m ∈ E, m ∈ Finset.Icc 1 n

namespace ConstructionWitness

variable {n : ℕ} (W : ConstructionWitness n)

lemma mem_carrier {x : ℕ} (hx : x ∈ W.B ∪ W.E) :
    x ∈ W.family.carrier ↑W.B := by
  rcases Finset.mem_union.1 hx with h | h
  · exact Set.mem_union_left _ (Finset.mem_coe.2 h)
  · exact Set.mem_union_right _ (W.hE x h)

/-- The witness set has distinct pair products (via the structural
theorem `productSidon_carrier`). -/
lemma pairProductsDistinct : PairProductsDistinct (W.B ∪ W.E) := by
  intro a ha b hb c hc d hd hab hcd heq
  exact W.family.strict_pairs_distinct (fun p hp => W.hBprime p hp) W.hsep W.hsafe
    (W.mem_carrier ha) (W.mem_carrier hb) (W.mem_carrier hc) (W.mem_carrier hd)
    hab hcd heq

/-- Baseline and edge products never coincide (primes vs. semiprimes). -/
lemma disjoint_B_E : Disjoint W.B W.E := by
  rw [Finset.disjoint_left]
  intro m hmB hmE
  obtain ⟨i, p, q, hadj, rfl⟩ := W.hE m hmE
  exact semiprime_not_prime (W.family.prime_of_adj i p q hadj)
    (BandFamily.prime_right hadj) (W.hBprime _ hmB)

/-- The construction contributes its full size to `erdosF`. -/
lemma card_le_erdosF : W.B.card + W.E.card ≤ erdosF n := by
  have hsub : W.B ∪ W.E ⊆ Finset.Icc 1 n :=
    Finset.union_subset (fun p hp => W.hBn p hp) (fun m hm => W.hEn m hm)
  have hcard : (W.B ∪ W.E).card = W.B.card + W.E.card :=
    Finset.card_union_of_disjoint W.disjoint_B_E
  calc W.B.card + W.E.card = (W.B ∪ W.E).card := hcard.symm
    _ ≤ erdosF n := erdosF_ge hsub W.pairProductsDistinct

end ConstructionWitness

/-! ## Unconditional baseline: `F(n) ≥ π(n)` -/

/-- The empty band family (no edges in any band). -/
def emptyFamily : BandFamily ℕ where
  Adj _ _ _ := False
  symm _ _ _ h := h
  loopless _ _ h := h
  prime_of_adj _ _ _ h := h.elim
  c4free _ _ _ _ _ _ _ _ _ _ _ h _ _ _ := h

/-- The primes alone witness `F(n) ≥ π(n)` — an unconditional sanity
theorem exercising the whole pipeline. -/
theorem erdosF_ge_primeCounting (n : ℕ) : Nat.primeCounting n ≤ erdosF n := by
  classical
  let W : ConstructionWitness n :=
    { family := emptyFamily
      B := (Finset.Icc 1 n).filter Nat.Prime
      E := ∅
      hBprime := fun p hp => (Finset.mem_filter.1 hp).2
      hsep := fun i j p hi _ => by obtain ⟨q, h⟩ := hi; exact h.elim
      hsafe := fun i p _ hsup => by obtain ⟨q, h⟩ := hsup; exact h
      hE := fun m hm => absurd hm (Finset.notMem_empty m)
      hBn := fun p hp => (Finset.mem_filter.1 hp).1
      hEn := fun m hm => absurd hm (Finset.notMem_empty m) }
  have := W.card_le_erdosF
  simpa [W, card_primes_Icc n] using this

/-! ## Baseline accounting (proven, not assumed) -/

/-- A band assembly: a band family with separated supports, support
enclosure `S`, and edge products `E` inside `{1,…,n}`.  The baseline is
*not* part of the data — it is constructed below. -/
structure BandAssembly (n : ℕ) where
  family : BandFamily ℕ
  hsep : family.Separated
  /-- support enclosure: every vertex of every band lies in `S` -/
  S : Finset ℕ
  hS : ∀ p i, family.InSupport i p → p ∈ S
  E : Finset ℕ
  hE : ∀ m ∈ E, m ∈ family.edgeProducts
  hEn : ∀ m ∈ E, m ∈ Finset.Icc 1 n

/-- Build a full witness from an assembly by taking
`B := {primes ≤ n} \ S`: safety is automatic. -/
def BandAssembly.toWitness {n : ℕ} (A : BandAssembly n) : ConstructionWitness n where
  family := A.family
  B := ((Finset.Icc 1 n).filter Nat.Prime) \ A.S
  E := A.E
  hBprime := fun p hp =>
    (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).2
  hsep := A.hsep
  hsafe := by
    intro i p hp hsup
    exact (Finset.mem_sdiff.1 (Finset.mem_coe.1 hp)).2 (A.hS p i hsup)
  hE := A.hE
  hBn := fun p hp => (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).1
  hEn := A.hEn

/-- **Baseline accounting**: removing the support enclosure costs at most
`|S|` primes. -/
lemma BandAssembly.primeCounting_le_card_B {n : ℕ} (A : BandAssembly n) :
    Nat.primeCounting n ≤ A.toWitness.B.card + A.S.card := by
  have h := Finset.card_le_card_sdiff_add_card
    (s := (Finset.Icc 1 n).filter Nat.Prime) (t := A.S)
  rw [card_primes_Icc n] at h
  exact h

/-! ## The analytic bridge and the final statements -/

/-- The normalizing scale `X_n = n^{3/4} / (log n)^{3/2}`. -/
noncomputable def scale (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2)

lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hn)

lemma scale_nonneg (n : ℕ) : 0 ≤ scale n := by
  unfold scale
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (Real.rpow_nonneg (log_nat_nonneg n) _)

/-- **The analytic bridge at level `C`** (the precisely delimited remaining
gap): for every ε > 0 and all large `n` there is a band assembly whose
support enclosure is `ε`-small and whose edge count realizes the
coefficient `C` up to `ε`.  On paper: PNT in the band windows +
KST-density C₄-free graphs on the hyperbola-restricted candidate pairs. -/
def AnalyticBridgeAt (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ A : BandAssembly n,
      (A.S.card : ℝ) ≤ ε * scale n ∧
      (C - ε) * scale n ≤ (A.E.card : ℝ)

/-- The bridge at the 12-band-plus-tail coefficient `C12`. -/
def AnalyticBridge : Prop := AnalyticBridgeAt C12

/-- Conditional lower bound at every level `c < C`. -/
theorem erdosF_lower_of_bridge {C : ℝ} (H : AnalyticBridgeAt C) {c : ℝ}
    (hc : c < C) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) + c * scale n ≤ (erdosF n : ℝ) := by
  set ε := (C - c) / 2 with hε
  have hεpos : 0 < ε := by simp only [hε]; linarith
  filter_upwards [H ε hεpos] with n hn
  obtain ⟨A, hS, hE⟩ := hn
  set W := A.toWitness
  have hπ : (Nat.primeCounting n : ℝ) ≤ (W.B.card : ℝ) + A.S.card := by
    exact_mod_cast A.primeCounting_le_card_B
  have hF : (W.B.card : ℝ) + (W.E.card : ℝ) ≤ (erdosF n : ℝ) := by
    exact_mod_cast W.card_le_erdosF
  have hEW : (C - ε) * scale n ≤ (W.E.card : ℝ) := hE
  have hkey : (Nat.primeCounting n : ℝ) + c * scale n
      = ((Nat.primeCounting n : ℝ) - ε * scale n) + (C - ε) * scale n := by
    simp only [hε]; ring
  linarith

/-- **The final statement**: assuming the analytic bridge, for every
`c < 3.499` and all sufficiently large `n`,

  `π(n) + c · n^{3/4} / (log n)^{3/2}  ≤  F(n)` .

This is `F(n) ≥ π(n) + (3.499 − o(1)) n^{3/4} (log n)^{−3/2}` in its
standard quantifier form. -/
theorem erdosF_lower_3499 (H : AnalyticBridge) {c : ℝ} (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ) :=
  erdosF_lower_of_bridge H (hc.trans C12_gt_3499)

end Erdos425

/-! ### From `Erdos425/Embedding.lean` -/

/-
# The embedding (averaging) lemma — the KST transfer step

This file removes the strongest part of the analytic bridge.  Previously we
had to *assume* that a C₄-free graph with many edges exists **on the band
primes, using only hyperbola-allowed pairs**.  Here we prove in Lean:

**Lemma.**  Let `R` be any loopless, symmetric, C₄-free graph on a finite
vertex type `V`, let `A` be a set of primes with `|A| = |V|`, and let
`allowed` be any symmetric constraint on pairs of naturals.  Then there is
an injective embedding of `V` into `A` such that the image graph,
restricted to allowed pairs, is a band (in the sense of `BandFamily`) whose
edge-product set `E` satisfies

  `orderedEdgeCount R * allowedPairCount A allowed
      ≤ 2 * |E| * (|A|·(|A|−1))` .

In other words: an **abstract** dense C₄-free graph (e.g. a polarity graph
of PG(2,q)) plus a **count** of allowed pairs automatically yields the
band graphs that the construction needs — the hyperbola constraint costs
exactly the allowed-pair density, as the paper argument claims.

Proof: averaging over all bijections `V ≃ A`.  For a uniformly random
bijection the image of a fixed pair is uniform over pairs of `A`
(proved by composing with permutations of `A`, no probability theory
needed — everything is finite double counting).  Some bijection therefore
achieves at least the average number of allowed edges; its image graph is
C₄-free because C₄-freeness pulls back along injections.

No axioms, no `sorry`.
-/

namespace Erdos425

open Finset

/-! ## Counting definitions -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Number of *ordered* edges of a decidable relation on a fintype. -/
def orderedEdgeCount (R : V → V → Prop) [DecidableRel R] : ℕ :=
  ((Finset.univ : Finset (V × V)).filter fun ij => R ij.1 ij.2).card

/-- Number of *ordered* allowed pairs of distinct elements of `A`. -/
def allowedPairCount (A : Finset ℕ) (allowed : ℕ → ℕ → Prop)
    [DecidableRel allowed] : ℕ :=
  (A.offDiag.filter fun pq => allowed pq.1 pq.2).card

/-- Products of two primes determine the pair up to order. -/
lemma prime_pair_mul_inj {p q p' q' : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : p'.Prime) (hq' : q'.Prime) (h : p * q = p' * q') :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  have hmem : ∀ x ∈ ({p, q} : Multiset ℕ), Nat.Prime x := by
    intro x hx
    rw [Multiset.insert_eq_cons] at hx
    rcases Multiset.mem_cons.1 hx with hx | hx
    · rw [hx]; exact hp
    · rw [Multiset.mem_singleton.1 hx]; exact hq
  have hmem' : ∀ x ∈ ({p', q'} : Multiset ℕ), Nat.Prime x := by
    intro x hx
    rw [Multiset.insert_eq_cons] at hx
    rcases Multiset.mem_cons.1 hx with hx | hx
    · rw [hx]; exact hp'
    · rw [Multiset.mem_singleton.1 hx]; exact hq'
  have := prime_multiset_prod_inj {p, q} {p', q'} hmem hmem'
    (by rwa [Multiset.prod_pair, Multiset.prod_pair])
  exact pair_eq_pair this

/-! ## Two-point transitivity of the symmetric group -/

/-- For any two ordered pairs of distinct points there is a permutation
carrying one to the other. -/
lemma exists_equiv_pair {α : Type*} [DecidableEq α] {x y x' y' : α}
    (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    ∃ τ : α ≃ α, τ x = x' ∧ τ y = y' := by
  classical
  set e₁ := Equiv.swap x x' with he₁
  have h1 : e₁ x = x' := Equiv.swap_apply_left x x'
  set y₁ := e₁ y with hy₁
  have hy₁x' : y₁ ≠ x' := by
    intro h
    apply hxy
    have hyx : e₁ y = e₁ x := by rw [← hy₁, h, h1]
    exact (e₁.injective hyx).symm
  refine ⟨e₁.trans (Equiv.swap y₁ y'), ?_, ?_⟩
  · have hx'ne : x' ≠ y₁ := fun h => hy₁x' h.symm
    simp only [Equiv.trans_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne hx'ne hx'y'
  · simp only [Equiv.trans_apply, ← hy₁]
    exact Equiv.swap_apply_left y₁ y'

section Embedding

variable {A : Finset ℕ}

local notation "α" => {x // x ∈ A}

/-! ## Fiber counting over bijections -/

/-- Fibers of `σ ↦ (σ i, σ j)` over distinct pairs all have the same size. -/
lemma fiber_card_constant (i j : V) {x y x' y' : α} (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    ((Finset.univ : Finset (V ≃ α)).filter
        fun σ => ((σ i : α), (σ j : α)) = (x, y)).card =
    ((Finset.univ : Finset (V ≃ α)).filter
        fun σ => ((σ i : α), (σ j : α)) = (x', y')).card := by
  obtain ⟨τ, hτx, hτy⟩ := exists_equiv_pair hxy hx'y'
  refine Finset.card_bij' (fun σ _ => σ.trans τ) (fun ρ _ => ρ.trans τ.symm)
    ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hσ ⊢
    exact ⟨by rw [Equiv.trans_apply, hσ.1, hτx], by rw [Equiv.trans_apply, hσ.2, hτy]⟩
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hρ ⊢
    constructor
    · rw [Equiv.trans_apply, hρ.1, ← hτx, τ.symm_apply_apply]
    · rw [Equiv.trans_apply, hρ.2, ← hτy, τ.symm_apply_apply]
  · intro σ _
    ext v
    simp
  · intro ρ _
    ext v
    simp

/-- The set of allowed subtype pairs. -/
def allowedSubPairs (allowed : ℕ → ℕ → Prop) [DecidableRel allowed] :
    Finset (α × α) :=
  ((Finset.univ : Finset α).offDiag.filter
    fun p => allowed (p.1.1 : ℕ) (p.2.1 : ℕ))

/-- `allowedSubPairs` has the same size as `allowedPairCount`. -/
lemma allowedSubPairs_card (allowed : ℕ → ℕ → Prop) [DecidableRel allowed] :
    (allowedSubPairs (A := A) allowed).card = allowedPairCount A allowed := by
  apply Finset.card_bij (fun p _ => ((p.1.1 : ℕ), (p.2.1 : ℕ)))
  · rintro ⟨x, y⟩ hp
    simp only [allowedSubPairs, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_univ, true_and] at hp
    simp only [allowedPairCount, Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨x.2, y.2, fun h => hp.1 (Subtype.ext h)⟩, hp.2⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · rintro ⟨p, q⟩ hpq
    simp only [allowedPairCount, Finset.mem_filter, Finset.mem_offDiag] at hpq
    refine ⟨(⟨p, hpq.1.1⟩, ⟨q, hpq.1.2.1⟩), ?_, rfl⟩
    simp only [allowedSubPairs, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_univ, true_and]
    exact ⟨fun h => hpq.1.2.2 (congrArg Subtype.val h), hpq.2⟩

variable (allowed : ℕ → ℕ → Prop) [DecidableRel allowed]

/-- **Per-pair averaging identity**: for any fixed `i ≠ j`,

  `#{σ | allowed (σ i) (σ j)} · (M² − M) = (#allowed pairs) · #(V ≃ A)` . -/
lemma count_allowed_mul (i j : V) (hij : i ≠ j) :
    ((Finset.univ : Finset (V ≃ α)).filter
        fun σ => allowed ((σ i : ℕ)) ((σ j : ℕ))).card *
      ((Finset.univ : Finset α).offDiag).card =
    (allowedSubPairs (A := A) allowed).card *
      (Finset.univ : Finset (V ≃ α)).card := by
  classical
  rcases Finset.eq_empty_or_nonempty
    ((Finset.univ : Finset α).offDiag) with hOD | hOD
  · -- fewer than two elements: both sides vanish
    have hsub : allowedSubPairs (A := A) allowed = ∅ := by
      unfold allowedSubPairs
      rw [hOD, Finset.filter_empty]
    rw [hsub, hOD, Finset.card_empty, Nat.mul_zero, Nat.zero_mul]
  · obtain ⟨p₀, hp₀⟩ := hOD
    set fib : α × α → ℕ := fun p =>
      ((Finset.univ : Finset (V ≃ α)).filter
        fun σ => ((σ i : α), (σ j : α)) = p).card with hfib
    -- constancy of fibers
    have hconst : ∀ p ∈ ((Finset.univ : Finset α).offDiag), fib p = fib p₀ := by
      rintro ⟨px, py⟩ hp
      have hp' : px ≠ py := (Finset.mem_offDiag.1 hp).2.2
      have hp₀' : p₀.1 ≠ p₀.2 := (Finset.mem_offDiag.1 hp₀).2.2
      exact fiber_card_constant i j hp' hp₀'
    -- total count, fiberwise
    have htotal : (Finset.univ : Finset (V ≃ α)).card =
        ((Finset.univ : Finset α).offDiag).card * fib p₀ := by
      have h1 : (Finset.univ : Finset (V ≃ α)).card =
          ∑ p ∈ ((Finset.univ : Finset α).offDiag), fib p := by
        apply Finset.card_eq_sum_card_fiberwise
          (f := fun σ : V ≃ α => ((σ i : α), (σ j : α)))
        intro σ _
        exact Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
          fun h => hij (σ.injective h)⟩
      rw [h1]
      exact Finset.sum_const_nat hconst
    -- allowed count, fiberwise
    have hallowed : ((Finset.univ : Finset (V ≃ α)).filter
        fun σ => allowed ((σ i : ℕ)) ((σ j : ℕ))).card =
        (allowedSubPairs (A := A) allowed).card * fib p₀ := by
      have h1 : ((Finset.univ : Finset (V ≃ α)).filter
          fun σ => allowed ((σ i : ℕ)) ((σ j : ℕ))).card =
          ∑ p ∈ allowedSubPairs (A := A) allowed,
            (((Finset.univ : Finset (V ≃ α)).filter
              fun σ => allowed ((σ i : ℕ)) ((σ j : ℕ))).filter
                fun σ => ((σ i : α), (σ j : α)) = p).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro σ hσ
        have hσ' : allowed ((σ i : ℕ)) ((σ j : ℕ)) := (Finset.mem_filter.1 hσ).2
        unfold allowedSubPairs
        exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
          ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hij (σ.injective h)⟩, hσ'⟩
      have h2 : ∀ p ∈ allowedSubPairs (A := A) allowed,
          (((Finset.univ : Finset (V ≃ α)).filter
            fun σ => allowed ((σ i : ℕ)) ((σ j : ℕ))).filter
              fun σ => ((σ i : α), (σ j : α)) = p).card = fib p := by
        intro p hp
        simp only [allowedSubPairs, Finset.mem_filter, Finset.mem_offDiag,
          Finset.mem_univ, true_and] at hp
        rw [hfib]
        rw [Finset.filter_filter]
        congr 1
        apply Finset.filter_congr
        intro σ _
        constructor
        · rintro ⟨-, h⟩
          exact h
        · intro h
          refine ⟨?_, h⟩
          have h1 : (σ i : α) = p.1 := congrArg Prod.fst h
          have h2 : (σ j : α) = p.2 := congrArg Prod.snd h
          rw [show ((σ i : ℕ)) = ((p.1 : α) : ℕ) from congrArg Subtype.val h1,
            show ((σ j : ℕ)) = ((p.2 : α) : ℕ) from congrArg Subtype.val h2]
          exact hp.2
      rw [h1, Finset.sum_congr rfl h2]
      have h3 : ∀ p ∈ allowedSubPairs (A := A) allowed, fib p = fib p₀ := by
        intro p hp
        apply hconst
        simp only [allowedSubPairs, Finset.mem_filter] at hp
        exact hp.1
      exact Finset.sum_const_nat h3
    rw [hallowed, htotal]
    ring

/-! ## The averaging bound -/

variable (R : V → V → Prop) [DecidableRel R]

/-- The number of `R`-edges that an embedding `σ` sends to allowed pairs. -/
def goodCount (σ : V ≃ α) : ℕ :=
  (((Finset.univ : Finset (V × V)).filter fun ij => R ij.1 ij.2).filter
    fun ij => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).card

/-- **Averaging**: some embedding catches at least the average number of
allowed edges. -/
lemma exists_good_embedding (hcard : Fintype.card V = A.card)
    (hloop : ∀ i, ¬ R i i) :
    ∃ σ : V ≃ α, orderedEdgeCount R * allowedPairCount A allowed ≤
      goodCount allowed R σ * ((Finset.univ : Finset α).offDiag).card := by
  classical
  have hNE : Nonempty (V ≃ α) :=
    ⟨Fintype.equivOfCardEq (by rwa [Fintype.card_coe])⟩
  set edges : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter (fun ij => R ij.1 ij.2) with hedges
  -- the global double count
  have hglobal :
      (∑ σ : V ≃ α, goodCount allowed R σ) *
        ((Finset.univ : Finset α).offDiag).card =
      orderedEdgeCount R * allowedPairCount A allowed *
        (Finset.univ : Finset (V ≃ α)).card := by
    have hswap : (∑ σ : V ≃ α, goodCount allowed R σ) =
        ∑ ij ∈ edges,
          ((Finset.univ : Finset (V ≃ α)).filter
            fun σ => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).card := by
      have h1 : ∀ σ : V ≃ α, goodCount allowed R σ =
          ∑ ij ∈ edges,
            if allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ)) then 1 else 0 := by
        intro σ
        rw [goodCount, Finset.card_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ij _ => (Finset.card_filter _ _).symm
    calc (∑ σ : V ≃ α, goodCount allowed R σ) *
          ((Finset.univ : Finset α).offDiag).card
        = ∑ ij ∈ edges,
            ((Finset.univ : Finset (V ≃ α)).filter
              fun σ => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).card *
            ((Finset.univ : Finset α).offDiag).card := by
          rw [hswap, Finset.sum_mul]
      _ = ∑ _ij ∈ edges,
            (allowedSubPairs (A := A) allowed).card *
              (Finset.univ : Finset (V ≃ α)).card := by
          apply Finset.sum_congr rfl
          intro ij hij
          rw [hedges] at hij
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
          exact count_allowed_mul allowed ij.1 ij.2 (fun h => hloop ij.1 (h ▸ hij))
      _ = edges.card * ((allowedSubPairs (A := A) allowed).card *
            (Finset.univ : Finset (V ≃ α)).card) :=
          Finset.sum_const_nat fun _ _ => rfl
      _ = orderedEdgeCount R * allowedPairCount A allowed *
            (Finset.univ : Finset (V ≃ α)).card := by
          rw [allowedSubPairs_card]
          unfold orderedEdgeCount
          rw [hedges]
          ring
  -- pigeonhole: some σ reaches the average
  by_contra hcon
  push Not at hcon
  have hbound : ∀ σ : V ≃ α,
      goodCount allowed R σ * ((Finset.univ : Finset α).offDiag).card + 1 ≤
        orderedEdgeCount R * allowedPairCount A allowed := by
    intro σ
    exact hcon σ
  have hEA : 0 < orderedEdgeCount R * allowedPairCount A allowed := by
    rcases Nat.eq_zero_or_pos (orderedEdgeCount R * allowedPairCount A allowed)
      with h0 | h
    · have := hbound hNE.some
      omega
    · exact h
  have hsum : (∑ σ : V ≃ α, goodCount allowed R σ) *
      ((Finset.univ : Finset α).offDiag).card ≤
      (orderedEdgeCount R * allowedPairCount A allowed - 1) *
        (Finset.univ : Finset (V ≃ α)).card := by
    rw [Finset.sum_mul]
    calc ∑ σ : V ≃ α, goodCount allowed R σ *
          ((Finset.univ : Finset α).offDiag).card
        ≤ ∑ _σ : V ≃ α, (orderedEdgeCount R * allowedPairCount A allowed - 1) := by
          apply Finset.sum_le_sum
          intro σ _
          have := hbound σ
          omega
      _ = (orderedEdgeCount R * allowedPairCount A allowed - 1) *
            (Finset.univ : Finset (V ≃ α)).card := by
          rw [Finset.sum_const_nat fun _ _ => rfl, Nat.mul_comm]
  rw [hglobal] at hsum
  have hcardpos : 0 < (Finset.univ : Finset (V ≃ α)).card :=
    Finset.card_pos.2 ⟨hNE.some, Finset.mem_univ _⟩
  have hle := Nat.le_of_mul_le_mul_right hsum hcardpos
  omega

/-! ## Packaging the image graph as a band -/

/-- The image band of an embedding: edges of `R` mapped through `σ`,
restricted to allowed pairs. -/
def embedBand (σ : V ≃ α) (hsymmR : ∀ i j, R i j → R j i)
    (hloop : ∀ i, ¬ R i i)
    (hc4 : ∀ w x y z : V, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
        R w x → R x y → R y z → R z w → False)
    (hallow : ∀ p q, allowed p q → allowed q p)
    (hA : ∀ p ∈ A, Nat.Prime p) : BandFamily Unit where
  Adj _ p q := allowed p q ∧ ∃ i j : V, R i j ∧ (σ i : ℕ) = p ∧ (σ j : ℕ) = q
  symm := by
    rintro _ p q ⟨hal, i, j, hR, hi, hj⟩
    exact ⟨hallow p q hal, j, i, hsymmR i j hR, hj, hi⟩
  loopless := by
    rintro _ p ⟨-, i, j, hR, hi, hj⟩
    have : σ i = σ j := Subtype.ext (hi.trans hj.symm)
    exact hloop i ((σ.injective this) ▸ hR)
  prime_of_adj := by
    rintro _ p q ⟨-, i, j, -, hi, -⟩
    exact hi ▸ hA _ (σ i).2
  c4free := by
    rintro _ w x y z hwx hwy hwz hxy hxz hyz
      ⟨-, i₁, j₁, hR1, hi₁, hj₁⟩ ⟨-, i₂, j₂, hR2, hi₂, hj₂⟩
      ⟨-, i₃, j₃, hR3, hi₃, hj₃⟩ ⟨-, i₄, j₄, hR4, hi₄, hj₄⟩
    -- match shared endpoints through injectivity of σ
    have e21 : i₂ = j₁ := σ.injective (Subtype.ext (hi₂.trans hj₁.symm))
    have e32 : i₃ = j₂ := σ.injective (Subtype.ext (hi₃.trans hj₂.symm))
    have e43 : i₄ = j₃ := σ.injective (Subtype.ext (hi₄.trans hj₃.symm))
    have e14 : i₁ = j₄ := σ.injective (Subtype.ext (hi₁.trans hj₄.symm))
    -- distinctness of the four source vertices
    have d1 : i₁ ≠ j₁ := fun h => hwx (by rw [← hi₁, ← hj₁, h])
    have d2 : i₁ ≠ j₂ := fun h => hwy (by rw [← hi₁, ← hj₂, h])
    have d3 : i₁ ≠ j₃ := fun h => hwz (by rw [← hi₁, ← hj₃, h])
    have d4 : j₁ ≠ j₂ := fun h => hxy (by rw [← hj₁, ← hj₂, h])
    have d5 : j₁ ≠ j₃ := fun h => hxz (by rw [← hj₁, ← hj₃, h])
    have d6 : j₂ ≠ j₃ := fun h => hyz (by rw [← hj₂, ← hj₃, h])
    apply hc4 i₁ j₁ j₂ j₃ d1 d2 d3 d4 d5 d6
    · exact hR1
    · rw [← e21]; exact hR2
    · rw [← e32]; exact hR3
    · rw [e43, ← e14] at hR4; exact hR4

/-! ## The main theorem -/

/-- **Embedding lemma (KST transfer).**  Any abstract loopless symmetric
C₄-free graph `R` on `|A|` vertices can be embedded onto a set `A` of
primes so that, keeping only `allowed` pairs, one obtains a band whose
edge-product set `E` satisfies

  `orderedEdgeCount R · allowedPairCount A allowed ≤ 2·|E|·(|A|²−|A|)` .

Together with a dense C₄-free graph (`orderedEdgeCount ≈ N^{3/2}`) and an
allowed-pair count, this yields the per-band edge numbers of the 12-band
construction with no further graph hypotheses. -/
theorem exists_band_of_graph
    (hsymmR : ∀ i j, R i j → R j i)
    (hloop : ∀ i, ¬ R i i)
    (hc4 : ∀ w x y z : V, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
        R w x → R x y → R y z → R z w → False)
    (hA : ∀ p ∈ A, Nat.Prime p)
    (hcard : Fintype.card V = A.card)
    (hallow : ∀ p q, allowed p q → allowed q p) :
    ∃ (b : BandFamily Unit) (E : Finset ℕ),
      (∀ p, b.InSupport () p → p ∈ A) ∧
      (∀ p q, b.Adj () p q → allowed p q) ∧
      (∀ m ∈ E, m ∈ b.edgeProducts) ∧
      orderedEdgeCount R * allowedPairCount A allowed ≤
        2 * E.card * (A.card * A.card - A.card) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_good_embedding allowed R hcard hloop
  refine ⟨embedBand allowed R σ hsymmR hloop hc4 hallow hA,
    (((Finset.univ : Finset (V × V)).filter fun ij => R ij.1 ij.2).filter
      fun ij => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).image
        fun ij => (σ ij.1 : ℕ) * (σ ij.2 : ℕ), ?_, ?_, ?_, ?_⟩
  · -- support is inside A
    rintro p ⟨q, -, i, j, -, hi, -⟩
    exact hi ▸ (σ i).2
  · -- edges are allowed
    rintro p q ⟨hal, -⟩
    exact hal
  · -- E consists of edge products
    intro m hm
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact ⟨(), _, _, ⟨hij.2, ij.1, ij.2, hij.1, rfl, rfl⟩, rfl⟩
  · -- the count
    -- each product has at most 2 ordered preimages
    have himg : goodCount allowed R σ ≤ 2 *
        ((((Finset.univ : Finset (V × V)).filter fun ij => R ij.1 ij.2).filter
          fun ij => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).image
            fun ij => (σ ij.1 : ℕ) * (σ ij.2 : ℕ)).card := by
      apply Finset.card_le_mul_card_image
      intro m hm
      obtain ⟨ij₀, hij₀, hm₀⟩ := Finset.mem_image.1 hm
      have hsub : ((((Finset.univ : Finset (V × V)).filter
          fun ij => R ij.1 ij.2).filter
            fun ij => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).filter
              fun ij => (σ ij.1 : ℕ) * (σ ij.2 : ℕ) = m) ⊆
          {ij₀, (ij₀.2, ij₀.1)} := by
        intro ij hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij hij₀
        have hprod : (σ ij.1 : ℕ) * (σ ij.2 : ℕ) =
            (σ ij₀.1 : ℕ) * (σ ij₀.2 : ℕ) := by rw [hij.2, hm₀]
        have hprime : ∀ v : V, Nat.Prime ((σ v : ℕ)) := fun v => hA _ (σ v).2
        rcases prime_pair_mul_inj (hprime ij.1) (hprime ij.2)
          (hprime ij₀.1) (hprime ij₀.2) hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 : ij.1 = ij₀.1 := σ.injective (Subtype.ext h1)
          have e2 : ij.2 = ij₀.2 := σ.injective (Subtype.ext h2)
          simp [Finset.mem_insert, Prod.ext_iff, e1, e2]
        · have e1 : ij.1 = ij₀.2 := σ.injective (Subtype.ext h1)
          have e2 : ij.2 = ij₀.1 := σ.injective (Subtype.ext h2)
          simp [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, e1, e2]
      calc ((((Finset.univ : Finset (V × V)).filter
            fun ij => R ij.1 ij.2).filter
              fun ij => allowed ((σ ij.1 : ℕ)) ((σ ij.2 : ℕ))).filter
                fun ij => (σ ij.1 : ℕ) * (σ ij.2 : ℕ) = m).card
          ≤ ({ij₀, (ij₀.2, ij₀.1)} : Finset (V × V)).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
    -- offDiag size over the subtype
    have hOD : ((Finset.univ : Finset α).offDiag).card =
        A.card * A.card - A.card := by
      have : ((Finset.univ : Finset α)).offDiag.card =
          (Finset.univ : Finset α).card * (Finset.univ : Finset α).card -
            (Finset.univ : Finset α).card := Finset.offDiag_card _
      simpa [Finset.card_univ, Fintype.card_coe] using this
    calc orderedEdgeCount R * allowedPairCount A allowed
        ≤ goodCount allowed R σ *
            ((Finset.univ : Finset α).offDiag).card := hσ
      _ ≤ (2 * _) * ((Finset.univ : Finset α).offDiag).card :=
          Nat.mul_le_mul_right _ himg
      _ = 2 * _ * (A.card * A.card - A.card) := by rw [hOD]

end Embedding

end Erdos425

/-! ### From `Erdos425/Gluing.lean` -/

/-
# Gluing single bands into a separated family

This file decomposes the analytic bridge one level further: instead of
assuming the existence of one global band assembly, it suffices to provide
**individual bands** (each a `BandFamily Unit` — one graph, no inter-band
structure) whose support enclosures are pairwise disjoint.  Everything
inter-band is *proven* here:

* `glueFamilies` — the combined `BandFamily ℕ`;
* separation of the glued family from disjointness of the enclosures;
* pairwise disjointness of the edge-product sets (via unique
  factorization: a semiprime cannot belong to two bands with disjoint
  supports), hence additivity of the edge counts;
* `analyticBridge_of_pieceBridge` — the reduction `PieceBridge →
  AnalyticBridge`, so the final theorem `erdosF_lower_3499` now follows
  from per-band data.

No axioms, no `sorry`.
-/

namespace Erdos425

open Filter

variable {k : ℕ} {bs : Fin k → BandFamily Unit}

/-- Glue `k` single bands into one `ℕ`-indexed band family (indices `≥ k`
are empty). -/
def glueFamilies (k : ℕ) (bs : Fin k → BandFamily Unit) : BandFamily ℕ where
  Adj m p q := ∃ h : m < k, (bs ⟨m, h⟩).Adj () p q
  symm := by
    rintro m p q ⟨h, hadj⟩
    exact ⟨h, (bs ⟨m, h⟩).symm () p q hadj⟩
  loopless := by
    rintro m p ⟨h, hadj⟩
    exact (bs ⟨m, h⟩).loopless () p hadj
  prime_of_adj := by
    rintro m p q ⟨h, hadj⟩
    exact (bs ⟨m, h⟩).prime_of_adj () p q hadj
  c4free := by
    rintro m w x y z h1 h2 h3 h4 h5 h6 ⟨hk, a1⟩ ⟨hk2, a2⟩ ⟨hk3, a3⟩ ⟨hk4, a4⟩
    exact (bs ⟨m, hk⟩).c4free () w x y z h1 h2 h3 h4 h5 h6 a1 a2 a3 a4

lemma glue_inSupport {m : ℕ} {p : ℕ} :
    (glueFamilies k bs).InSupport m p ↔ ∃ h : m < k, (bs ⟨m, h⟩).InSupport () p := by
  constructor
  · rintro ⟨q, h, hadj⟩
    exact ⟨h, q, hadj⟩
  · rintro ⟨h, q, hadj⟩
    exact ⟨q, h, hadj⟩

/-- Separation of the glued family from disjoint support enclosures. -/
lemma glue_separated (S : Fin k → Finset ℕ)
    (hS : ∀ i p, (bs i).InSupport () p → p ∈ S i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    (glueFamilies k bs).Separated := by
  intro m m' p hm hm'
  obtain ⟨hk, hsup⟩ := glue_inSupport.1 hm
  obtain ⟨hk', hsup'⟩ := glue_inSupport.1 hm'
  by_contra hne
  have hfin : (⟨m, hk⟩ : Fin k) ≠ ⟨m', hk'⟩ := by
    intro h
    exact hne (congrArg Fin.val h)
  exact Finset.disjoint_left.1 (hdisj _ _ hfin)
    (hS ⟨m, hk⟩ p hsup) (hS ⟨m', hk'⟩ p hsup')

/-- Edge products of a piece are edge products of the glued family. -/
lemma glue_edgeProducts_mem {i : Fin k} {m : ℕ}
    (h : m ∈ (bs i).edgeProducts) :
    m ∈ (glueFamilies k bs).edgeProducts := by
  obtain ⟨u, p, q, hadj, rfl⟩ := h
  exact ⟨i.val, p, q, ⟨i.isLt, hadj⟩, rfl⟩

/-- A semiprime cannot be an edge product of two bands with disjoint
support enclosures (unique factorization). -/
lemma glue_E_pairwise_disjoint (S E : Fin k → Finset ℕ)
    (hS : ∀ i p, (bs i).InSupport () p → p ∈ S i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hE : ∀ i, ∀ m ∈ E i, m ∈ (bs i).edgeProducts) :
    ∀ i j : Fin k, i ≠ j → Disjoint (E i) (E j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro m hmi hmj
  obtain ⟨u, p, q, hadj, heq⟩ := hE i m hmi
  obtain ⟨u', p', q', hadj', heq'⟩ := hE j m hmj
  have hprod : p * q = p' * q' := by rw [← heq, ← heq']
  have hp : p.Prime := (bs i).prime_of_adj () p q hadj
  have hq : q.Prime := BandFamily.prime_right hadj
  have hp' : p'.Prime := (bs j).prime_of_adj () p' q' hadj'
  have hq' : q'.Prime := BandFamily.prime_right hadj'
  have hpSi : p ∈ S i := hS i p (BandFamily.inSupport_left hadj)
  have hqSi : q ∈ S i := hS i q (BandFamily.inSupport_right hadj)
  have hp'Sj : p' ∈ S j := hS j p' (BandFamily.inSupport_left hadj')
  rcases prime_pair_mul_inj hp hq hp' hq' hprod with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Finset.disjoint_left.1 (hdisj i j hij) (h1 ▸ hpSi) hp'Sj
  · exact Finset.disjoint_left.1 (hdisj i j hij) (h1 ▸ hpSi)
      (hS j q' (BandFamily.inSupport_right hadj'))

/-! ## The per-piece bridge -/

/-- **The piece bridge**: for every ε > 0 and all large `n` there are
finitely many *individual* bands — each just one symmetric loopless
C₄-free prime-labelled graph — with pairwise disjoint support enclosures,
edge products in `{1,…,n}`, total enclosure size ≤ ε·X_n, and total edge
count ≥ (C12 − ε)·X_n.  All inter-band structure is derived, not assumed. -/
def PieceBridgeAt (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (k : ℕ) (bs : Fin k → BandFamily Unit) (S E : Fin k → Finset ℕ),
      (∀ i p, (bs i).InSupport () p → p ∈ S i) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ i, ∀ m ∈ E i, m ∈ (bs i).edgeProducts ∧ m ∈ Finset.Icc 1 n) ∧
      ((∑ i, ((S i).card : ℝ)) ≤ ε * scale n) ∧
      ((C - ε) * scale n ≤ (∑ i, ((E i).card : ℝ)))

/-- The piece bridge at the 12-band-plus-tail coefficient. -/
def PieceBridge : Prop := PieceBridgeAt C12

/-- **Gluing reduction**: the piece bridge implies the analytic bridge,
at every coefficient level. -/
theorem analyticBridge_of_pieceBridge {C : ℝ} (H : PieceBridgeAt C) :
    AnalyticBridgeAt C := by
  intro ε hε
  filter_upwards [H ε hε] with n hn
  obtain ⟨k, bs, S, E, hS, hdisj, hE, hScard, hEcard⟩ := hn
  classical
  refine ⟨{ family := glueFamilies k bs
            hsep := glue_separated S hS hdisj
            S := Finset.univ.biUnion S
            hS := ?_
            E := Finset.univ.biUnion E
            hE := ?_
            hEn := ?_ }, ?_, ?_⟩
  · -- support enclosure
    intro p m hsup
    obtain ⟨h, hsup'⟩ := glue_inSupport.1 hsup
    exact Finset.mem_biUnion.2 ⟨⟨m, h⟩, Finset.mem_univ _, hS _ p hsup'⟩
  · -- edge products
    intro m hm
    obtain ⟨i, -, hmi⟩ := Finset.mem_biUnion.1 hm
    exact glue_edgeProducts_mem ((hE i m hmi).1)
  · -- range
    intro m hm
    obtain ⟨i, -, hmi⟩ := Finset.mem_biUnion.1 hm
    exact (hE i m hmi).2
  · -- enclosure size
    calc ((Finset.univ.biUnion S).card : ℝ)
        ≤ ((∑ i, (S i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i, ((S i).card : ℝ) := by push_cast; rfl
      _ ≤ ε * scale n := hScard
  · -- edge count
    have hcard : (Finset.univ.biUnion E).card = ∑ i, (E i).card :=
      Finset.card_biUnion (fun i _ j _ hij =>
        glue_E_pairwise_disjoint S E hS hdisj (fun i m hm => (hE i m hm).1) i j hij)
    calc (C - ε) * scale n
        ≤ ∑ i, ((E i).card : ℝ) := hEcard
      _ = (((Finset.univ.biUnion E).card : ℕ) : ℝ) := by rw [hcard]; push_cast; rfl

/-- **The final statement from per-band pieces**: assuming only the piece
bridge, for every `c < 3.499` and all sufficiently large `n`,

  `π(n) + c · n^{3/4} / (log n)^{3/2} ≤ F(n)` . -/
theorem erdosF_lower_3499_of_pieces (H : PieceBridge) {c : ℝ} (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ) :=
  erdosF_lower_3499 (analyticBridge_of_pieceBridge H) hc

/-- **Tail-free final statement**: with the layered tail replaced by the
8 explicit cascade bands (so all pieces are of the uniform band type), the
piece bridge at level `C20` already gives every `c < 3.499`. -/
theorem erdosF_lower_3499_of_uniform_pieces (H : PieceBridgeAt C20)
    {c : ℝ} (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ) :=
  erdosF_lower_of_bridge (analyticBridge_of_pieceBridge H)
    (hc.trans C20_gt_3499)

/-! ## From an abstract C₄-free graph to a piece -/

/-- **Piece generator**: an *abstract* loopless symmetric C₄-free graph `R`
on `|A|` vertices, where `A` is any set of primes, yields a piece for the
bridge — support inside `A`, all edge products ≤ `n`, and edge count
governed by `orderedEdgeCount R` and the number of hyperbola-allowed pairs
of `A`.  This is the formal interface between the KST transfer
(`exists_band_of_graph`) and `PieceBridge`: the only data still to be
supplied per band are an abstract dense C₄-free graph and the two counts
(both classical analytic facts: ER polarity graphs and PNT-type sums). -/
theorem piece_of_abstract_graph (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymmR : ∀ i j, R i j → R j i)
    (hloop : ∀ i, ¬ R i i)
    (hc4 : ∀ w x y z : V, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
        R w x → R x y → R y z → R z w → False)
    (A : Finset ℕ) (hA : ∀ p ∈ A, Nat.Prime p)
    (hcard : Fintype.card V = A.card) :
    ∃ (b : BandFamily Unit) (E : Finset ℕ),
      (∀ p, b.InSupport () p → p ∈ A) ∧
      (∀ m ∈ E, m ∈ b.edgeProducts ∧ m ∈ Finset.Icc 1 n) ∧
      orderedEdgeCount R * allowedPairCount A (fun p q => p * q ≤ n) ≤
        2 * E.card * (A.card * A.card - A.card) := by
  classical
  obtain ⟨b, E, hsup, hadj_allowed, hEprod, hcount⟩ :=
    exists_band_of_graph (A := A) (fun p q => p * q ≤ n) R hsymmR hloop hc4 hA hcard
      (fun p q h => by simpa [Nat.mul_comm q p] using h)
  refine ⟨b, E, hsup, ?_, hcount⟩
  intro m hm
  refine ⟨hEprod m hm, ?_⟩
  obtain ⟨u, p, q, hadj, rfl⟩ := hEprod m hm
  have hle : p * q ≤ n := hadj_allowed p q hadj
  have hp : p.Prime := b.prime_of_adj u p q hadj
  have hq : q.Prime := BandFamily.prime_right hadj
  exact Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero hp.pos.ne' hq.pos.ne'), hle⟩

end Erdos425

/-! ### From `Erdos425/PolarityGraph.lean` -/

/-
# The polarity graph ER_q: a dense C₄-free graph, fully formalized

For a prime `q`, the **Erdős–Rényi polarity graph** ER_q has as vertices the
points of the projective plane PG(2,q) and joins `u ~ v` iff `u·v = 0`.
This file constructs it concretely — points are *normalized* vectors of
`(ZMod q)³` (first nonzero coordinate = 1) — and proves, with no axioms:

* `ER_q` is symmetric and loopless;
* `ER_q` is **C₄-free** — two distinct points have at most one common
  neighbour.  The proof avoids projective-geometry API entirely: it runs
  on the **cross product** and the Lagrange identity
  `w × (u × v) = (w·v)u − (w·u)v`, which are polynomial identities closed
  by `ring`;
* `ER_q` has exactly `q² + q + 1` vertices (orbit counting under scalars);
* every vertex has at least `q` neighbours (each polar line carries
  `q + 1` points — kernel counting via rank–nullity), so the ordered edge
  count is at least `q·(q² + q + 1) ≈ N^{3/2}`.

This discharges the "dense C₄-free graph" input of the analytic bridge:
combined with `exists_band_of_graph` (the KST transfer), the construction
needs no graph-theoretic hypotheses at all — only prime counting.

No axioms beyond mathlib's standard three; no `sorry`.
-/

namespace Erdos425

namespace Polarity

variable (q : ℕ) [Fact q.Prime]

/-- Vectors of `(ZMod q)³`. -/
abbrev F3 := Fin 3 → ZMod q

variable {q}

/-- The standard bilinear form. -/
def dot (u v : F3 q) : ZMod q := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The cross product. -/
def cross (u v : F3 q) : F3 q :=
  fun i => match i with
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

@[simp] lemma cross_apply_0 (u v : F3 q) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma cross_apply_1 (u v : F3 q) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp] lemma cross_apply_2 (u v : F3 q) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma dot_comm (u v : F3 q) : dot u v = dot v u := by
  unfold dot; ring

/-- First-nonzero-coordinate-is-one normalization. -/
def normalized (v : F3 q) : Prop :=
  v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)

instance : DecidablePred (normalized (q := q)) := fun v => by
  unfold normalized; infer_instance

lemma one_ne_zero' : (1 : ZMod q) ≠ 0 := by
  have hq : q.Prime := Fact.out
  haveI : Fact (1 < q) := ⟨hq.one_lt⟩
  exact one_ne_zero

lemma normalized_ne_zero {v : F3 q} (h : normalized v) : v ≠ 0 := by
  intro h0
  rcases h with h | ⟨-, h⟩ | ⟨-, -, h⟩ <;>
    · rw [h0] at h
      exact one_ne_zero' (q := q) (by simpa using h.symm)

/-- Parallel normalized vectors are equal. -/
lemma normalized_parallel_eq {u v : F3 q} (hu : normalized u) (hv : normalized v)
    {c : ZMod q} (h : v = c • u) : v = u := by
  have happ : ∀ i, v i = c * u i := fun i => by rw [h]; rfl
  rcases hu with hu1 | ⟨hu0, hu1⟩ | ⟨hu0, hu1, hu2⟩
  · -- u 0 = 1, so v 0 = c
    have hv0 : v 0 = c := by rw [happ 0, hu1, mul_one]
    have hc : c = 1 := by
      rcases id hv with h1 | ⟨h0, -⟩ | ⟨h0, -, -⟩
      · rw [h1] at hv0; exact hv0.symm
      · rw [h0] at hv0
        exfalso
        -- v 0 = 0 = c makes v = 0, contradicting normalized
        have : v = 0 := by
          ext i
          rw [happ i, ← hv0, zero_mul]; rfl
        exact normalized_ne_zero hv this
      · rw [h0] at hv0
        exfalso
        have : v = 0 := by
          ext i
          rw [happ i, ← hv0, zero_mul]; rfl
        exact normalized_ne_zero hv this
    rw [h, hc, one_smul]
  · -- u 0 = 0, u 1 = 1
    have hv0 : v 0 = 0 := by rw [happ 0, hu0, mul_zero]
    have hv1 : v 1 = c := by rw [happ 1, hu1, mul_one]
    have hc : c = 1 := by
      rcases id hv with h1 | ⟨-, h1⟩ | ⟨-, h1, -⟩
      · rw [h1] at hv0; exact absurd hv0 one_ne_zero'
      · rw [h1] at hv1; exact hv1.symm
      · rw [h1] at hv1
        exfalso
        have : v = 0 := by
          ext i
          rw [happ i, ← hv1, zero_mul]; rfl
        exact normalized_ne_zero hv this
    rw [h, hc, one_smul]
  · -- u 0 = 0, u 1 = 0, u 2 = 1
    have hv0 : v 0 = 0 := by rw [happ 0, hu0, mul_zero]
    have hv1 : v 1 = 0 := by rw [happ 1, hu1, mul_zero]
    have hv2 : v 2 = c := by rw [happ 2, hu2, mul_one]
    have hc : c = 1 := by
      rcases id hv with h1 | ⟨-, h1⟩ | ⟨-, -, h1⟩
      · rw [h1] at hv0; exact absurd hv0 one_ne_zero'
      · rw [h1] at hv1; exact absurd hv1 one_ne_zero'
      · rw [h1] at hv2; exact hv2.symm
    rw [h, hc, one_smul]

/-- Componentwise extensionality with literal indices. -/
lemma ext3 {u v : F3 q} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## Cross-product machinery -/

/-- If `cross a b = 0` and `a ≠ 0` then `b` is a multiple of `a`. -/
lemma proportional_of_cross_eq_zero {a b : F3 q} (ha : a ≠ 0)
    (h : cross a b = 0) : ∃ c : ZMod q, b = c • a := by
  have m0 : a 1 * b 2 = a 2 * b 1 := by
    have h0 := congrFun h 0
    simp only [cross_apply_0, Pi.zero_apply] at h0
    exact sub_eq_zero.1 h0
  have m1 : a 2 * b 0 = a 0 * b 2 := by
    have h1 := congrFun h 1
    simp only [cross_apply_1, Pi.zero_apply] at h1
    exact sub_eq_zero.1 h1
  have m2 : a 0 * b 1 = a 1 * b 0 := by
    have h2 := congrFun h 2
    simp only [cross_apply_2, Pi.zero_apply] at h2
    exact sub_eq_zero.1 h2
  have hex : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply ha
    ext i
    fin_cases i
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  rcases hex with h0 | h1 | h2
  · refine ⟨b 0 / a 0, ext3 ?_ ?_ ?_⟩
    · show b 0 = b 0 / a 0 * a 0
      field_simp
    · show b 1 = b 0 / a 0 * a 1
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
    · show b 2 = b 0 / a 0 * a 2
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
  · refine ⟨b 1 / a 1, ext3 ?_ ?_ ?_⟩
    · show b 0 = b 1 / a 1 * a 0
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
    · show b 1 = b 1 / a 1 * a 1
      field_simp
    · show b 2 = b 1 / a 1 * a 2
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
  · refine ⟨b 2 / a 2, ext3 ?_ ?_ ?_⟩
    · show b 0 = b 2 / a 2 * a 0
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
    · show b 1 = b 2 / a 2 * a 1
      field_simp
      first
      | linear_combination m0
      | linear_combination -m0
      | linear_combination m1
      | linear_combination -m1
      | linear_combination m2
      | linear_combination -m2
    · show b 2 = b 2 / a 2 * a 2
      field_simp

lemma cross_anticomm (a b : F3 q) : cross a b = -cross b a := by
  refine ext3 ?_ ?_ ?_ <;>
    · show _ = (-cross b a) _
      rw [Pi.neg_apply]
      simp only [cross_apply_0, cross_apply_1, cross_apply_2]
      ring

/-- Lagrange: a vector orthogonal to both `u` and `v` has vanishing cross
product with `u × v`. -/
lemma cross_cross_eq_zero {w u v : F3 q} (hu : dot w u = 0) (hv : dot w v = 0) :
    cross w (cross u v) = 0 := by
  have k0 : cross w (cross u v) 0 = u 0 * dot w v - v 0 * dot w u := by
    simp only [cross_apply_0, cross_apply_1, cross_apply_2, dot]; ring
  have k1 : cross w (cross u v) 1 = u 1 * dot w v - v 1 * dot w u := by
    simp only [cross_apply_0, cross_apply_1, cross_apply_2, dot]; ring
  have k2 : cross w (cross u v) 2 = u 2 * dot w v - v 2 * dot w u := by
    simp only [cross_apply_0, cross_apply_1, cross_apply_2, dot]; ring
  refine ext3 ?_ ?_ ?_
  · rw [k0, hu, hv]; simp
  · rw [k1, hu, hv]; simp
  · rw [k2, hu, hv]; simp

/-- Two distinct normalized points span a line: their cross product is
nonzero. -/
lemma cross_ne_zero {u v : F3 q} (hu : normalized u) (hv : normalized v)
    (hne : u ≠ v) : cross u v ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := proportional_of_cross_eq_zero (normalized_ne_zero hu) h
  exact hne (normalized_parallel_eq hu hv hc).symm

/-- **Unique common neighbour**: two distinct normalized points have at most
one normalized common perpendicular. -/
lemma common_perp_unique {u v w w' : F3 q}
    (hu : normalized u) (hv : normalized v) (huv : u ≠ v)
    (hw : normalized w) (hw' : normalized w')
    (h1 : dot w u = 0) (h2 : dot w v = 0)
    (h3 : dot w' u = 0) (h4 : dot w' v = 0) : w = w' := by
  set z := cross u v with hz
  have hz0 : z ≠ 0 := cross_ne_zero hu hv huv
  have hwz : cross z w = 0 := by
    have := cross_cross_eq_zero h1 h2
    rw [cross_anticomm] at this
    exact neg_eq_zero.1 (by rw [← this])
  have hw'z : cross z w' = 0 := by
    have := cross_cross_eq_zero h3 h4
    rw [cross_anticomm] at this
    exact neg_eq_zero.1 (by rw [← this])
  obtain ⟨c, hc⟩ := proportional_of_cross_eq_zero hz0 hwz
  obtain ⟨c', hc'⟩ := proportional_of_cross_eq_zero hz0 hw'z
  have hcne : c ≠ 0 := by
    intro h0
    apply normalized_ne_zero hw
    rw [hc, h0, zero_smul]
  have : w' = (c' / c) • w := by
    rw [hc, hc', smul_smul]
    congr 1
    field_simp
  exact (normalized_parallel_eq hw hw' this).symm

/-! ## The vertex type and the graph -/

variable (q)

/-- Points of PG(2,q): normalized vectors. -/
def Pt := {v : F3 q // normalized v}

instance : Fintype (Pt q) := by unfold Pt; infer_instance
instance : DecidableEq (Pt q) := by unfold Pt; infer_instance

/-- The polarity graph: orthogonality, minus loops. -/
def ER (u w : Pt q) : Prop := dot u.1 w.1 = 0 ∧ u ≠ w

instance : DecidableRel (ER q) := fun u w => by unfold ER; infer_instance

lemma ER_symm {u w : Pt q} (h : ER q u w) : ER q w u :=
  ⟨by rw [dot_comm]; exact h.1, h.2.symm⟩

lemma ER_loopless (u : Pt q) : ¬ ER q u u := fun h => h.2 rfl

/-- **C₄-freeness of the polarity graph.** -/
lemma ER_c4free : ∀ w x y z : Pt q, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z →
    y ≠ z → ER q w x → ER q x y → ER q y z → ER q z w → False := by
  intro w x y z hwx hwy hwz hxy hxz hyz h1 h2 h3 h4
  -- x and z are distinct common neighbours of w and y
  have hxw : dot x.1 w.1 = 0 := by rw [dot_comm]; exact h1.1
  have hxy' : dot x.1 y.1 = 0 := h2.1
  have hzw : dot z.1 w.1 = 0 := h4.1
  have hzy : dot z.1 y.1 = 0 := by rw [dot_comm]; exact h3.1
  have : x = z :=
    Subtype.ext (common_perp_unique w.2 y.2 (fun h => hwy (Subtype.ext h))
      x.2 z.2 hxw hxy' hzw hzy)
  exact hxz this


/-! ## Counting: scalar-orbit machinery -/

variable {q}

lemma exists_coord_ne_zero {v : F3 q} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hv (ext3 (hcon 0) (hcon 1) (hcon 2))

/-- Leading (first nonzero) coordinate. -/
def leading (v : F3 q) : ZMod q :=
  if v 0 ≠ 0 then v 0 else if v 1 ≠ 0 then v 1 else v 2

lemma leading_ne_zero {v : F3 q} (hv : v ≠ 0) : leading v ≠ 0 := by
  unfold leading
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · intro h2
    push Not at h0 h1
    exact hv (ext3 h0 h1 h2)

/-- Scale to leading coordinate 1. -/
def normalize (v : F3 q) : F3 q := (leading v)⁻¹ • v

lemma normalize_apply (v : F3 q) (i : Fin 3) :
    normalize v i = (leading v)⁻¹ * v i := rfl

lemma normalized_normalize {v : F3 q} (hv : v ≠ 0) : normalized (normalize v) := by
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := fun h2 => hv (ext3 h0 h1 h2)
      have hl : leading v = v 2 := by
        unfold leading
        rw [if_neg (by simpa using h0), if_neg (by simpa using h1)]
      refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩) <;> rw [normalize_apply, hl]
      · rw [h0, mul_zero]
      · rw [h1, mul_zero]
      · field_simp
  
    · have hl : leading v = v 1 := by
        unfold leading
        rw [if_neg (by simpa using h0), if_pos h1]
      refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> rw [normalize_apply, hl]
      · rw [h0, mul_zero]
      · field_simp
  · have hl : leading v = v 0 := by
      unfold leading
      rw [if_pos h0]
    refine Or.inl ?_
    rw [normalize_apply, hl]
    field_simp

lemma leading_of_normalized {v : F3 q} (h : normalized v) : leading v = 1 := by
  unfold leading
  rcases h with h1 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
  · rw [if_pos]
    · exact h1
    · rw [h1]; exact one_ne_zero' (q := q)
  · rw [if_neg (by simpa using h0), if_pos]
    · exact h1
    · rw [h1]; exact one_ne_zero' (q := q)
  · rw [if_neg (by simpa using h0), if_neg (by simpa using h1)]
    exact h2

lemma normalize_of_normalized {v : F3 q} (h : normalized v) : normalize v = v := by
  unfold normalize
  rw [leading_of_normalized h, inv_one, one_smul]

lemma leading_smul {v : F3 q} (hv : v ≠ 0) {c : ZMod q} (hc : c ≠ 0) :
    leading (c • v) = c * leading v := by
  have e0 : (c • v) 0 = c * v 0 := rfl
  have e1 : (c • v) 1 = c * v 1 := rfl
  have e2 : (c • v) 2 = c * v 2 := rfl
  unfold leading
  rw [e0, e1, e2]
  by_cases h0 : v 0 = 0 <;> by_cases h1 : v 1 = 0 <;>
    simp [h0, h1, hc, mul_ne_zero_iff]

lemma normalize_smul {v : F3 q} (hv : v ≠ 0) {c : ZMod q} (hc : c ≠ 0) :
    normalize (c • v) = normalize v := by
  unfold normalize
  rw [leading_smul hv hc, smul_smul]
  congr 1
  field_simp [leading_ne_zero hv]

lemma eq_leading_smul_normalize {v : F3 q} (hv : v ≠ 0) :
    v = leading v • normalize v := by
  unfold normalize
  rw [smul_smul]
  rw [mul_inv_cancel₀ (leading_ne_zero hv), one_smul]

/-- **Orbit counting**: a scalar-closed finite set containing `0` has
`(q−1)·(number of normalized members) + 1` elements. -/
lemma card_scalar_closed (S : Finset (F3 q)) (h0 : (0 : F3 q) ∈ S)
    (hcl : ∀ (c : ZMod q), c ≠ 0 → ∀ v ∈ S, c • v ∈ S) :
    S.card = (q - 1) * (S.filter normalized).card + 1 := by
  classical
  haveI : NeZero q := ⟨(Fact.out : q.Prime).pos.ne'⟩
  have herase : (S.erase 0).card + 1 = S.card := Finset.card_erase_add_one h0
  have hfib : (S.erase 0).card =
      ∑ w ∈ S.filter normalized, ((S.erase 0).filter fun v => normalize v = w).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_erase.1 hv).1
    have hvS : v ∈ S := (Finset.mem_erase.1 hv).2
    refine Finset.mem_filter.2 ⟨?_, normalized_normalize hv0⟩
    rw [show normalize v = (leading v)⁻¹ • v from rfl]
    exact hcl _ (inv_ne_zero (leading_ne_zero hv0)) v hvS
  have hconst : ∀ w ∈ S.filter normalized,
      ((S.erase 0).filter fun v => normalize v = w).card = q - 1 := by
    intro w hw
    obtain ⟨hwS, hwn⟩ := Finset.mem_filter.1 hw
    have hw0 : w ≠ 0 := normalized_ne_zero hwn
    obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hw0
    have hset : ((S.erase 0).filter fun v => normalize v = w) =
        ((Finset.univ : Finset (ZMod q)).filter (· ≠ 0)).image (· • w) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hv0, hvS⟩, hnv⟩
        refine ⟨leading v, leading_ne_zero hv0, ?_⟩
        rw [← hnv]
        exact (eq_leading_smul_normalize hv0).symm
      · rintro ⟨c, hc, rfl⟩
        refine ⟨⟨?_, hcl c hc w hwS⟩, ?_⟩
        · intro hzero
          rcases smul_eq_zero.1 hzero with h | h
          · exact hc h
          · exact hw0 h
        · rw [normalize_smul hw0 hc, normalize_of_normalized hwn]
    rw [hset, Finset.card_image_of_injOn, ]
    · have : ((Finset.univ : Finset (ZMod q)).filter (· ≠ 0)) =
          Finset.univ.erase 0 := by
        ext c
        simp [Finset.mem_erase, and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        ZMod.card]
    · intro c hc c' hc' hcc
      have : c * w i₀ = c' * w i₀ := by
        have := congrFun hcc i₀
        exact this
      exact mul_right_cancel₀ hi₀ this
  rw [Finset.sum_congr rfl hconst, Finset.sum_const_nat (fun _ h => rfl),
    Nat.mul_comm] at hfib
  omega

variable (q)

/-- The projective plane has `q² + q + 1` points. -/
lemma card_Pt : Fintype.card (Pt q) = q ^ 2 + q + 1 := by
  classical
  haveI : NeZero q := ⟨(Fact.out : q.Prime).pos.ne'⟩
  have horb := card_scalar_closed (Finset.univ : Finset (F3 q))
    (Finset.mem_univ _) (fun c hc v _ => Finset.mem_univ _)
  have huniv : (Finset.univ : Finset (F3 q)).card = q ^ 3 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card]
    simp
  have hsub : Fintype.card (Pt q) =
      ((Finset.univ : Finset (F3 q)).filter normalized).card := by
    unfold Pt
    exact Fintype.card_subtype _
  set X := ((Finset.univ : Finset (F3 q)).filter normalized).card with hX
  have heq : q ^ 3 = (q - 1) * X + 1 := by rw [← huniv, horb]
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hsimp : (r + 1) - 1 = r := by omega
  rw [hsimp] at heq
  have hexp : (r + 1) ^ 3 = r * (r ^ 2 + 3 * r + 3) + 1 := by ring
  have hcancel : r * X = r * (r ^ 2 + 3 * r + 3) := by
    have h1 : r * X + 1 = r * (r ^ 2 + 3 * r + 3) + 1 := by
      rw [← heq, hexp]
    omega
  have hr1 : 1 ≤ r := by omega
  have hXval : X = r ^ 2 + 3 * r + 3 :=
    Nat.eq_of_mul_eq_mul_left (by omega) hcancel
  rw [hsub, hXval]
  ring

variable {q}

/-! ## Counting: the polar line -/

/-- The polarity functional as a linear map. -/
def dotMap (u : F3 q) : F3 q →ₗ[ZMod q] ZMod q where
  toFun x := dot u x
  map_add' x y := by
    unfold dot
    have e : ∀ i : Fin 3, (x + y) i = x i + y i := fun _ => rfl
    rw [e 0, e 1, e 2]
    ring
  map_smul' c x := by
    unfold dot
    have e : ∀ i : Fin 3, (c • x) i = c * x i := fun _ => rfl
    rw [e 0, e 1, e 2]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

@[simp] lemma dotMap_apply (u x : F3 q) : dotMap u x = dot u x := rfl

lemma dotMap_surjective {u : F3 q} (hu : u ≠ 0) :
    Function.Surjective (dotMap u) := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hu
  intro y
  fin_cases i
  · have hi' : u 0 ≠ 0 := hi
    refine ⟨fun j => match j with
      | ⟨0, _⟩ => y / u 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0, ?_⟩
    show u 0 * (y / u 0) + u 1 * 0 + u 2 * 0 = y
    field_simp
    ring
  · have hi' : u 1 ≠ 0 := hi
    refine ⟨fun j => match j with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => y / u 1 | ⟨2, _⟩ => 0, ?_⟩
    show u 0 * 0 + u 1 * (y / u 1) + u 2 * 0 = y
    field_simp
    ring
  · have hi' : u 2 ≠ 0 := hi
    refine ⟨fun j => match j with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => y / u 2, ?_⟩
    show u 0 * 0 + u 1 * 0 + u 2 * (y / u 2) = y
    field_simp
    ring

/-- The kernel of the polarity functional has `q²` elements. -/
lemma card_perp {u : F3 q} (hu : u ≠ 0) :
    ((Finset.univ : Finset (F3 q)).filter fun x => dot u x = 0).card = q ^ 2 := by
  classical
  haveI : NeZero q := ⟨(Fact.out : q.Prime).pos.ne'⟩
  have e : {x : F3 q // dot u x = 0} ≃ LinearMap.ker (dotMap u) :=
    Equiv.subtypeEquivRight fun x => by simp [LinearMap.mem_ker]
  haveI : Fintype (LinearMap.ker (dotMap u)) := Fintype.ofEquiv _ e
  have hcard : ((Finset.univ : Finset (F3 q)).filter fun x => dot u x = 0).card =
      Fintype.card (LinearMap.ker (dotMap u)) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e
  rw [hcard]
  have hfin : Module.finrank (ZMod q) (F3 q) = 3 := by
    simp [Module.finrank_pi]
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotMap u)
  rw [LinearMap.range_eq_top.2 (dotMap_surjective hu), finrank_top,
    Module.finrank_self, hfin] at hrn
  have hker : Module.finrank (ZMod q) (LinearMap.ker (dotMap u)) = 2 := by omega
  rw [Module.card_eq_pow_finrank (K := ZMod q), hker, ZMod.card]

/-- The polar line of a nonzero vector carries `q + 1` normalized points. -/
lemma card_perp_normalized {u : F3 q} (hu : u ≠ 0) :
    ((Finset.univ : Finset (F3 q)).filter
      fun x => normalized x ∧ dot u x = 0).card = q + 1 := by
  classical
  set S := (Finset.univ : Finset (F3 q)).filter (fun x => dot u x = 0) with hS
  have h0S : (0 : F3 q) ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    unfold dot
    simp
  have hcl : ∀ (c : ZMod q), c ≠ 0 → ∀ v ∈ S, c • v ∈ S := by
    intro c hc v hv
    have hdv : dot u v = 0 := (Finset.mem_filter.1 hv).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have : dot u (c • v) = c * dot u v := by
      unfold dot
      have e0 : (c • v) 0 = c * v 0 := rfl
      have e1 : (c • v) 1 = c * v 1 := rfl
      have e2 : (c • v) 2 = c * v 2 := rfl
      rw [e0, e1, e2]; ring
    rw [this, hdv, mul_zero]
  have horb := card_scalar_closed S h0S hcl
  have hcard := card_perp hu
  rw [← hS] at hcard
  have hfilter : S.filter normalized =
      (Finset.univ : Finset (F3 q)).filter
        (fun x => normalized x ∧ dot u x = 0) := by
    rw [hS, Finset.filter_filter]
    apply Finset.filter_congr
    intro x _
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  rw [hfilter] at horb
  set Z := ((Finset.univ : Finset (F3 q)).filter
    (fun x => normalized x ∧ dot u x = 0)).card
  have heq : q ^ 2 = (q - 1) * Z + 1 := by rw [← hcard, horb]
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hsimp : (r + 1) - 1 = r := by omega
  rw [hsimp] at heq
  have hexp : (r + 1) ^ 2 = r * (r + 2) + 1 := by ring
  have hcancel : r * Z = r * (r + 2) := by
    have h1 : r * Z + 1 = r * (r + 2) + 1 := by rw [← heq, hexp]
    omega
  have hZ : Z = r + 2 := Nat.eq_of_mul_eq_mul_left (by omega) hcancel
  omega

/-! ## Degree and edge count -/

lemma degree_ge (u : Pt q) :
    q ≤ ((Finset.univ : Finset (Pt q)).filter fun w => ER q u w).card := by
  classical
  have hu0 : u.1 ≠ 0 := normalized_ne_zero u.2
  have hline : ((Finset.univ : Finset (Pt q)).filter
      fun w => dot u.1 w.1 = 0).card = q + 1 := by
    rw [← card_perp_normalized hu0]
    apply Finset.card_bij (fun w _ => w.1)
    · intro w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, w.2, ?_⟩
      exact (Finset.mem_filter.1 hw).2
    · intro w _ w' _ h
      exact Subtype.ext h
    · intro x hx
      obtain ⟨-, hn, hd⟩ := Finset.mem_filter.1 hx
      exact ⟨⟨x, hn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, rfl⟩
  have hset : ((Finset.univ : Finset (Pt q)).filter fun w => ER q u w) =
      ((Finset.univ : Finset (Pt q)).filter fun w => dot u.1 w.1 = 0).erase u := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ER]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 h.symm, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h => h1 h.symm⟩
  rw [hset]
  have := Finset.pred_card_le_card_erase
    (s := (Finset.univ : Finset (Pt q)).filter fun w => dot u.1 w.1 = 0) (a := u)
  omega

variable (q)

/-- The ordered edge count of ER_q is at least `q·(q²+q+1) ≈ N^{3/2}`. -/
lemma edge_count : q * (q ^ 2 + q + 1) ≤ orderedEdgeCount (ER q) := by
  classical
  unfold orderedEdgeCount
  have hfib : ((Finset.univ : Finset (Pt q × Pt q)).filter
      fun ij => ER q ij.1 ij.2).card =
      ∑ u : Pt q, (((Finset.univ : Finset (Pt q × Pt q)).filter
        fun ij => ER q ij.1 ij.2).filter fun ij => ij.1 = u).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro ij _
    exact Finset.mem_univ _
  have hkey : ∀ u : Pt q,
      (((Finset.univ : Finset (Pt q × Pt q)).filter
        fun ij => ER q ij.1 ij.2).filter fun ij => ij.1 = u).card =
      ((Finset.univ : Finset (Pt q)).filter fun w => ER q u w).card := by
    intro u
    apply Finset.card_bij (fun ij _ => ij.2)
    · intro ij hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      rw [← hij.2]
      exact hij.1
    · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
      simp only [Finset.mem_filter] at hab hab'
      have : a = a' := hab.2.trans hab'.2.symm
      simp only [Prod.mk.injEq]
      exact ⟨this, h⟩
    · intro w hw
      exact ⟨(u, w), Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩, rfl⟩,
        rfl⟩
  rw [hfib, Finset.sum_congr rfl (fun u _ => hkey u)]
  calc q * (q ^ 2 + q + 1) = (q ^ 2 + q + 1) * q := by ring
    _ = ∑ _u : Pt q, q := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, card_Pt]
    _ ≤ ∑ u : Pt q, ((Finset.univ : Finset (Pt q)).filter
          fun w => ER q u w).card :=
        Finset.sum_le_sum fun u _ => degree_ge u

/-! ## Packaging -/

/-- **The dense C₄-free graph, unconditionally**: for every prime `q` there
is a symmetric loopless C₄-free graph on `q² + q + 1` vertices with at
least `q·(q²+q+1)` ordered edges — the polarity graph of PG(2,q). -/
theorem exists_dense_c4free :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (R : V → V → Prop)
      (_ : DecidableRel R),
      (∀ i j, R i j → R j i) ∧ (∀ i, ¬ R i i) ∧
      (∀ w x y z : V, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
        R w x → R x y → R y z → R z w → False) ∧
      Fintype.card V = q ^ 2 + q + 1 ∧
      q * (q ^ 2 + q + 1) ≤ orderedEdgeCount R :=
  ⟨Pt q, inferInstance, inferInstance, ER q, inferInstance,
    fun _ _ h => ER_symm q h, ER_loopless q, ER_c4free q, card_Pt q, edge_count q⟩

end Polarity

end Erdos425

/-! ### From `Erdos425/Bands.lean` -/

/-
# The 20 explicit bands as data

Auto-generated by `exp/07_bands.py`.  For each band `i < 20` (12 main v23
bands + 8 tail-cascade bands) this file provides

* `bandQ i` — exact rational window endpoints `(a, b, c, d)`;
* `bandSet i n` — the band's primes in `(a√n, b√n] ∪ (c√n, d√n]`, encoded
  by the decidable squared comparisons `a²n < p² ≤ b²n`;
* `bandW i = 2((b−a)+(d−c))`, `bandRho i = 4(b−a)² + 8J_i`,
  `bandGval i = bandG aᵢ bᵢ cᵢ dᵢ J_i` — the real density constants;
* `sum_bandGval : ∑ i, bandGval i = C20`;
* `windowPos` / `windowSep` — positivity and pairwise separation of all 40
  windows (rational inequalities), hence `bandSet_disjoint`;
* `bandW_pos` and the identity `bandG_identity` (`g·2w² = ρ·w·√w`),
  used by the ε-arithmetic in `Pieces.lean`.

No axioms, no `sorry`.
-/

namespace Erdos425

namespace Bands

set_option maxHeartbeats 4000000

/-- Rational window endpoints `(a, b, c, d)` of the 20 bands. -/
def bandQ : Fin 20 → ℚ × ℚ × ℚ × ℚ :=
  fun i => match i with
  | ⟨0, _⟩ => ((1099/50000000000 : ℚ), (1183/10000000000 : ℚ), (3076000 : ℚ), (15190000 : ℚ))
  | ⟨1, _⟩ => ((1183/10000000000 : ℚ), (5521/10000000000 : ℚ), (689800 : ℚ), (3076000 : ℚ))
  | ⟨2, _⟩ => ((5521/10000000000 : ℚ), (479/200000000 : ℚ), (162600 : ℚ), (689800 : ℚ))
  | ⟨3, _⟩ => ((479/200000000 : ℚ), (501/50000000 : ℚ), (39290 : ℚ), (162600 : ℚ))
  | ⟨4, _⟩ => ((501/50000000 : ℚ), (103/2500000 : ℚ), (9609 : ℚ), (39290 : ℚ))
  | ⟨5, _⟩ => ((103/2500000 : ℚ), (1679/10000000 : ℚ), (2365 : ℚ), (9609 : ℚ))
  | ⟨6, _⟩ => ((1679/10000000 : ℚ), (6811/10000000 : ℚ), (2918/5 : ℚ), (2365 : ℚ))
  | ⟨7, _⟩ => ((6811/10000000 : ℚ), (2757/1000000 : ℚ), (1443/10 : ℚ), (2918/5 : ℚ))
  | ⟨8, _⟩ => ((2757/1000000 : ℚ), (223/20000 : ℚ), (3569/100 : ℚ), (1443/10 : ℚ))
  | ⟨9, _⟩ => ((223/20000 : ℚ), (4509/100000 : ℚ), (4419/500 : ℚ), (3569/100 : ℚ))
  | ⟨10, _⟩ => ((4509/100000 : ℚ), (1837/10000 : ℚ), (2221/1000 : ℚ), (4419/500 : ℚ))
  | ⟨11, _⟩ => ((1837/10000 : ℚ), (1 : ℚ), (1 : ℚ), (2221/1000 : ℚ))
  | ⟨12, _⟩ => ((1/136108124 : ℚ), (1099/50000000000 : ℚ), (15190000 : ℚ), (50000000000/1099 : ℚ))
  | ⟨13, _⟩ => ((1/408113292 : ℚ), (1/136108124 : ℚ), (50000000000/1099 : ℚ), (136108124 : ℚ))
  | ⟨14, _⟩ => ((1/1229271411 : ℚ), (1/408113292 : ℚ), (136108124 : ℚ), (408113292 : ℚ))
  | ⟨15, _⟩ => ((1/3933600818 : ℚ), (1/1229271411 : ℚ), (408113292 : ℚ), (1229271411 : ℚ))
  | ⟨16, _⟩ => ((1/13653927552 : ℚ), (1/3933600818 : ℚ), (1229271411 : ℚ), (3933600818 : ℚ))
  | ⟨17, _⟩ => ((1/54614964500 : ℚ), (1/13653927552 : ℚ), (3933600818 : ℚ), (13653927552 : ℚ))
  | ⟨18, _⟩ => ((1/319928336053 : ℚ), (1/54614964500 : ℚ), (13653927552 : ℚ), (54614964500 : ℚ))
  | ⟨_ + 19, _⟩ => ((1/3333333333333 : ℚ), (1/319928336053 : ℚ), (54614964500 : ℚ), (319928336053 : ℚ))

/-- Real vertex-density constants `w_i = 2((b−a)+(d−c))`. -/
noncomputable def bandW : Fin 20 → ℝ :=
  fun i => match i with
  | ⟨0, _⟩ => 2 * ((0.0000001183 - 0.00000002198) + (15190000 - 3076000))
  | ⟨1, _⟩ => 2 * ((0.0000005521 - 0.0000001183) + (3076000 - 689800))
  | ⟨2, _⟩ => 2 * ((0.000002395 - 0.0000005521) + (689800 - 162600))
  | ⟨3, _⟩ => 2 * ((0.00001002 - 0.000002395) + (162600 - 39290))
  | ⟨4, _⟩ => 2 * ((0.0000412 - 0.00001002) + (39290 - 9609))
  | ⟨5, _⟩ => 2 * ((0.0001679 - 0.0000412) + (9609 - 2365))
  | ⟨6, _⟩ => 2 * ((0.0006811 - 0.0001679) + (2365 - 583.6))
  | ⟨7, _⟩ => 2 * ((0.002757 - 0.0006811) + (583.6 - 144.3))
  | ⟨8, _⟩ => 2 * ((0.01115 - 0.002757) + (144.3 - 35.69))
  | ⟨9, _⟩ => 2 * ((0.04509 - 0.01115) + (35.69 - 8.838))
  | ⟨10, _⟩ => 2 * ((0.1837 - 0.04509) + (8.838 - 2.221))
  | ⟨11, _⟩ => 2 * ((1 - 0.1837) + (2.221 - 1))
  | ⟨12, _⟩ => 2 * ((0.00000002198 - (1/136108124)) + ((50000000000/1099) - 15190000))
  | ⟨13, _⟩ => 2 * (((1/136108124) - (1/408113292)) + (136108124 - (50000000000/1099)))
  | ⟨14, _⟩ => 2 * (((1/408113292) - (1/1229271411)) + (408113292 - 136108124))
  | ⟨15, _⟩ => 2 * (((1/1229271411) - (1/3933600818)) + (1229271411 - 408113292))
  | ⟨16, _⟩ => 2 * (((1/3933600818) - (1/13653927552)) + (3933600818 - 1229271411))
  | ⟨17, _⟩ => 2 * (((1/13653927552) - (1/54614964500)) + (13653927552 - 3933600818))
  | ⟨18, _⟩ => 2 * (((1/54614964500) - (1/319928336053)) + (54614964500 - 13653927552))
  | ⟨_ + 19, _⟩ => 2 * (((1/319928336053) - (1/3333333333333)) + (319928336053 - 54614964500))

/-- Real ordered-pair-density constants `ρ_i = 4(b−a)² + 8J_i`. -/
noncomputable def bandRho : Fin 20 → ℝ :=
  fun i => match i with
  | ⟨0, _⟩ => 4 * (0.0000001183 - 0.00000002198) ^ 2 + 8 * (bandJmid 0.00000002198 0.0000001183 3076000 15190000)
  | ⟨1, _⟩ => 4 * (0.0000005521 - 0.0000001183) ^ 2 + 8 * (bandJmid 0.0000001183 0.0000005521 689800 3076000)
  | ⟨2, _⟩ => 4 * (0.000002395 - 0.0000005521) ^ 2 + 8 * (bandJmid 0.0000005521 0.000002395 162600 689800)
  | ⟨3, _⟩ => 4 * (0.00001002 - 0.000002395) ^ 2 + 8 * (bandJmid 0.000002395 0.00001002 39290 162600)
  | ⟨4, _⟩ => 4 * (0.0000412 - 0.00001002) ^ 2 + 8 * (bandJmid 0.00001002 0.0000412 9609 39290)
  | ⟨5, _⟩ => 4 * (0.0001679 - 0.0000412) ^ 2 + 8 * (bandJmid 0.0000412 0.0001679 2365 9609)
  | ⟨6, _⟩ => 4 * (0.0006811 - 0.0001679) ^ 2 + 8 * (bandJmid 0.0001679 0.0006811 583.6 2365)
  | ⟨7, _⟩ => 4 * (0.002757 - 0.0006811) ^ 2 + 8 * (bandJmid 0.0006811 0.002757 144.3 583.6)
  | ⟨8, _⟩ => 4 * (0.01115 - 0.002757) ^ 2 + 8 * (bandJmid 0.002757 0.01115 35.69 144.3)
  | ⟨9, _⟩ => 4 * (0.04509 - 0.01115) ^ 2 + 8 * (bandJmid 0.01115 0.04509 8.838 35.69)
  | ⟨10, _⟩ => 4 * (0.1837 - 0.04509) ^ 2 + 8 * (bandJmid 0.04509 0.1837 2.221 8.838)
  | ⟨11, _⟩ => 4 * (1 - 0.1837) ^ 2 + 8 * (bandJtop 0.1837 1 1 2.221)
  | ⟨12, _⟩ => 4 * (0.00000002198 - (1/136108124)) ^ 2 + 8 * (bandJmid (1/136108124) 0.00000002198 15190000 (50000000000/1099))
  | ⟨13, _⟩ => 4 * ((1/136108124) - (1/408113292)) ^ 2 + 8 * (bandJmid (1/408113292) (1/136108124) (50000000000/1099) 136108124)
  | ⟨14, _⟩ => 4 * ((1/408113292) - (1/1229271411)) ^ 2 + 8 * (bandJmid (1/1229271411) (1/408113292) 136108124 408113292)
  | ⟨15, _⟩ => 4 * ((1/1229271411) - (1/3933600818)) ^ 2 + 8 * (bandJmid (1/3933600818) (1/1229271411) 408113292 1229271411)
  | ⟨16, _⟩ => 4 * ((1/3933600818) - (1/13653927552)) ^ 2 + 8 * (bandJmid (1/13653927552) (1/3933600818) 1229271411 3933600818)
  | ⟨17, _⟩ => 4 * ((1/13653927552) - (1/54614964500)) ^ 2 + 8 * (bandJmid (1/54614964500) (1/13653927552) 3933600818 13653927552)
  | ⟨18, _⟩ => 4 * ((1/54614964500) - (1/319928336053)) ^ 2 + 8 * (bandJmid (1/319928336053) (1/54614964500) 13653927552 54614964500)
  | ⟨_ + 19, _⟩ => 4 * ((1/319928336053) - (1/3333333333333)) ^ 2 + 8 * (bandJmid (1/3333333333333) (1/319928336053) 54614964500 319928336053)

/-- The band coefficients `g_i`. -/
noncomputable def bandGval : Fin 20 → ℝ :=
  fun i => match i with
  | ⟨0, _⟩ => bandG 0.00000002198 0.0000001183 3076000 15190000 (bandJmid 0.00000002198 0.0000001183 3076000 15190000)
  | ⟨1, _⟩ => bandG 0.0000001183 0.0000005521 689800 3076000 (bandJmid 0.0000001183 0.0000005521 689800 3076000)
  | ⟨2, _⟩ => bandG 0.0000005521 0.000002395 162600 689800 (bandJmid 0.0000005521 0.000002395 162600 689800)
  | ⟨3, _⟩ => bandG 0.000002395 0.00001002 39290 162600 (bandJmid 0.000002395 0.00001002 39290 162600)
  | ⟨4, _⟩ => bandG 0.00001002 0.0000412 9609 39290 (bandJmid 0.00001002 0.0000412 9609 39290)
  | ⟨5, _⟩ => bandG 0.0000412 0.0001679 2365 9609 (bandJmid 0.0000412 0.0001679 2365 9609)
  | ⟨6, _⟩ => bandG 0.0001679 0.0006811 583.6 2365 (bandJmid 0.0001679 0.0006811 583.6 2365)
  | ⟨7, _⟩ => bandG 0.0006811 0.002757 144.3 583.6 (bandJmid 0.0006811 0.002757 144.3 583.6)
  | ⟨8, _⟩ => bandG 0.002757 0.01115 35.69 144.3 (bandJmid 0.002757 0.01115 35.69 144.3)
  | ⟨9, _⟩ => bandG 0.01115 0.04509 8.838 35.69 (bandJmid 0.01115 0.04509 8.838 35.69)
  | ⟨10, _⟩ => bandG 0.04509 0.1837 2.221 8.838 (bandJmid 0.04509 0.1837 2.221 8.838)
  | ⟨11, _⟩ => bandG 0.1837 1 1 2.221 (bandJtop 0.1837 1 1 2.221)
  | ⟨12, _⟩ => bandG (1/136108124) 0.00000002198 15190000 (50000000000/1099) (bandJmid (1/136108124) 0.00000002198 15190000 (50000000000/1099))
  | ⟨13, _⟩ => bandG (1/408113292) (1/136108124) (50000000000/1099) 136108124 (bandJmid (1/408113292) (1/136108124) (50000000000/1099) 136108124)
  | ⟨14, _⟩ => bandG (1/1229271411) (1/408113292) 136108124 408113292 (bandJmid (1/1229271411) (1/408113292) 136108124 408113292)
  | ⟨15, _⟩ => bandG (1/3933600818) (1/1229271411) 408113292 1229271411 (bandJmid (1/3933600818) (1/1229271411) 408113292 1229271411)
  | ⟨16, _⟩ => bandG (1/13653927552) (1/3933600818) 1229271411 3933600818 (bandJmid (1/13653927552) (1/3933600818) 1229271411 3933600818)
  | ⟨17, _⟩ => bandG (1/54614964500) (1/13653927552) 3933600818 13653927552 (bandJmid (1/54614964500) (1/13653927552) 3933600818 13653927552)
  | ⟨18, _⟩ => bandG (1/319928336053) (1/54614964500) 13653927552 54614964500 (bandJmid (1/319928336053) (1/54614964500) 13653927552 54614964500)
  | ⟨_ + 19, _⟩ => bandG (1/3333333333333) (1/319928336053) 54614964500 319928336053 (bandJmid (1/3333333333333) (1/319928336053) 54614964500 319928336053)

/-- The 20 band coefficients sum to the certified `C20`. -/
lemma sum_bandGval : (∑ i : Fin 20, bandGval i) = C20 := by
  have h : (∑ i : Fin 20, bandGval i) =
      bandG 0.00000002198 0.0000001183 3076000 15190000 (bandJmid 0.00000002198 0.0000001183 3076000 15190000)
      + bandG 0.0000001183 0.0000005521 689800 3076000 (bandJmid 0.0000001183 0.0000005521 689800 3076000)
      + bandG 0.0000005521 0.000002395 162600 689800 (bandJmid 0.0000005521 0.000002395 162600 689800)
      + bandG 0.000002395 0.00001002 39290 162600 (bandJmid 0.000002395 0.00001002 39290 162600)
      + bandG 0.00001002 0.0000412 9609 39290 (bandJmid 0.00001002 0.0000412 9609 39290)
      + bandG 0.0000412 0.0001679 2365 9609 (bandJmid 0.0000412 0.0001679 2365 9609)
      + bandG 0.0001679 0.0006811 583.6 2365 (bandJmid 0.0001679 0.0006811 583.6 2365)
      + bandG 0.0006811 0.002757 144.3 583.6 (bandJmid 0.0006811 0.002757 144.3 583.6)
      + bandG 0.002757 0.01115 35.69 144.3 (bandJmid 0.002757 0.01115 35.69 144.3)
      + bandG 0.01115 0.04509 8.838 35.69 (bandJmid 0.01115 0.04509 8.838 35.69)
      + bandG 0.04509 0.1837 2.221 8.838 (bandJmid 0.04509 0.1837 2.221 8.838)
      + bandG 0.1837 1 1 2.221 (bandJtop 0.1837 1 1 2.221)
      + bandG (1/136108124) 0.00000002198 15190000 (50000000000/1099) (bandJmid (1/136108124) 0.00000002198 15190000 (50000000000/1099))
      + bandG (1/408113292) (1/136108124) (50000000000/1099) 136108124 (bandJmid (1/408113292) (1/136108124) (50000000000/1099) 136108124)
      + bandG (1/1229271411) (1/408113292) 136108124 408113292 (bandJmid (1/1229271411) (1/408113292) 136108124 408113292)
      + bandG (1/3933600818) (1/1229271411) 408113292 1229271411 (bandJmid (1/3933600818) (1/1229271411) 408113292 1229271411)
      + bandG (1/13653927552) (1/3933600818) 1229271411 3933600818 (bandJmid (1/13653927552) (1/3933600818) 1229271411 3933600818)
      + bandG (1/54614964500) (1/13653927552) 3933600818 13653927552 (bandJmid (1/54614964500) (1/13653927552) 3933600818 13653927552)
      + bandG (1/319928336053) (1/54614964500) 13653927552 54614964500 (bandJmid (1/319928336053) (1/54614964500) 13653927552 54614964500)
      + bandG (1/3333333333333) (1/319928336053) 54614964500 319928336053 (bandJmid (1/3333333333333) (1/319928336053) 54614964500 319928336053) := by
    simp [Fin.sum_univ_succ, bandGval]
    ring
  rw [h]
  unfold C20
  ring

/-- Membership in the window `(lo√n, hi√n]`, by squared comparisons. -/
def inWin (lo hi : ℚ) (n p : ℕ) : Prop :=
  lo ^ 2 * n < (p : ℚ) ^ 2 ∧ ((p : ℚ)) ^ 2 ≤ hi ^ 2 * n

instance (lo hi : ℚ) (n p : ℕ) : Decidable (inWin lo hi n p) := by
  unfold inWin; infer_instance

/-- The primes of band `i` at level `n`. -/
def bandSet (i : Fin 20) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun p => p.Prime ∧
    (inWin (bandQ i).1 (bandQ i).2.1 n p ∨ inWin (bandQ i).2.2.1 (bandQ i).2.2.2 n p)

lemma bandSet_prime {i : Fin 20} {n p : ℕ} (h : p ∈ bandSet i n) : p.Prime :=
  (Finset.mem_filter.1 h).2.1

/-- All window endpoints are positive. -/
lemma windowPos : ∀ i : Fin 20, 0 < (bandQ i).1 ∧ 0 < (bandQ i).2.1 ∧
    0 < (bandQ i).2.2.1 ∧ 0 < (bandQ i).2.2.2 := by
  intro i
  fin_cases i <;> refine ⟨by norm_num [bandQ], by norm_num [bandQ],
    by norm_num [bandQ], by norm_num [bandQ]⟩

/-- Pairwise separation of the windows of distinct bands. -/
lemma windowSep : ∀ i j : Fin 20, i = j ∨
    (((bandQ i).2.1 ≤ (bandQ j).1 ∨ (bandQ j).2.1 ≤ (bandQ i).1) ∧
     ((bandQ i).2.1 ≤ (bandQ j).2.2.1 ∨ (bandQ j).2.2.2 ≤ (bandQ i).1) ∧
     ((bandQ i).2.2.2 ≤ (bandQ j).1 ∨ (bandQ j).2.1 ≤ (bandQ i).2.2.1) ∧
     ((bandQ i).2.2.2 ≤ (bandQ j).2.2.1 ∨ (bandQ j).2.2.2 ≤ (bandQ i).2.2.1)) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first
    | (left; rfl)
    | (right; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [bandQ])

/-- Two windows separated at the endpoint level cannot share a member. -/
lemma not_inWin_both {lo hi lo' hi' : ℚ} (hhi : 0 ≤ hi) (hhi' : 0 ≤ hi')
    (hsep : hi ≤ lo' ∨ hi' ≤ lo) {n p : ℕ}
    (h1 : inWin lo hi n p) (h2 : inWin lo' hi' n p) : False := by
  obtain ⟨h1l, h1r⟩ := h1
  obtain ⟨h2l, h2r⟩ := h2
  have hn : (0 : ℚ) ≤ (n : ℚ) := by positivity
  rcases hsep with h | h
  · have hsq : hi ^ 2 * n ≤ lo' ^ 2 * n := by
      have h2 : hi ^ 2 ≤ lo' ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h2 hn
    linarith
  · have hsq : hi' ^ 2 * n ≤ lo ^ 2 * n := by
      have h2 : hi' ^ 2 ≤ lo ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h2 hn
    linarith

/-- The 20 band prime sets are pairwise disjoint, for every `n`. -/
lemma bandSet_disjoint {i j : Fin 20} (hij : i ≠ j) (n : ℕ) :
    Disjoint (bandSet i n) (bandSet j n) := by
  rcases windowSep i j with h | hs
  · exact absurd h hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hi := (Finset.mem_filter.1 hpi).2.2
  have hj := (Finset.mem_filter.1 hpj).2.2
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hs
  have Pi := windowPos i
  have Pj := windowPos j
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact not_inWin_both Pi.2.1.le Pj.2.1.le hs1 hi hj
  · exact not_inWin_both Pi.2.1.le Pj.2.2.2.le hs2 hi hj
  · exact not_inWin_both Pi.2.2.2.le Pj.2.1.le hs3 hi hj
  · exact not_inWin_both Pi.2.2.2.le Pj.2.2.2.le hs4 hi hj

/-- All band density constants are positive. -/
lemma bandW_pos : ∀ i : Fin 20, 0 < bandW i := by
  intro i
  fin_cases i <;> norm_num [bandW]

/-- The generic identity `g·2w² = ρ·(w·√w)` for a band. -/
lemma bandG_identity_generic (a b c d J : ℝ) (h : 0 < (b - a) + (d - c)) :
    bandG a b c d J * (2 * (2 * ((b - a) + (d - c))) ^ 2) =
      (4 * (b - a) ^ 2 + 8 * J) *
        ((2 * ((b - a) + (d - c))) * Real.sqrt (2 * ((b - a) + (d - c)))) := by
  unfold bandG
  set P := b - a with hP
  set D := d - c with hD
  set t := Real.sqrt (P + D) with ht
  have htpos : 0 < t := Real.sqrt_pos.2 h
  have hsq : t * t = P + D := Real.mul_self_sqrt h.le
  have h2 : Real.sqrt (2 * (P + D)) = Real.sqrt 2 * t := by
    rw [ht]
    exact Real.sqrt_mul (by norm_num) _
  rw [h2, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (ne_of_gt htpos)]
  first
  | linear_combination (-(8 * Real.sqrt 2 * (P ^ 2 + 2 * J) * (P + D))) * hsq
  | linear_combination (8 * Real.sqrt 2 * (P ^ 2 + 2 * J) * (P + D)) * hsq
  | linear_combination (-(2 * Real.sqrt 2 * (4 * P ^ 2 + 8 * J) * (P + D))) * hsq
  | linear_combination (2 * Real.sqrt 2 * (4 * P ^ 2 + 8 * J) * (P + D)) * hsq

/-- The identity instantiated at every band. -/
lemma bandG_identity : ∀ i : Fin 20,
    bandGval i * (2 * (bandW i) ^ 2) =
      bandRho i * (bandW i * Real.sqrt (bandW i)) := by
  intro i
  fin_cases i
  · exact bandG_identity_generic 0.00000002198 0.0000001183 3076000 15190000 (bandJmid 0.00000002198 0.0000001183 3076000 15190000) (by norm_num)
  · exact bandG_identity_generic 0.0000001183 0.0000005521 689800 3076000 (bandJmid 0.0000001183 0.0000005521 689800 3076000) (by norm_num)
  · exact bandG_identity_generic 0.0000005521 0.000002395 162600 689800 (bandJmid 0.0000005521 0.000002395 162600 689800) (by norm_num)
  · exact bandG_identity_generic 0.000002395 0.00001002 39290 162600 (bandJmid 0.000002395 0.00001002 39290 162600) (by norm_num)
  · exact bandG_identity_generic 0.00001002 0.0000412 9609 39290 (bandJmid 0.00001002 0.0000412 9609 39290) (by norm_num)
  · exact bandG_identity_generic 0.0000412 0.0001679 2365 9609 (bandJmid 0.0000412 0.0001679 2365 9609) (by norm_num)
  · exact bandG_identity_generic 0.0001679 0.0006811 583.6 2365 (bandJmid 0.0001679 0.0006811 583.6 2365) (by norm_num)
  · exact bandG_identity_generic 0.0006811 0.002757 144.3 583.6 (bandJmid 0.0006811 0.002757 144.3 583.6) (by norm_num)
  · exact bandG_identity_generic 0.002757 0.01115 35.69 144.3 (bandJmid 0.002757 0.01115 35.69 144.3) (by norm_num)
  · exact bandG_identity_generic 0.01115 0.04509 8.838 35.69 (bandJmid 0.01115 0.04509 8.838 35.69) (by norm_num)
  · exact bandG_identity_generic 0.04509 0.1837 2.221 8.838 (bandJmid 0.04509 0.1837 2.221 8.838) (by norm_num)
  · exact bandG_identity_generic 0.1837 1 1 2.221 (bandJtop 0.1837 1 1 2.221) (by norm_num)
  · exact bandG_identity_generic (1/136108124) 0.00000002198 15190000 (50000000000/1099) (bandJmid (1/136108124) 0.00000002198 15190000 (50000000000/1099)) (by norm_num)
  · exact bandG_identity_generic (1/408113292) (1/136108124) (50000000000/1099) 136108124 (bandJmid (1/408113292) (1/136108124) (50000000000/1099) 136108124) (by norm_num)
  · exact bandG_identity_generic (1/1229271411) (1/408113292) 136108124 408113292 (bandJmid (1/1229271411) (1/408113292) 136108124 408113292) (by norm_num)
  · exact bandG_identity_generic (1/3933600818) (1/1229271411) 408113292 1229271411 (bandJmid (1/3933600818) (1/1229271411) 408113292 1229271411) (by norm_num)
  · exact bandG_identity_generic (1/13653927552) (1/3933600818) 1229271411 3933600818 (bandJmid (1/13653927552) (1/3933600818) 1229271411 3933600818) (by norm_num)
  · exact bandG_identity_generic (1/54614964500) (1/13653927552) 3933600818 13653927552 (bandJmid (1/54614964500) (1/13653927552) 3933600818 13653927552) (by norm_num)
  · exact bandG_identity_generic (1/319928336053) (1/54614964500) 13653927552 54614964500 (bandJmid (1/319928336053) (1/54614964500) 13653927552 54614964500) (by norm_num)
  · exact bandG_identity_generic (1/3333333333333) (1/319928336053) 54614964500 319928336053 (bandJmid (1/3333333333333) (1/319928336053) 54614964500 319928336053) (by norm_num)

end Bands

end Erdos425

/-! ### From `Erdos425/Pieces.lean` -/

/-
# From counting hypotheses to the final 3.499 lower bound

This file completes the conditional chain.  The **only** analytic inputs
are three explicitly named counting hypotheses (consequences of the prime
number theorem; deliberately *not* proven here):

* `WindowPrimeCount` — each of the 20 explicit band windows contains
  `(wᵢ ± δ)·Y n` primes, where `Y n = √n / log n`;
* `WindowPairCount` — the ordered hyperbola-allowed pairs (`p·q ≤ n`) of
  each band number at least `(ρᵢ − δ)·(Y n)²`;
* `ShortIntervalPrimes` — intervals `[(1−δ)x, x]` contain a prime for all
  large `x`.

Everything else is Lean-proven (no axioms, no `sorry`): the polarity
graphs `ER_q` are padded to the exact window size, embedded by the
averaging lemma (`piece_of_abstract_graph`), all ε / √ / rounding
arithmetic is carried out below, the pieces are glued, and the chain ends
at

  `erdosF_lower_3499_final :
     WindowPrimeCount → WindowPairCount → ShortIntervalPrimes →
     ∀ c < 3.499, ∀ᶠ n, π(n) + c·n^{3/4}/(log n)^{3/2} ≤ F(n)` .
-/

namespace Erdos425

open Filter Bands

set_option maxHeartbeats 4000000

/-! ## The normalized scale `Y n = √n / log n` -/

/-- `Y n = √n / log n`, so that `scale n = Y n · √(Y n)`. -/
noncomputable def Y (n : ℕ) : ℝ := Real.sqrt n / Real.log n

lemma Y_nonneg (n : ℕ) : 0 ≤ Y n :=
  div_nonneg (Real.sqrt_nonneg _) (log_nat_nonneg n)

lemma scale_eq {n : ℕ} (hn : 2 ≤ n) : scale n = Y n * Real.sqrt (Y n) := by
  have hn0 : (0 : ℝ) < n := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  unfold scale Y
  rw [Real.sqrt_div (Real.sqrt_nonneg _) (Real.log n), div_mul_div_comm]
  congr 1
  · -- √n · √√n = n^{3/4}
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    norm_num
  · -- log n · √(log n) = (log n)^{3/2}
    simp only [Real.sqrt_eq_rpow]
    nth_rewrite 2 [← Real.rpow_one (Real.log n)]
    rw [← Real.rpow_add hL]
    norm_num

lemma tendsto_Y_atTop : Tendsto Y atTop atTop := by
  have hbound := (isLittleO_log_rpow_atTop
    (show (0:ℝ) < 1/4 by norm_num)).def one_pos
  have hY : ∀ᶠ x : ℝ in atTop, x ^ ((1:ℝ)/4) ≤ Real.sqrt x / Real.log x := by
    filter_upwards [hbound, eventually_ge_atTop (3:ℝ)] with x hx hx3
    have hL : 0 < Real.log x := Real.log_pos (by linarith)
    have hx0 : (0:ℝ) ≤ x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.log_nonneg (by linarith)),
      abs_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
    rw [le_div_iff₀ hL]
    calc x ^ ((1:ℝ)/4) * Real.log x
        ≤ x ^ ((1:ℝ)/4) * x ^ ((1:ℝ)/4) :=
          mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hx0 _)
      _ = x ^ ((1:ℝ)/2) := by
          rw [← Real.rpow_add (by linarith : (0:ℝ) < x)]
          norm_num
      _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  have h1 : Tendsto (fun x : ℝ => x ^ ((1:ℝ)/4)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h2 : Tendsto (fun x : ℝ => Real.sqrt x / Real.log x) atTop atTop :=
    tendsto_atTop_mono' atTop hY h1
  exact h2.comp tendsto_natCast_atTop_atTop

/-! ## The analytic hypotheses (the only assumed inputs) -/

/-- **Window prime counting** (PNT in the band windows): for every
tolerance δ and all large `n`, band `i`'s window set contains between
`(wᵢ−δ)·Y n` and `(wᵢ+δ)·Y n` primes. -/
def WindowPrimeCount : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ i : Fin 20,
    (bandW i - δ) * Y n ≤ ((bandSet i n).card : ℝ) ∧
    ((bandSet i n).card : ℝ) ≤ (bandW i + δ) * Y n

/-- **Window pair counting** (PNT + partial summation along the
hyperbola): the ordered pairs of distinct primes of band `i` with product
≤ `n` number at least `(ρᵢ−δ)·(Y n)²`. -/
def WindowPairCount : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ i : Fin 20,
    (bandRho i - δ) * (Y n) ^ 2 ≤
      (allowedPairCount (bandSet i n) (fun p q => p * q ≤ n) : ℝ)

/-- **Primes in short intervals** (a PNT consequence): for every δ there
is a prime in `[(1−δ)x, x]` for all large real `x`. -/
def ShortIntervalPrimes : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∃ p : ℕ, p.Prime ∧ (1 - δ) * x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x

/-! ## Choice of the tolerance δ (continuity at δ = 0) -/

private lemma exists_good_delta {w ρ g ε : ℝ} (hw : 0 < w)
    (hid : g * (2 * w ^ 2) = ρ * (w * Real.sqrt w)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < w ∧
      (g - ε) * (2 * (w + δ) ^ 2) ≤
        (1 - δ) ^ 3 * (ρ - δ) * ((w - δ) * Real.sqrt (w - δ)) := by
  set f : ℝ → ℝ := fun δ =>
    (1 - δ) ^ 3 * (ρ - δ) * ((w - δ) * Real.sqrt (w - δ)) -
      (g - ε) * (2 * (w + δ) ^ 2) with hf
  have hcont : ContinuousAt f 0 := by
    have hc : Continuous f := by
      apply Continuous.sub
      · exact (((continuous_const.sub continuous_id).pow 3).mul
          (continuous_const.sub continuous_id)).mul
          ((continuous_const.sub continuous_id).mul
            (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
      · exact continuous_const.mul
          (continuous_const.mul ((continuous_const.add continuous_id).pow 2))
    exact hc.continuousAt
  have hf0 : 0 < f 0 := by
    have he : f 0 = ρ * (w * Real.sqrt w) - (g - ε) * (2 * w ^ 2) := by
      simp [hf]
    rw [he, ← hid]
    have h2 : g * (2 * w ^ 2) - (g - ε) * (2 * w ^ 2) = 2 * ε * w ^ 2 := by ring
    rw [h2]
    positivity
  have hpos : ∀ᶠ δ in nhds (0:ℝ), 0 < f δ :=
    hcont.eventually (eventually_gt_nhds hf0)
  have hsmall : ∀ᶠ δ in nhds (0:ℝ), δ < min 1 w :=
    eventually_lt_nhds (by positivity)
  have hall : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < f δ ∧ δ < min 1 w :=
    (hpos.and hsmall).filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), δ ∈ Set.Ioi (0:ℝ) :=
    eventually_mem_nhdsWithin
  obtain ⟨δ, ⟨hfδ, hδm⟩, hδ0⟩ := (hall.and hmem).exists
  refine ⟨δ, hδ0, lt_of_lt_of_le hδm (min_le_left _ _),
    lt_of_lt_of_le hδm (min_le_right _ _), ?_⟩
  have hfd : 0 < (1 - δ) ^ 3 * (ρ - δ) * ((w - δ) * Real.sqrt (w - δ)) -
      (g - ε) * (2 * (w + δ) ^ 2) := hfδ
  linarith

/-! ## Padding the polarity graph with isolated vertices -/

section Padding

variable {V₀ : Type} [Fintype V₀] [DecidableEq V₀]

/-- Pad a graph with `k` isolated vertices. -/
def padded (R : V₀ → V₀ → Prop) (k : ℕ) : V₀ ⊕ Fin k → V₀ ⊕ Fin k → Prop :=
  fun x y => match x, y with
  | Sum.inl a, Sum.inl b => R a b
  | _, _ => False

instance (R : V₀ → V₀ → Prop) [DecidableRel R] (k : ℕ) :
    DecidableRel (padded R k) := fun x y =>
  match x, y with
  | Sum.inl a, Sum.inl b => inferInstanceAs (Decidable (R a b))
  | Sum.inl _, Sum.inr _ => inferInstanceAs (Decidable False)
  | Sum.inr _, Sum.inl _ => inferInstanceAs (Decidable False)
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable False)

lemma padded_count (R : V₀ → V₀ → Prop) [DecidableRel R] (k : ℕ) :
    orderedEdgeCount R ≤ orderedEdgeCount (padded R k) := by
  unfold orderedEdgeCount
  apply Finset.card_le_card_of_injOn (fun ij => (Sum.inl ij.1, Sum.inl ij.2))
  · intro ij hij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      at hij ⊢
    exact hij
  · intro ij _ ij' _ h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2

end Padding

/-- A dense C₄-free graph on **exactly** `M` vertices: the polarity graph
`ER_q` padded with isolated vertices. -/
lemma exists_padded_graph (q M : ℕ) [Fact q.Prime] (h : q ^ 2 + q + 1 ≤ M) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (R : V → V → Prop)
      (_ : DecidableRel R),
      (∀ i j, R i j → R j i) ∧ (∀ i, ¬ R i i) ∧
      (∀ w x y z : V, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
        R w x → R x y → R y z → R z w → False) ∧
      Fintype.card V = M ∧
      q * (q ^ 2 + q + 1) ≤ orderedEdgeCount R := by
  classical
  refine ⟨Polarity.Pt q ⊕ Fin (M - (q ^ 2 + q + 1)), inferInstance, inferInstance,
    padded (Polarity.ER q) _, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a | a) (b | b) hr
    · exact Polarity.ER_symm q hr
    · exact hr.elim
    · exact hr.elim
    · exact hr.elim
  · rintro (a | a) hr
    · exact Polarity.ER_loopless q a hr
    · exact hr
  · rintro (w | w) (x | x) (y | y) (z | z) hwx hwy hwz hxy hxz hyz h1 h2 h3 h4 <;>
      first
      | exact h1.elim
      | exact h2.elim
      | exact h3.elim
      | exact h4.elim
      | exact Polarity.ER_c4free q _ _ _ _
          (fun h => hwx (congrArg Sum.inl h)) (fun h => hwy (congrArg Sum.inl h))
          (fun h => hwz (congrArg Sum.inl h)) (fun h => hxy (congrArg Sum.inl h))
          (fun h => hxz (congrArg Sum.inl h)) (fun h => hyz (congrArg Sum.inl h))
          h1 h2 h3 h4
  · rw [Fintype.card_sum, Polarity.card_Pt, Fintype.card_fin]
    omega
  · exact le_trans (Polarity.edge_count q) (padded_count _ _)

/-- A band with no edges (used when the target is non-positive). -/
def emptyBand : BandFamily Unit where
  Adj _ _ _ := False
  symm _ _ _ h := h
  loopless _ _ h := h
  prime_of_adj _ _ _ h := h.elim
  c4free _ _ _ _ _ _ _ _ _ _ _ h _ _ _ := h

/-! ## The per-band piece -/

/-- **Per-band construction**: from the three counting inputs, every band
eventually carries a piece whose edge-product count reaches
`(g − ε)·scale n`.  All ε / √ / rounding arithmetic happens here. -/
lemma band_piece_eventually
    (A : ℕ → Finset ℕ) (hAprime : ∀ n p, p ∈ A n → p.Prime)
    (w ρ g : ℝ) (hw : 0 < w)
    (hid : g * (2 * w ^ 2) = ρ * (w * Real.sqrt w))
    (Hq : ShortIntervalPrimes)
    (HM : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (w - δ) * Y n ≤ ((A n).card : ℝ) ∧ ((A n).card : ℝ) ≤ (w + δ) * Y n)
    (Ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (ρ - δ) * (Y n) ^ 2 ≤ (allowedPairCount (A n) (fun p q => p * q ≤ n) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (b : BandFamily Unit) (E : Finset ℕ),
      (∀ p, b.InSupport () p → p ∈ A n) ∧
      (∀ m ∈ E, m ∈ b.edgeProducts ∧ m ∈ Finset.Icc 1 n) ∧
      (g - ε) * scale n ≤ (E.card : ℝ) := by
  classical
  rcases le_or_gt g ε with hge | hge
  · -- trivial: the target is non-positive
    refine Eventually.of_forall fun n => ⟨emptyBand, ∅, ?_, ?_, ?_⟩
    · rintro p ⟨q, h⟩
      exact h.elim
    · intro m hm
      exact absurd hm (Finset.notMem_empty m)
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (scale_nonneg n)
  -- main case: g − ε > 0
  obtain ⟨δ, hδ0, hδ1, hδw, hδcond⟩ :=
    exists_good_delta hw hid (show 0 < ε/2 by linarith)
  obtain ⟨x₀, hx₀⟩ := Hq δ hδ0
  set x₁ : ℝ := max x₀ 0 with hx₁def
  have hwδ : 0 < w - δ := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  -- ρ − δ is forced positive by the δ-condition
  have hρδ : 0 < ρ - δ := by
    by_contra hcon
    push Not at hcon
    have hL : 0 < (g - ε / 2) * (2 * (w + δ) ^ 2) := by
      have hg2 : 0 < g - ε / 2 := by linarith
      positivity
    nlinarith [hδcond,
      mul_nonneg (pow_nonneg h1δ.le 3)
        (mul_nonneg hwδ.le (Real.sqrt_nonneg (w - δ))), hcon]
  have hρ : 0 < ρ := by linarith
  -- eventual numeric conditions
  have c9 : ∀ᶠ n : ℕ in atTop, (9:ℝ) ≤ (w - δ) * Y n := by
    filter_upwards [tendsto_Y_atTop.eventually_ge_atTop (9 / (w - δ))] with n h
    rw [div_le_iff₀ hwδ] at h
    linarith
  have cx : ∀ᶠ n : ℕ in atTop, (x₁ + 1) ^ 2 ≤ (w - δ) * Y n := by
    filter_upwards [tendsto_Y_atTop.eventually_ge_atTop ((x₁ + 1) ^ 2 / (w - δ))]
      with n h
    rw [div_le_iff₀ hwδ] at h
    linarith
  have c3 : ∀ᶠ n : ℕ in atTop, 3 * ρ ≤ ε / 2 * w * Real.sqrt (Y n) := by
    filter_upwards [tendsto_Y_atTop.eventually_ge_atTop ((3 * ρ / (ε / 2 * w)) ^ 2)]
      with n h
    have hq0 : (0:ℝ) ≤ 3 * ρ / (ε / 2 * w) := by positivity
    have hs : 3 * ρ / (ε / 2 * w) ≤ Real.sqrt (Y n) :=
      (Real.le_sqrt hq0 (Y_nonneg n)).2 h
    have hpos : (0:ℝ) < ε / 2 * w := by positivity
    calc 3 * ρ = 3 * ρ / (ε / 2 * w) * (ε / 2 * w) := by field_simp
      _ ≤ Real.sqrt (Y n) * (ε / 2 * w) :=
          mul_le_mul_of_nonneg_right hs hpos.le
      _ = ε / 2 * w * Real.sqrt (Y n) := by ring
  have c1 : ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ Y n :=
    tendsto_Y_atTop.eventually_ge_atTop 1
  filter_upwards [HM δ hδ0, Ha δ hδ0, c9, cx, c3, c1, eventually_ge_atTop 2]
    with n hM ha h9 hxc h3ρ hY1 hn2
  obtain ⟨hMlo, hMhi⟩ := hM
  set M : ℕ := (A n).card with hMdef
  have hMr9 : (9:ℝ) ≤ (M:ℝ) := le_trans h9 hMlo
  have hMr0 : (0:ℝ) ≤ (M:ℝ) := by linarith
  have hss : Real.sqrt M * Real.sqrt M = (M:ℝ) := Real.mul_self_sqrt hMr0
  have hs3 : (3:ℝ) ≤ Real.sqrt M := by
    have h1 : Real.sqrt 9 ≤ Real.sqrt M := Real.sqrt_le_sqrt hMr9
    rwa [show (9:ℝ) = 3^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)] at h1
  -- the prime q from the gap hypothesis at x := √M − 1
  have hx1s : x₀ ≤ Real.sqrt M - 1 := by
    have h2 : Real.sqrt ((x₁ + 1)^2) ≤ Real.sqrt M :=
      Real.sqrt_le_sqrt (le_trans hxc hMlo)
    rw [Real.sqrt_sq (by positivity : (0:ℝ) ≤ x₁ + 1)] at h2
    have : x₀ ≤ x₁ := le_max_left _ _
    linarith
  obtain ⟨q, hqprime, hq1, hq2⟩ := hx₀ (Real.sqrt M - 1) hx1s
  haveI : Fact q.Prime := ⟨hqprime⟩
  -- q² + q + 1 ≤ M
  have hqM : q ^ 2 + q + 1 ≤ M := by
    have h1 : ((q:ℝ) + 1) ^ 2 ≤ (M:ℝ) := by nlinarith [hq2, hss, hs3]
    have h2 : ((q^2 + 2*q + 1 : ℕ) : ℝ) ≤ (M:ℝ) := by push_cast; nlinarith [h1]
    have h3 : q^2 + 2*q + 1 ≤ M := by exact_mod_cast h2
    omega
  -- the padded graph and the embedded piece
  obtain ⟨V, hV1, hV2, R, hV3, hsymm, hloop, hc4, hcard, hcount⟩ :=
    exists_padded_graph q M hqM
  obtain ⟨b, E, hsup, hEm, hpiece⟩ :=
    piece_of_abstract_graph n R hsymm hloop hc4 (A n)
      (fun p hp => hAprime n p hp) (by rw [hcard])
  refine ⟨b, E, hsup, hEm, ?_⟩
  -- ===== the numeric chain =====
  have hY0 : (0:ℝ) ≤ Y n := Y_nonneg n
  have hYsq : Real.sqrt (Y n) * Real.sqrt (Y n) = Y n := Real.mul_self_sqrt hY0
  have hYpos : (0:ℝ) < Y n := by linarith
  have hEc0 : (0:ℝ) ≤ (E.card : ℝ) := by positivity
  have haC0 : (0:ℝ) ≤ (allowedPairCount (A n) (fun p q => p * q ≤ n) : ℝ) := by
    positivity
  -- the piece inequality, cast to ℝ
  have hMM : M ≤ M * M := Nat.le_mul_of_pos_left M (by omega)
  have hF6 : (orderedEdgeCount R : ℝ) *
      (allowedPairCount (A n) (fun p q => p * q ≤ n) : ℝ) ≤
      2 * (E.card : ℝ) * ((M:ℝ) * (M:ℝ) - (M:ℝ)) := by
    have h2 : ((orderedEdgeCount R * allowedPairCount (A n)
        (fun p q => p * q ≤ n) : ℕ) : ℝ) ≤
        ((2 * E.card * (M * M - M) : ℕ) : ℝ) := Nat.cast_le.2 hpiece
    push_cast [Nat.cast_sub hMM] at h2
    linarith [h2]
  -- q³ ≤ ordered edge count
  have hF7 : (q:ℝ)^3 ≤ (orderedEdgeCount R : ℝ) := by
    have h1 : q^3 ≤ q * (q^2 + q + 1) := by nlinarith [Nat.zero_le q]
    exact_mod_cast le_trans h1 hcount
  -- D-chain
  have hq0 : (0:ℝ) ≤ (1 - δ) * (Real.sqrt M - 1) := by
    have hs1 : (0:ℝ) ≤ Real.sqrt M - 1 := by linarith
    positivity
  have hD2 : ((1 - δ) * (Real.sqrt M - 1))^3 ≤ (q:ℝ)^3 :=
    pow_le_pow_left₀ hq0 hq1 3
  have hD3 : (M:ℝ) * Real.sqrt M - 3 * (M:ℝ) ≤ (Real.sqrt M - 1)^3 := by
    nlinarith [hs3, hss]
  have hMs3 : (0:ℝ) ≤ (M:ℝ) * Real.sqrt M - 3 * (M:ℝ) := by
    nlinarith [hs3, hMr0]
  have hD5 : (1 - δ)^3 * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ)) ≤ (q:ℝ)^3 := by
    calc (1 - δ)^3 * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ))
        ≤ (1 - δ)^3 * (Real.sqrt M - 1)^3 :=
          mul_le_mul_of_nonneg_left hD3 (by positivity)
      _ = ((1 - δ) * (Real.sqrt M - 1))^3 := by ring
      _ ≤ (q:ℝ)^3 := hD2
  have hD7 : ((1 - δ)^3 * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ))) *
      ((ρ - δ) * (Y n)^2) ≤
      (orderedEdgeCount R : ℝ) *
        (allowedPairCount (A n) (fun p q => p * q ≤ n) : ℝ) := by
    apply mul_le_mul (le_trans hD5 hF7) ha (by positivity) (by positivity)
  have hD8 : 2 * (E.card : ℝ) * ((M:ℝ) * (M:ℝ) - (M:ℝ)) ≤
      (2 * (E.card : ℝ) * (w + δ)^2) * (Y n)^2 := by
    have h1 : (M:ℝ) * (M:ℝ) ≤ ((w + δ) * Y n)^2 := by
      have := mul_self_le_mul_self hMr0 hMhi
      nlinarith [this]
    calc 2 * (E.card : ℝ) * ((M:ℝ) * (M:ℝ) - (M:ℝ))
        ≤ 2 * (E.card : ℝ) * ((w + δ) * Y n)^2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = (2 * (E.card : ℝ) * (w + δ)^2) * (Y n)^2 := by ring
  have hD9 : ((1 - δ)^3 * (ρ - δ) * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ))) * (Y n)^2 ≤
      (2 * (E.card : ℝ) * (w + δ)^2) * (Y n)^2 := by
    calc ((1 - δ)^3 * (ρ - δ) * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ))) * (Y n)^2
        = ((1 - δ)^3 * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ))) * ((ρ - δ) * (Y n)^2) := by
          ring
      _ ≤ (orderedEdgeCount R : ℝ) *
            (allowedPairCount (A n) (fun p q => p * q ≤ n) : ℝ) := hD7
      _ ≤ 2 * (E.card : ℝ) * ((M:ℝ) * (M:ℝ) - (M:ℝ)) := hF6
      _ ≤ (2 * (E.card : ℝ) * (w + δ)^2) * (Y n)^2 := hD8
  have hD10 : (1 - δ)^3 * (ρ - δ) * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ)) ≤
      2 * (E.card : ℝ) * (w + δ)^2 :=
    le_of_mul_le_mul_right hD9 (by positivity)
  -- lower bound M·√M, upper bound 3M
  have hD11 : (w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n)) ≤
      (M:ℝ) * Real.sqrt M := by
    have hts : Real.sqrt ((w - δ) * Y n) ≤ Real.sqrt M := Real.sqrt_le_sqrt hMlo
    have h1 : ((w - δ) * Y n) * Real.sqrt ((w - δ) * Y n) ≤ (M:ℝ) * Real.sqrt M :=
      mul_le_mul hMlo hts (Real.sqrt_nonneg _) hMr0
    have h2 : Real.sqrt ((w - δ) * Y n) = Real.sqrt (w - δ) * Real.sqrt (Y n) :=
      Real.sqrt_mul hwδ.le _
    calc (w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n))
        = ((w - δ) * Y n) * (Real.sqrt (w - δ) * Real.sqrt (Y n)) := by ring
      _ = ((w - δ) * Y n) * Real.sqrt ((w - δ) * Y n) := by rw [h2]
      _ ≤ (M:ℝ) * Real.sqrt M := h1
  have hD13 : (w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n)) -
      3 * ((w + δ) * Y n) ≤ (M:ℝ) * Real.sqrt M - 3 * (M:ℝ) := by
    have h1 : 3 * (M:ℝ) ≤ 3 * ((w + δ) * Y n) := by linarith
    linarith [hD11]
  have hD14 : (1 - δ)^3 * (ρ - δ) *
      ((w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n)) - 3 * ((w + δ) * Y n))
      ≤ 2 * (E.card : ℝ) * (w + δ)^2 := by
    calc (1 - δ)^3 * (ρ - δ) *
          ((w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n)) - 3 * ((w + δ) * Y n))
        ≤ (1 - δ)^3 * (ρ - δ) * ((M:ℝ) * Real.sqrt M - 3 * (M:ℝ)) :=
          mul_le_mul_of_nonneg_left hD13 (by positivity)
      _ ≤ 2 * (E.card : ℝ) * (w + δ)^2 := hD10
  -- distribute and absorb the lower-order term
  have hD16 : (g - ε/2) * (2 * (w + δ)^2) * (Y n * Real.sqrt (Y n)) ≤
      (1 - δ)^3 * (ρ - δ) * ((w - δ) * Real.sqrt (w - δ)) *
        (Y n * Real.sqrt (Y n)) :=
    mul_le_mul_of_nonneg_right hδcond (by positivity)
  have hD17 : (1 - δ)^3 * (ρ - δ) * (3 * ((w + δ) * Y n)) ≤
      ε/2 * (w + δ)^2 * (Y n * Real.sqrt (Y n)) := by
    have e1 : (1 - δ)^3 * (ρ - δ) ≤ ρ := by
      have hcube : (1 - δ)^3 ≤ 1 := by
        calc (1 - δ)^3 ≤ 1^3 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 3
          _ = 1 := one_pow 3
      nlinarith [hcube, hρδ, hδ0]
    have e2 : (1 - δ)^3 * (ρ - δ) * (3 * ((w + δ) * Y n)) ≤
        3 * ρ * ((w + δ) * Y n) := by
      have := mul_le_mul_of_nonneg_right e1
        (show (0:ℝ) ≤ 3 * ((w + δ) * Y n) by positivity)
      nlinarith [this]
    have e5 : 3 * ρ * ((w + δ) * Y n) ≤
        (ε/2 * w * Real.sqrt (Y n)) * ((w + δ) * Y n) :=
      mul_le_mul_of_nonneg_right h3ρ (by positivity)
    have e6 : (ε/2 * w * Real.sqrt (Y n)) * ((w + δ) * Y n) ≤
        ε/2 * (w + δ)^2 * (Y n * Real.sqrt (Y n)) := by
      have hwd : w ≤ w + δ := by linarith
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwd (show (0:ℝ) ≤ ε/2 by linarith))
          (Real.sqrt_nonneg (Y n)))
        (show (0:ℝ) ≤ (w + δ) * Y n by positivity)
      nlinarith [this]
    linarith
  have hD18 : 2 * (g - ε) * (w + δ)^2 * (Y n * Real.sqrt (Y n)) ≤
      2 * (E.card : ℝ) * (w + δ)^2 := by
    have expand : (1 - δ)^3 * (ρ - δ) *
        ((w - δ) * Real.sqrt (w - δ) * (Y n * Real.sqrt (Y n)) - 3 * ((w + δ) * Y n))
        = (1 - δ)^3 * (ρ - δ) * ((w - δ) * Real.sqrt (w - δ)) *
            (Y n * Real.sqrt (Y n))
          - (1 - δ)^3 * (ρ - δ) * (3 * ((w + δ) * Y n)) := by ring
    have key := hD14
    rw [expand] at key
    have combine : (g - ε/2) * (2 * (w + δ)^2) * (Y n * Real.sqrt (Y n)) -
        ε/2 * (w + δ)^2 * (Y n * Real.sqrt (Y n)) ≤
        2 * (E.card : ℝ) * (w + δ)^2 := by linarith [hD16, hD17]
    have alg : 2 * (g - ε) * (w + δ)^2 * (Y n * Real.sqrt (Y n)) ≤
        (g - ε/2) * (2 * (w + δ)^2) * (Y n * Real.sqrt (Y n)) -
          ε/2 * (w + δ)^2 * (Y n * Real.sqrt (Y n)) := by
      have hnn : (0:ℝ) ≤ (w + δ)^2 * (Y n * Real.sqrt (Y n)) := by positivity
      nlinarith [hnn, hε]
    linarith
  -- conclude
  have hfin : (g - ε) * (Y n * Real.sqrt (Y n)) ≤ (E.card : ℝ) := by
    have hpos2 : (0:ℝ) < 2 * (w + δ)^2 := by positivity
    have h1 : (2 * (w + δ)^2) * ((g - ε) * (Y n * Real.sqrt (Y n))) ≤
        (2 * (w + δ)^2) * (E.card : ℝ) := by
      calc (2 * (w + δ)^2) * ((g - ε) * (Y n * Real.sqrt (Y n)))
          = 2 * (g - ε) * (w + δ)^2 * (Y n * Real.sqrt (Y n)) := by ring
        _ ≤ 2 * (E.card : ℝ) * (w + δ)^2 := hD18
        _ = (2 * (w + δ)^2) * (E.card : ℝ) := by ring
    exact le_of_mul_le_mul_left h1 hpos2
  rw [scale_eq hn2]
  exact hfin

/-! ## Assembling the 20 pieces -/

/-- **The piece bridge from counting hypotheses**: the three analytic
inputs produce `PieceBridgeAt C20`. -/
theorem pieceBridge_of_counts (Hw : WindowPrimeCount) (Hp : WindowPairCount)
    (Hq : ShortIntervalPrimes) : PieceBridgeAt C20 := by
  intro ε hε
  classical
  -- per-band eventual pieces at target (g_i − ε/20)·scale n
  have hband : ∀ i : Fin 20, ∀ᶠ n : ℕ in atTop,
      ∃ (b : BandFamily Unit) (E : Finset ℕ),
      (∀ p, b.InSupport () p → p ∈ bandSet i n) ∧
      (∀ m ∈ E, m ∈ b.edgeProducts ∧ m ∈ Finset.Icc 1 n) ∧
      (bandGval i - ε/20) * scale n ≤ (E.card : ℝ) := by
    intro i
    exact band_piece_eventually (fun n => bandSet i n)
      (fun n p h => bandSet_prime h)
      (bandW i) (bandRho i) (bandGval i) (bandW_pos i)
      (bandG_identity i) Hq
      (fun δ hδ => (Hw δ hδ).mono fun n h => h i)
      (fun δ hδ => (Hp δ hδ).mono fun n h => h i)
      (by positivity)
  -- support size bound: Σ |S_i| ≤ ε·scale n eventually
  have hsupp : ∀ᶠ n : ℕ in atTop,
      (∑ i : Fin 20, ((bandSet i n).card : ℝ)) ≤ ε * scale n := by
    set W : ℝ := ∑ i : Fin 20, bandW i with hW
    have hthr : ∀ᶠ n : ℕ in atTop, ((W + 20) / ε) ^ 2 ≤ Y n :=
      tendsto_Y_atTop.eventually_ge_atTop _
    filter_upwards [Hw 1 one_pos, hthr, eventually_ge_atTop 2,
      tendsto_Y_atTop.eventually_ge_atTop 0] with n h1 hthr hn2 hY0'
    have hY0 : (0:ℝ) ≤ Y n := Y_nonneg n
    have hsum : (∑ i : Fin 20, ((bandSet i n).card : ℝ)) ≤ (W + 20) * Y n := by
      calc (∑ i : Fin 20, ((bandSet i n).card : ℝ))
          ≤ ∑ i : Fin 20, (bandW i + 1) * Y n :=
            Finset.sum_le_sum fun i _ => (h1 i).2
        _ = (W + 20) * Y n := by
            rw [← Finset.sum_mul]
            congr 1
            rw [Finset.sum_add_distrib, hW]
            simp
    have hWY : (W + 20) ≤ ε * Real.sqrt (Y n) := by
      have hq0 : (0:ℝ) ≤ (W + 20) / ε := by
        have hWpos : (0:ℝ) < W + 20 := by
          have : (0:ℝ) < W := by
            rw [hW]
            exact Finset.sum_pos (fun i _ => bandW_pos i) Finset.univ_nonempty
          linarith
        positivity
      have hs := (Real.le_sqrt hq0 (Y_nonneg n)).2 hthr
      calc W + 20 = (W + 20) / ε * ε := by field_simp
        _ ≤ Real.sqrt (Y n) * ε := mul_le_mul_of_nonneg_right hs hε.le
        _ = ε * Real.sqrt (Y n) := by ring
    calc (∑ i : Fin 20, ((bandSet i n).card : ℝ))
        ≤ (W + 20) * Y n := hsum
      _ ≤ (ε * Real.sqrt (Y n)) * Y n :=
          mul_le_mul_of_nonneg_right hWY hY0
      _ = ε * (Y n * Real.sqrt (Y n)) := by ring
      _ = ε * scale n := by rw [scale_eq hn2]
  filter_upwards [Filter.eventually_all.2 hband, hsupp] with n hn hs
  choose b E hsup hEm hcount using hn
  refine ⟨20, b, fun i => bandSet i n, E, hsup,
    fun i j hij => bandSet_disjoint hij n, fun i m hm => hEm i m hm, hs, ?_⟩
  have h1 : (C20 - ε) * scale n = ∑ i : Fin 20, (bandGval i - ε/20) * scale n := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_bandGval, Finset.sum_const]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1]
  exact Finset.sum_le_sum fun i _ => hcount i

/-! ## The final conditional theorem -/

/-- **Final theorem (conditional on the three counting hypotheses).**
For every `c < 3.499` and all sufficiently large `n`,

  `π(n) + c · n^{3/4} / (log n)^{3/2} ≤ F(n)` . -/
theorem erdosF_lower_3499_final (Hw : WindowPrimeCount) (Hp : WindowPairCount)
    (Hq : ShortIntervalPrimes) {c : ℝ} (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ) :=
  erdosF_lower_3499_of_uniform_pieces (pieceBridge_of_counts Hw Hp Hq) hc

end Erdos425

/-! ### From `Erdos425/PNT.lean` -/

/-
# Deriving the counting hypotheses from the Prime Number Theorem

`Pieces.lean` took three counting statements as hypotheses.  Here we reduce
them to a **single** external input, the prime number theorem itself:

  `PrimeNumberTheorem : π(⌊x⌋) / (x / log x) → 1` .

Assuming only this, this file proves the short-interval prime statement and
the two-sided window prime counts for the 20 bands; `PNTPairs.lean` derives
the pair counts.  No axioms, no `sorry`; `PrimeNumberTheorem` is an
ordinary hypothesis.
-/

namespace Erdos425

open Filter Bands Topology

set_option maxHeartbeats 4000000

/-- **The Prime Number Theorem** (the single assumed analytic input):
`π(⌊x⌋) ∼ x / log x` as `x → ∞`. -/
def PrimeNumberTheorem : Prop :=
  Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
    atTop (𝓝 1)

/-! ## Rational cutoffs and `Nat.sqrt` arithmetic -/

/-- The largest integer `p` with `p² ≤ q²·n`, for a positive rational `q`. -/
def cutoff (q : ℚ) (n : ℕ) : ℕ := Nat.sqrt (q.num.toNat ^ 2 * n) / q.den

lemma num_toNat_eq {q : ℚ} (hq : 0 < q) : (q.num.toNat : ℚ) = q * q.den := by
  have h1 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 hq).le
  have h2 : ((q.num.toNat : ℕ) : ℚ) = ((q.num : ℤ) : ℚ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) h1
  rw [h2]
  have h0 := Rat.num_div_den q
  have hden : ((q.den : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
  exact (div_eq_iff hden).1 h0

lemma cutoff_spec {q : ℚ} (hq : 0 < q) (n p : ℕ) :
    p ≤ cutoff q n ↔ ((p : ℚ)) ^ 2 ≤ q ^ 2 * n := by
  have hden : 0 < q.den := q.den_pos
  have hdenQ : (0:ℚ) < (q.den : ℚ) := by exact_mod_cast hden
  have hnum := num_toNat_eq hq
  unfold cutoff
  rw [Nat.le_div_iff_mul_le hden, Nat.le_sqrt']
  constructor
  · intro h
    have hQ : (((p * q.den) ^ 2 : ℕ) : ℚ) ≤
        ((q.num.toNat ^ 2 * n : ℕ) : ℚ) := Nat.cast_le.2 h
    push_cast at hQ
    rw [hnum] at hQ
    nlinarith [hQ, mul_pos hdenQ hdenQ]
  · intro h
    have hQ : (((p * q.den) ^ 2 : ℕ) : ℚ) ≤
        ((q.num.toNat ^ 2 * n : ℕ) : ℚ) := by
      push_cast
      rw [hnum]
      nlinarith [h, mul_pos hdenQ hdenQ]
    exact_mod_cast hQ

/-- Real bounds for the cutoff: `q·√n − 2 ≤ cutoff q n ≤ q·√n`. -/
lemma cutoff_real_bounds {q : ℚ} (hq : 0 < q) (n : ℕ) :
    (q : ℝ) * Real.sqrt n - 2 ≤ (cutoff q n : ℝ) ∧
    (cutoff q n : ℝ) ≤ (q : ℝ) * Real.sqrt n := by
  have hden : 0 < q.den := q.den_pos
  have hdenR : (0:ℝ) < (q.den : ℝ) := by exact_mod_cast hden
  have hden1 : (1:ℝ) ≤ (q.den : ℝ) := by exact_mod_cast hden
  have hnumR : ((q.num.toNat : ℝ)) = (q : ℝ) * q.den := by
    have := num_toNat_eq hq
    exact_mod_cast this
  set u : ℕ := q.num.toNat with hu
  set s : ℕ := Nat.sqrt (u ^ 2 * n) with hs
  set c : ℕ := cutoff q n with hc
  have hcv : c * q.den ≤ s := by
    rw [hc, hs]
    exact Nat.div_mul_le_self _ _
  have hceq : c = s / q.den := by rw [hc, hs, hu]; rfl
  have hsv : s < (c + 1) * q.den := by
    rw [hceq]
    have h1 := Nat.div_add_mod s q.den
    have h2 := Nat.mod_lt s hden
    calc s = q.den * (s / q.den) + s % q.den := h1.symm
      _ < q.den * (s / q.den) + q.den := by omega
      _ = (s / q.den + 1) * q.den := by ring
  have hsqrt_eq : Real.sqrt ((u ^ 2 * n : ℕ) : ℝ) = (u : ℝ) * Real.sqrt n := by
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsl : (s : ℝ) ≤ (u : ℝ) * Real.sqrt n := by
    have := Real.nat_sqrt_le_real_sqrt (a := u ^ 2 * n)
    rwa [hsqrt_eq] at this
  have hsu : (u : ℝ) * Real.sqrt n < (s : ℝ) + 1 := by
    have := Real.real_sqrt_lt_nat_sqrt_succ (a := u ^ 2 * n)
    rw [hsqrt_eq] at this
    exact_mod_cast this
  have hqv : (q : ℝ) * Real.sqrt n * q.den = (u : ℝ) * Real.sqrt n := by
    rw [hnumR]; ring
  constructor
  · -- q√n − 2 ≤ c
    have key : (q : ℝ) * Real.sqrt n * q.den < ((c : ℝ) + 1) * q.den := by
      rw [hqv]
      calc (u:ℝ) * Real.sqrt n < (s : ℝ) + 1 := hsu
        _ ≤ ((c : ℝ) + 1) * q.den := by
            have h3 : (s : ℝ) + 1 ≤ (((c + 1) * q.den : ℕ) : ℝ) := by
              exact_mod_cast hsv
            push_cast at h3
            linarith
    have h2 : (q : ℝ) * Real.sqrt n < (c : ℝ) + 1 :=
      lt_of_mul_lt_mul_right key hdenR.le
    linarith
  · have key : (c : ℝ) * q.den ≤ (q : ℝ) * Real.sqrt n * q.den := by
      rw [hqv]
      calc (c : ℝ) * q.den ≤ (s : ℝ) := by exact_mod_cast hcv
        _ ≤ (u : ℝ) * Real.sqrt n := hsl
    exact le_of_mul_le_mul_right key hdenR

/-! ## The main asymptotic: `π(cutoff q n) / Y n → 2q` -/

lemma tendsto_sqrt_nat_atTop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
    refine Tendsto.congr' ?_ (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [Real.sqrt_eq_rpow]
  exact h1.comp tendsto_natCast_atTop_atTop

lemma tendsto_log_nat_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_cutoff_atTop {q : ℚ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => ((cutoff q n : ℕ) : ℝ)) atTop atTop := by
  have hqR : (0:ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlow : Tendsto (fun n : ℕ => (q : ℝ) * Real.sqrt n - 2) atTop atTop := by
    apply tendsto_atTop_add_const_right
    exact tendsto_sqrt_nat_atTop.const_mul_atTop hqR
  apply tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [] with n
  exact (cutoff_real_bounds hq n).1

lemma tendsto_cutoff_div_sqrt {q : ℚ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => (cutoff q n : ℝ) / Real.sqrt n) atTop (𝓝 (q : ℝ)) := by
  have hlow : Tendsto (fun n : ℕ => (q : ℝ) - 2 / Real.sqrt n) atTop
      (𝓝 ((q : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_sqrt_nat_atTop)
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [tendsto_sqrt_nat_atTop.eventually_gt_atTop 0] with n hs
    have hb := (cutoff_real_bounds hq n).1
    rw [le_div_iff₀ hs]
    calc ((q:ℝ) - 2 / Real.sqrt n) * Real.sqrt n
        = (q:ℝ) * Real.sqrt n - 2 / Real.sqrt n * Real.sqrt n := by ring
      _ = (q:ℝ) * Real.sqrt n - 2 := by
          rw [div_mul_cancel₀ _ hs.ne']
      _ ≤ (cutoff q n : ℝ) := hb
  · filter_upwards [tendsto_sqrt_nat_atTop.eventually_gt_atTop 0] with n hs
    have hb := (cutoff_real_bounds hq n).2
    exact (div_le_iff₀ hs).2 hb

lemma tendsto_log_div_log_cutoff {q : ℚ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => Real.log n / Real.log (cutoff q n)) atTop (𝓝 2) := by
  have hqR : (0:ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hA : Tendsto (fun n : ℕ => Real.log ((cutoff q n : ℝ) / Real.sqrt n))
      atTop (𝓝 (Real.log q)) :=
    ((Real.continuousAt_log hqR.ne').tendsto).comp (tendsto_cutoff_div_sqrt hq)
  have hAL : Tendsto (fun n : ℕ =>
      Real.log ((cutoff q n : ℝ) / Real.sqrt n) / Real.log n) atTop (𝓝 0) :=
    hA.div_atTop tendsto_log_nat_atTop
  have hfin : Tendsto (fun n : ℕ =>
      1 / (Real.log ((cutoff q n : ℝ) / Real.sqrt n) / Real.log n + 1/2))
      atTop (𝓝 2) := by
    have h2 : Tendsto (fun n : ℕ =>
        Real.log ((cutoff q n : ℝ) / Real.sqrt n) / Real.log n + 1/2) atTop
        (𝓝 (0 + 1/2)) := hAL.add tendsto_const_nhds
    rw [show (0:ℝ) + 1/2 = 1/2 by norm_num] at h2
    have h3 := h2.inv₀ (by norm_num : (1:ℝ)/2 ≠ 0)
    have h5 : ((1:ℝ)/2)⁻¹ = 2 := by norm_num
    rw [h5] at h3
    exact Tendsto.congr (fun n => (one_div _).symm) h3
  refine Tendsto.congr' ?_ hfin
  filter_upwards [(tendsto_cutoff_atTop hq).eventually_ge_atTop 2,
    eventually_ge_atTop 2, tendsto_log_nat_atTop.eventually_gt_atTop 0,
    tendsto_sqrt_nat_atTop.eventually_gt_atTop 0] with n hK2 hn2 hlogn hsn
  have hKpos : (0:ℝ) < (cutoff q n : ℝ) := by linarith
  have hlogK : 0 < Real.log (cutoff q n) := by
    apply Real.log_pos
    linarith
  have hsplit : Real.log (cutoff q n) =
      Real.log ((cutoff q n : ℝ) / Real.sqrt n) + Real.log n / 2 := by
    have h1 : Real.log ((cutoff q n : ℝ) / Real.sqrt n) =
        Real.log (cutoff q n) - Real.log (Real.sqrt n) :=
      Real.log_div hKpos.ne' hsn.ne'
    rw [h1, Real.log_sqrt (Nat.cast_nonneg n)]
    ring
  have hne : Real.log ((cutoff q n : ℝ) / Real.sqrt n) + Real.log n / 2 ≠ 0 := by
    rw [← hsplit]
    exact hlogK.ne'
  rw [hsplit]
  field_simp

/-- **Main asymptotic**: `π(cutoff q n) / Y n → 2q` under PNT. -/
lemma tendsto_pi_cutoff_div_Y (hPNT : PrimeNumberTheorem) {q : ℚ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => (Nat.primeCounting (cutoff q n) : ℝ) / Y n) atTop
      (𝓝 (2 * (q : ℝ))) := by
  have hqR : (0:ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- PNT along the cutoff sequence
  have h1 : Tendsto (fun n : ℕ =>
      (Nat.primeCounting (cutoff q n) : ℝ) /
        ((cutoff q n : ℝ) / Real.log (cutoff q n))) atTop (𝓝 1) := by
    have hcomp := hPNT.comp (tendsto_cutoff_atTop hq)
    refine Tendsto.congr (fun n => ?_) hcomp
    simp [Function.comp, Nat.floor_natCast]
  have h3 := tendsto_cutoff_div_sqrt hq
  have h4 := tendsto_log_div_log_cutoff hq
  have hprod : Tendsto (fun n : ℕ =>
      ((Nat.primeCounting (cutoff q n) : ℝ) /
        ((cutoff q n : ℝ) / Real.log (cutoff q n))) *
      ((cutoff q n : ℝ) / Real.sqrt n) *
      (Real.log n / Real.log (cutoff q n))) atTop (𝓝 (1 * (q : ℝ) * 2)) :=
    (h1.mul h3).mul h4
  rw [show (1 : ℝ) * (q : ℝ) * 2 = 2 * (q : ℝ) by ring] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [(tendsto_cutoff_atTop hq).eventually_ge_atTop 2,
    tendsto_log_nat_atTop.eventually_gt_atTop 0,
    tendsto_sqrt_nat_atTop.eventually_gt_atTop 0] with n hK2 hlogn hsn
  have hKpos : (0:ℝ) < (cutoff q n : ℝ) := by linarith
  have hlogK : 0 < Real.log (cutoff q n) := Real.log_pos (by linarith)
  unfold Y
  field_simp

/-! ## Short-interval primes from PNT -/

lemma exists_prime_between {a b : ℕ}
    (h : Nat.primeCounting a < Nat.primeCounting b) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ b := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.range (b+1)).filter Nat.Prime ⊆
      (Finset.range (a+1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_contra hpa
    push Not at hpa
    exact absurd (hcon p hp.2 hpa) (not_lt.2 hp.1)
  have hle : Nat.primeCounting b ≤ Nat.primeCounting a := by
    rw [Nat.primeCounting, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact Finset.card_le_card hsub
  omega

/-- `ShortIntervalPrimes` follows from the prime number theorem. -/
theorem shortIntervalPrimes_of_PNT (hPNT : PrimeNumberTheorem) :
    ShortIntervalPrimes := by
  intro δ hδ
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · -- trivial: (1−δ)x ≤ 0
    refine ⟨2, fun x hx => ⟨2, Nat.prime_two, ?_, by exact_mod_cast hx⟩⟩
    have : (1 - δ) * x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  · -- main case 0 < δ < 1
    have h1δ : (0:ℝ) < 1 - δ := by linarith
    -- π(⌊(1−δ)x⌋) / (x/log x) → 1 − δ
    have hg : Tendsto (fun x : ℝ =>
        (Nat.primeCounting ⌊(1 - δ) * x⌋₊ : ℝ) / (x / Real.log x)) atTop
        (𝓝 (1 - δ)) := by
      have hyx : Tendsto (fun x : ℝ => (1 - δ) * x) atTop atTop :=
        Tendsto.const_mul_atTop h1δ tendsto_id
      have hcomp := hPNT.comp hyx
      -- ratio correction: ((1−δ)x/log((1−δ)x)) / (x/log x) → (1−δ)
      have hratio : Tendsto (fun x : ℝ =>
          ((1 - δ) * x / Real.log ((1 - δ) * x)) / (x / Real.log x)) atTop
          (𝓝 (1 - δ)) := by
        have hlograt : Tendsto (fun x : ℝ =>
            Real.log x / Real.log ((1 - δ) * x)) atTop (𝓝 1) := by
          have hsplit : (fun x : ℝ => Real.log x / Real.log ((1 - δ) * x))
              =ᶠ[atTop] (fun x : ℝ => 1 / (Real.log (1 - δ) / Real.log x + 1)) := by
            filter_upwards [eventually_gt_atTop (1:ℝ),
              Real.tendsto_log_atTop.eventually_gt_atTop
                (max 1 (1 - Real.log (1 - δ)))] with x hx1 hlx
            have hlogx : 0 < Real.log x := by
              have h1 : (1:ℝ) ≤ max 1 (1 - Real.log (1 - δ)) := le_max_left _ _
              linarith
            have hxpos : (0:ℝ) < x := by linarith
            have hmul : Real.log ((1 - δ) * x) =
                Real.log (1 - δ) + Real.log x :=
              Real.log_mul h1δ.ne' hxpos.ne'
            have hne : Real.log (1 - δ) + Real.log x ≠ 0 := by
              have : 1 - Real.log (1 - δ) < Real.log x :=
                lt_of_le_of_lt (le_max_right _ _) hlx
              nlinarith [this]
            rw [hmul]
            field_simp
          refine Tendsto.congr' hsplit.symm ?_
          have hAL : Tendsto (fun x : ℝ =>
              Real.log (1 - δ) / Real.log x + 1) atTop (𝓝 (0 + 1)) :=
            (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add
              tendsto_const_nhds
          rw [show (0:ℝ) + 1 = 1 by norm_num] at hAL
          have h3 := hAL.inv₀ (by norm_num : (1:ℝ) ≠ 0)
          rw [inv_one] at h3
          exact Tendsto.congr (fun x => (one_div _).symm) h3
        have := hlograt.const_mul (1 - δ)
        rw [mul_one] at this
        refine Tendsto.congr' ?_ this
        filter_upwards [eventually_gt_atTop (max 1 (1/(1-δ))),
          Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx hlx
        have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
        have hxpos : (0:ℝ) < x := by linarith
        have hlogy : 0 < Real.log ((1 - δ) * x) := by
          apply Real.log_pos
          rw [max_lt_iff] at hx
          calc 1 = (1 - δ) * (1/(1 - δ)) := by field_simp
            _ < (1 - δ) * x := by
                exact mul_lt_mul_of_pos_left hx.2 h1δ
        field_simp
      have hfull := hcomp.mul hratio
      rw [one_mul] at hfull
      refine Tendsto.congr' ?_ hfull
      filter_upwards [eventually_gt_atTop (max 1 (1/(1-δ))),
        Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx hlx
      have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogy : 0 < Real.log ((1 - δ) * x) := by
        apply Real.log_pos
        rw [max_lt_iff] at hx
        calc 1 = (1 - δ) * (1/(1 - δ)) := by field_simp
          _ < (1 - δ) * x := by
              exact mul_lt_mul_of_pos_left hx.2 h1δ
      have hy : (0:ℝ) < (1 - δ) * x := by positivity
      simp only [Function.comp]
      field_simp
    -- the difference is eventually positive
    have hdiff : Tendsto (fun x : ℝ =>
        (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) -
        (Nat.primeCounting ⌊(1 - δ) * x⌋₊ : ℝ) / (x / Real.log x)) atTop
        (𝓝 (1 - (1 - δ))) := hPNT.sub hg
    rw [show (1 : ℝ) - (1 - δ) = δ by ring] at hdiff
    have hev : ∀ᶠ x : ℝ in atTop,
        Nat.primeCounting ⌊(1 - δ) * x⌋₊ < Nat.primeCounting ⌊x⌋₊ := by
      have hpos := hdiff.eventually (eventually_gt_nhds (show (0:ℝ) < δ from hδ))
      filter_upwards [hpos, eventually_gt_atTop (1:ℝ),
        Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx hx1 hlx
      by_contra hcon
      push Not at hcon
      have hxlog : (0:ℝ) < x / Real.log x := by positivity
      have hle : ((Nat.primeCounting ⌊x⌋₊ : ℝ)) ≤
          (Nat.primeCounting ⌊(1 - δ) * x⌋₊ : ℝ) := by exact_mod_cast hcon
      have hle2 : ((Nat.primeCounting ⌊x⌋₊ : ℝ)) / (x / Real.log x) ≤
          (Nat.primeCounting ⌊(1 - δ) * x⌋₊ : ℝ) / (x / Real.log x) := by
        gcongr
      linarith
    obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hev
    refine ⟨max x₀ 1, fun x hx => ?_⟩
    have hx1 : (1:ℝ) ≤ x := le_trans (le_max_right _ _) hx
    obtain ⟨p, hp, hp1, hp2⟩ :=
      exists_prime_between (hx₀ x (le_trans (le_max_left _ _) hx))
    refine ⟨p, hp, ?_, ?_⟩
    · have hfl : ((⌊(1 - δ) * x⌋₊ : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by
        exact_mod_cast hp1
      have hlt := Nat.lt_floor_add_one ((1 - δ) * x)
      linarith
    · have := Nat.floor_le (show (0:ℝ) ≤ x by linarith)
      have hfl : (p : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hp2
      linarith

/-! ## Window prime counts from PNT -/

lemma cutoff_mono {q r : ℚ} (hq : 0 < q) (hr : 0 < r) (hqr : q ≤ r) (n : ℕ) :
    cutoff q n ≤ cutoff r n := by
  rw [cutoff_spec hr n]
  have h1 : ((cutoff q n : ℚ)) ^ 2 ≤ q ^ 2 * n := (cutoff_spec hq n _).1 le_rfl
  have h2 : (q:ℚ) ^ 2 ≤ r ^ 2 := by nlinarith [hq.le, hr.le]
  have hn : (0:ℚ) ≤ (n:ℚ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 hn]

lemma cutoff_le_self {q : ℚ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, cutoff q n ≤ n := by
  filter_upwards [tendsto_sqrt_nat_atTop.eventually_ge_atTop (q : ℝ),
    eventually_ge_atTop 1] with n h1 hn1
  have hb := (cutoff_real_bounds hq n).2
  have h2 : (cutoff q n : ℝ) ≤ Real.sqrt n * Real.sqrt n :=
    le_trans hb (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at h2
  exact_mod_cast h2

/-- The window set of a positive rational pair `(α, β]`. -/
def winSet (α β : ℚ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun p => p.Prime ∧ inWin α β n p

lemma winSet_card {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β) :
    ∀ᶠ n : ℕ in atTop, (winSet α β n).card =
      Nat.primeCounting (cutoff β n) - Nat.primeCounting (cutoff α n) := by
  filter_upwards [cutoff_le_self hβ] with n hn
  have hmono := cutoff_mono hα hβ hαβ n
  have hset : winSet α β n =
      ((Finset.Icc 1 (cutoff β n)).filter Nat.Prime) \
        ((Finset.Icc 1 (cutoff α n)).filter Nat.Prime) := by
    ext p
    simp only [winSet, inWin, Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, hlo, hhi⟩
      have hcb : p ≤ cutoff β n := (cutoff_spec hβ n p).2 hhi
      have hca : ¬ p ≤ cutoff α n := by
        intro hca
        have := (cutoff_spec hα n p).1 hca
        linarith [hlo, this]
      exact ⟨⟨⟨h1, hcb⟩, hp⟩, fun hmem => hca hmem.1.2⟩
    · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hnot⟩
      have hca : ¬ p ≤ cutoff α n := fun hca => hnot ⟨⟨h1, hca⟩, hp⟩
      have hhi : ((p:ℚ)) ^ 2 ≤ β ^ 2 * n := (cutoff_spec hβ n p).1 h2
      have hlo : α ^ 2 * n < ((p:ℚ)) ^ 2 := by
        by_contra hcon
        push Not at hcon
        exact hca ((cutoff_spec hα n p).2 hcon)
      exact ⟨⟨h1, le_trans h2 hn⟩, hp, hlo, hhi⟩
  have hsub : ((Finset.Icc 1 (cutoff α n)).filter Nat.Prime) ⊆
      ((Finset.Icc 1 (cutoff β n)).filter Nat.Prime) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 hmono⟩, hp.2⟩
  rw [hset, Finset.card_sdiff, Finset.inter_eq_left.2 hsub, card_primes_Icc, card_primes_Icc]

/-- The window endpoints of every band are ordered: `0 < a < b ≤ c < d`. -/
lemma bandQ_order : ∀ i : Fin 20, (bandQ i).1 < (bandQ i).2.1 ∧
    (bandQ i).2.1 ≤ (bandQ i).2.2.1 ∧ (bandQ i).2.2.1 < (bandQ i).2.2.2 := by
  intro i
  fin_cases i <;>
    exact ⟨by norm_num [bandQ], by norm_num [bandQ], by norm_num [bandQ]⟩

/-- The band set splits into its two windows. -/
lemma bandSet_eq_union (i : Fin 20) (n : ℕ) :
    bandSet i n = winSet (bandQ i).1 (bandQ i).2.1 n ∪
      winSet (bandQ i).2.2.1 (bandQ i).2.2.2 n := by
  ext p
  simp only [bandSet, winSet, Finset.mem_union, Finset.mem_filter]
  tauto

lemma bandSet_card_split (i : Fin 20) (n : ℕ) :
    (bandSet i n).card = (winSet (bandQ i).1 (bandQ i).2.1 n).card +
      (winSet (bandQ i).2.2.1 (bandQ i).2.2.2 n).card := by
  rw [bandSet_eq_union]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨-, hc, -⟩ := bandQ_order i
  have h1 := (Finset.mem_filter.1 hp1).2.2
  have h2 := (Finset.mem_filter.1 hp2).2.2
  exact not_inWin_both (windowPos i).2.1.le (windowPos i).2.2.2.le
    (Or.inl hc) h1 h2

/-- Per-band asymptotic count: `|bandSet i n| / Y n → bandW i`. -/
lemma tendsto_bandSet_card (hPNT : PrimeNumberTheorem) (i : Fin 20) :
    Tendsto (fun n : ℕ => ((bandSet i n).card : ℝ) / Y n) atTop
      (𝓝 (bandW i)) := by
  obtain ⟨hab, hbc, hcd⟩ := bandQ_order i
  obtain ⟨ha, hb, hc, hd⟩ := windowPos i
  -- the four cutoff asymptotics
  have hA := tendsto_pi_cutoff_div_Y hPNT ha
  have hB := tendsto_pi_cutoff_div_Y hPNT hb
  have hC := tendsto_pi_cutoff_div_Y hPNT hc
  have hD := tendsto_pi_cutoff_div_Y hPNT hd
  have hsum := (hB.sub hA).add (hD.sub hC)
  have hconst : 2 * ((bandQ i).2.1 : ℝ) - 2 * ((bandQ i).1 : ℝ) +
      (2 * ((bandQ i).2.2.2 : ℝ) - 2 * ((bandQ i).2.2.1 : ℝ)) = bandW i := by
    fin_cases i <;> norm_num [bandQ, bandW]
  rw [hconst] at hsum
  refine Tendsto.congr' ?_ hsum
  filter_upwards [winSet_card ha hb hab.le, winSet_card hc hd hcd.le] with n e1 e2
  have m1 : Nat.primeCounting (cutoff (bandQ i).1 n) ≤
      Nat.primeCounting (cutoff (bandQ i).2.1 n) :=
    Nat.monotone_primeCounting (cutoff_mono ha hb hab.le n)
  have m2 : Nat.primeCounting (cutoff (bandQ i).2.2.1 n) ≤
      Nat.primeCounting (cutoff (bandQ i).2.2.2 n) :=
    Nat.monotone_primeCounting (cutoff_mono hc hd hcd.le n)
  rw [bandSet_card_split i n, e1, e2]
  push_cast [Nat.cast_sub m1, Nat.cast_sub m2]
  ring

/-- `WindowPrimeCount` follows from the prime number theorem. -/
theorem windowPrimeCount_of_PNT (hPNT : PrimeNumberTheorem) :
    WindowPrimeCount := by
  intro δ hδ
  rw [Filter.eventually_all]
  intro i
  have h := tendsto_bandSet_card hPNT i
  have hev := h.eventually (Metric.ball_mem_nhds (bandW i) hδ)
  filter_upwards [hev, tendsto_Y_atTop.eventually_gt_atTop 0] with n hn hY
  rw [Real.dist_eq, abs_lt] at hn
  constructor
  · have h1 : (bandW i - δ) ≤ ((bandSet i n).card : ℝ) / Y n := by linarith
    calc (bandW i - δ) * Y n ≤ ((bandSet i n).card : ℝ) / Y n * Y n :=
          mul_le_mul_of_nonneg_right h1 hY.le
      _ = ((bandSet i n).card : ℝ) := by field_simp
  · have h1 : ((bandSet i n).card : ℝ) / Y n ≤ bandW i + δ := by linarith
    calc ((bandSet i n).card : ℝ)
        = ((bandSet i n).card : ℝ) / Y n * Y n := by field_simp
      _ ≤ (bandW i + δ) * Y n := mul_le_mul_of_nonneg_right h1 hY.le

end Erdos425

/-! ### From `Erdos425/PNTPairs.lean` -/

/-
# The pair counts from the Prime Number Theorem

This file derives `WindowPairCount` — the hyperbola-restricted ordered pair
counts of the 20 bands — from `PrimeNumberTheorem` alone, completing the
chain started in `PNT.lean`.

Strategy (per band `(a,b,c,d)`, with `m := 1/b`, so that `m·b = 1` and
`c ≤ m ≤ d` for every band):

* **actual×actual** pairs: all allowed (`b² ≤ 1`); ordered count
  `M_a(M_a−1) → 4P²·Y²`;
* **rectangle part** `(c, m]`: every actual prime pairs with every high
  prime `r ≤ m√n` (`p·r ≤ b·m·n = n`); ordered count `2·M_a·H_rect`;
* **hyperbola part** `(m, d]`: partitioned into `T` arithmetic slices
  `(u_k, u_{k+1}]`; on each slice the actual partner runs up to
  `(1/u_{k+1})√n`.  The Riemann lower sum approaches the log-integral via
  the per-slice bound `log u₊ − log u ≤ (u₊−u)/u` and telescoping, with an
  explicit `(U−L)²/(T·L²)` error that is absorbed by choosing `T` large.

No axioms, no `sorry`.
-/

namespace Erdos425

open Filter Bands Topology

set_option maxHeartbeats 8000000

/-! ## Generic window-count asymptotics -/

/-- The window count `|winSet α β n| / Y n → 2(β−α)`. -/
lemma tendsto_winSet_card (hPNT : PrimeNumberTheorem) {α β : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β) :
    Tendsto (fun n : ℕ => ((winSet α β n).card : ℝ) / Y n) atTop
      (𝓝 (2 * (β : ℝ) - 2 * (α : ℝ))) := by
  have hA := tendsto_pi_cutoff_div_Y hPNT hα
  have hB := tendsto_pi_cutoff_div_Y hPNT hβ
  have hsum := hB.sub hA
  refine Tendsto.congr' ?_ hsum
  filter_upwards [winSet_card hα hβ hαβ] with n e1
  have m1 : Nat.primeCounting (cutoff α n) ≤ Nat.primeCounting (cutoff β n) :=
    Nat.monotone_primeCounting (cutoff_mono hα hβ hαβ n)
  rw [e1]
  push_cast [Nat.cast_sub m1]
  ring

/-- Window membership gives the squared bounds. -/
lemma winSet_mem_bounds {α β : ℚ} {n p : ℕ} (h : p ∈ winSet α β n) :
    α ^ 2 * n < ((p:ℚ)) ^ 2 ∧ ((p:ℚ)) ^ 2 ≤ β ^ 2 * n :=
  (Finset.mem_filter.1 h).2.2

lemma winSet_prime {α β : ℚ} {n p : ℕ} (h : p ∈ winSet α β n) : p.Prime :=
  (Finset.mem_filter.1 h).2.1

lemma winSet_subset {α α' β' β : ℚ} (h1 : α ≤ α') (h2 : β' ≤ β)
    (hα : 0 ≤ α) (hβ' : 0 ≤ β') {n : ℕ} : winSet α' β' n ⊆ winSet α β n := by
  intro p hp
  obtain ⟨hmem, hprime, hlo, hhi⟩ := Finset.mem_filter.1 hp
  refine Finset.mem_filter.2 ⟨hmem, hprime, ?_, ?_⟩
  · have hn : (0:ℚ) ≤ (n:ℚ) := by positivity
    have h3 : α ^ 2 ≤ α' ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hn]
  · have hn : (0:ℚ) ≤ (n:ℚ) := by positivity
    have h3 : β' ^ 2 ≤ β ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hn]

/-- Two windows with separated endpoints are disjoint. -/
lemma winSet_disjoint {α β α' β' : ℚ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hsep : β ≤ α' ∨ β' ≤ α) (n : ℕ) :
    Disjoint (winSet α β n) (winSet α' β' n) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  exact not_inWin_both hβ hβ' hsep (Finset.mem_filter.1 hp).2.2
    (Finset.mem_filter.1 hp').2.2

/-- Members of separated windows are distinct. -/
lemma winSet_ne {α β α' β' : ℚ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (hsep : β ≤ α' ∨ β' ≤ α) {n p r : ℕ}
    (hp : p ∈ winSet α β n) (hr : r ∈ winSet α' β' n) : p ≠ r := by
  intro h
  subst h
  exact (Finset.disjoint_left.1 (winSet_disjoint hβ hβ' hsep n)) hp hr

/-- The hyperbola constraint for window pairs: if `β·θ ≤ 1` then the
products stay below `n`. -/
lemma winSet_pair_allowed {α β γ θ : ℚ} (hβ : 0 < β) (hθ : 0 < θ)
    (hprod : β * θ ≤ 1) {n p r : ℕ}
    (hp : p ∈ winSet α β n) (hr : r ∈ winSet γ θ n) : p * r ≤ n := by
  obtain ⟨-, h2⟩ := winSet_mem_bounds hp
  obtain ⟨-, h4⟩ := winSet_mem_bounds hr
  have h5 : (((p * r) : ℕ) : ℚ) ^ 2 ≤ ((n : ℕ) : ℚ) ^ 2 := by
    push_cast
    calc ((p:ℚ) * r) ^ 2 = (p:ℚ)^2 * (r:ℚ)^2 := by ring
      _ ≤ (β^2 * n) * (θ^2 * n) := by
          apply mul_le_mul h2 h4 (by positivity) (by positivity)
      _ = (β * θ)^2 * (n:ℚ)^2 := by ring
      _ ≤ 1 * (n:ℚ)^2 := by
          apply mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [hprod, mul_pos hβ hθ]
      _ = (n:ℚ)^2 := by ring
  have h6 : (p * r)^2 ≤ n^2 := by exact_mod_cast h5
  by_contra hcon
  push Not at hcon
  have := Nat.pow_lt_pow_left hcon (n := 2) (by norm_num)
  omega

/-! ## Arithmetic partitions and the Riemann log bound -/

/-- Arithmetic partition points of `[L, U]`. -/
def pt (L U : ℚ) (T : ℕ) (k : ℕ) : ℚ := L + (U - L) * k / T

lemma pt_zero (L U : ℚ) (T : ℕ) : pt L U T 0 = L := by
  unfold pt
  simp

lemma pt_last (L U : ℚ) {T : ℕ} (hT : 0 < T) : pt L U T T = U := by
  unfold pt
  have hT' : (T:ℚ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  field_simp
  ring

lemma pt_step (L U : ℚ) {T : ℕ} (hT : 0 < T) (k : ℕ) :
    pt L U T (k+1) - pt L U T k = (U - L) / T := by
  unfold pt
  have hT' : (T:ℚ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  push_cast
  field_simp
  ring

lemma pt_mono (L U : ℚ) (hLU : L ≤ U) {T : ℕ} (hT : 0 < T) {j k : ℕ}
    (hjk : j ≤ k) : pt L U T j ≤ pt L U T k := by
  unfold pt
  have hT' : (0:ℚ) < (T:ℚ) := by exact_mod_cast hT
  have hjk' : (j:ℚ) ≤ (k:ℚ) := by exact_mod_cast hjk
  have h0 : (0:ℚ) ≤ U - L := by linarith
  have h1 : (U - L) * j ≤ (U - L) * k := mul_le_mul_of_nonneg_left hjk' h0
  have h2 : (U - L) * j / T ≤ (U - L) * k / T := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

lemma pt_lb (L U : ℚ) (hLU : L ≤ U) {T : ℕ} (hT : 0 < T) (k : ℕ) :
    L ≤ pt L U T k := by
  have := pt_mono L U hLU hT (Nat.zero_le k)
  rwa [pt_zero] at this

lemma pt_ub (L U : ℚ) (hLU : L ≤ U) {T : ℕ} (hT : 0 < T) {k : ℕ} (hk : k ≤ T) :
    pt L U T k ≤ U := by
  have := pt_mono L U hLU hT hk
  rwa [pt_last L U hT] at this

/-- **Riemann lower bound for the log integral**: the right-endpoint lower
sum of `1/x` on `[L, U]` reaches `log U − log L` up to an explicit
`(U−L)²/(T·L²)` error. -/
lemma riemann_log_lower {L U : ℚ} (hL : 0 < L) (hLU : L ≤ U) {T : ℕ}
    (hT : 0 < T) :
    Real.log (U:ℝ) - Real.log (L:ℝ) - ((U:ℝ) - L)^2 / (T * (L:ℝ)^2) ≤
      ∑ k ∈ Finset.range T,
        (((pt L U T (k+1) : ℚ) : ℝ) - ((pt L U T k : ℚ) : ℝ)) /
          ((pt L U T (k+1) : ℚ) : ℝ) := by
  have hLR : (0:ℝ) < (L:ℝ) := by exact_mod_cast hL
  have hTR : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
  -- telescoping
  have htel : ∑ k ∈ Finset.range T,
      (Real.log ((pt L U T (k+1) : ℚ) : ℝ) - Real.log ((pt L U T k : ℚ) : ℝ))
      = Real.log (U:ℝ) - Real.log (L:ℝ) := by
    rw [Finset.sum_range_sub (f := fun k => Real.log ((pt L U T k : ℚ) : ℝ))]
    have e1 : ((pt L U T T : ℚ) : ℝ) = (U:ℝ) := by
      exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) (pt_last L U hT)
    have e0 : ((pt L U T 0 : ℚ) : ℝ) = (L:ℝ) := by
      exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) (pt_zero L U T)
    rw [e1, e0]
  -- per-slice bound
  have key : ∀ k ∈ Finset.range T,
      (Real.log ((pt L U T (k+1) : ℚ) : ℝ) - Real.log ((pt L U T k : ℚ) : ℝ))
        - ((U:ℝ) - L)^2 / ((T:ℝ)^2 * (L:ℝ)^2)
      ≤ (((pt L U T (k+1) : ℚ) : ℝ) - ((pt L U T k : ℚ) : ℝ)) /
          ((pt L U T (k+1) : ℚ) : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hLu : (L:ℝ) ≤ ((pt L U T k : ℚ) : ℝ) := by
      exact_mod_cast pt_lb L U hLU hT k
    have hLv : (L:ℝ) ≤ ((pt L U T (k+1) : ℚ) : ℝ) := by
      exact_mod_cast pt_lb L U hLU hT (k+1)
    have huv : ((pt L U T k : ℚ) : ℝ) ≤ ((pt L U T (k+1) : ℚ) : ℝ) := by
      exact_mod_cast pt_mono L U hLU hT (Nat.le_succ k)
    set u : ℝ := ((pt L U T k : ℚ) : ℝ) with hu
    set v : ℝ := ((pt L U T (k+1) : ℚ) : ℝ) with hv
    have hupos : 0 < u := lt_of_lt_of_le hLR hLu
    have hvpos : 0 < v := lt_of_lt_of_le hLR hLv
    have hstep : v - u = ((U:ℝ) - L) / T := by
      have := pt_step L U hT k
      have hcast : ((pt L U T (k+1) : ℚ) : ℝ) - ((pt L U T k : ℚ) : ℝ)
          = (((U - L) / T : ℚ) : ℝ) := by exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) this
      rw [← hu, ← hv] at hcast
      rw [hcast]
      push_cast
      ring
    -- log v − log u ≤ (v−u)/u
    have hlog : Real.log v - Real.log u ≤ (v - u) / u := by
      rw [← Real.log_div hvpos.ne' hupos.ne']
      have h1 : Real.log (v/u) ≤ v/u - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : v/u - 1 = (v - u)/u := by field_simp
      linarith
    -- (v−u)/u − (v−u)/v ≤ (U−L)²/(T²L²)
    have herr : (v - u)/u - (v - u)/v ≤ ((U:ℝ) - L)^2 / ((T:ℝ)^2 * (L:ℝ)^2) := by
      have h1 : (v - u)/u - (v - u)/v = (v - u)^2 / (u * v) := by
        field_simp
      rw [h1, hstep]
      have h2 : (L:ℝ)^2 ≤ u * v := by nlinarith [hLu, hLv, hLR]
      have h3 : (((U:ℝ) - L)/T)^2 = ((U:ℝ) - L)^2/(T:ℝ)^2 := by
        rw [div_pow]
      rw [h3, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  -- combine
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, htel, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have herr_total : (T:ℝ) * (((U:ℝ) - L)^2 / ((T:ℝ)^2 * (L:ℝ)^2))
      = ((U:ℝ) - L)^2 / ((T:ℝ) * (L:ℝ)^2) := by
    field_simp
  rw [herr_total] at hsum
  exact hsum

/-! ## The combinatorial pair-count lower bound (one band) -/

/-- Pieces with second components in disjoint sets are disjoint. -/
lemma pairs_disjoint_snd {X X' : Finset (ℕ × ℕ)} {t t' : Finset ℕ}
    (hX : ∀ pq ∈ X, pq.2 ∈ t) (hX' : ∀ pq ∈ X', pq.2 ∈ t')
    (h : Disjoint t t') : Disjoint X X' := by
  rw [Finset.disjoint_left]
  intro pq hp hp'
  exact Finset.disjoint_left.1 h (hX pq hp) (hX' pq hp')

/-- Pieces with first components in disjoint sets are disjoint. -/
lemma pairs_disjoint_fst {X X' : Finset (ℕ × ℕ)} {t t' : Finset ℕ}
    (hX : ∀ pq ∈ X, pq.1 ∈ t) (hX' : ∀ pq ∈ X', pq.1 ∈ t')
    (h : Disjoint t t') : Disjoint X X' := by
  rw [Finset.disjoint_left]
  intro pq hp hp'
  exact Finset.disjoint_left.1 h (hX pq hp) (hX' pq hp')

section OneBand

variable {a b c d : ℚ}

/-- Bundle of rational facts for one band (with `m := 1/b`). -/
structure BandHyp (a b c d : ℚ) : Prop where
  ha : 0 < a
  hab : a < b
  hbc : b ≤ c
  hcm : c ≤ 1/b
  hmd : 1/b ≤ d
  had : a * d ≤ 1

namespace BandHyp

lemma hb (H : BandHyp a b c d) : 0 < b := lt_trans H.ha H.hab

lemma hc (H : BandHyp a b c d) : 0 < c := lt_of_lt_of_le H.hb H.hbc

lemma hm (H : BandHyp a b c d) : 0 < 1/b := by
  have := H.hb
  positivity

lemma hd (H : BandHyp a b c d) : 0 < d := lt_of_lt_of_le H.hm H.hmd

end BandHyp

end OneBand

/-- **Combinatorial lower bound** for the ordered allowed pairs of one band:
actual×actual pairs, the full rectangle, and the hyperbola slices are
pairwise disjoint families of allowed pairs. -/
lemma pair_count_lower (H : BandHyp a b c d) {T : ℕ} (hT : 0 < T) (n : ℕ) :
    (winSet a b n).card * (winSet a b n).card - (winSet a b n).card
      + 2 * ((winSet a b n).card * (winSet c (1/b) n).card)
      + 2 * ∑ k ∈ Finset.range T,
          (winSet a (1/(pt (1/b) d T (k+1))) n).card *
            (winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card
      ≤ allowedPairCount (winSet a b n ∪ winSet c d n) (fun p q => p * q ≤ n) := by
  classical
  have ha := H.ha
  have hb := H.hb
  have hc := H.hc
  have hm := H.hm
  have hd := H.hd
  have hbm : b ≤ 1/b := le_trans H.hbc H.hcm
  have hbb : b * b ≤ 1 := by
    have h1 : b * b ≤ b * (1/b) := mul_le_mul_of_nonneg_left hbm hb.le
    rwa [mul_one_div_cancel hb.ne'] at h1
  -- slice endpoint facts
  have hpt_lo : ∀ k : ℕ, 1/b ≤ pt (1/b) d T k := fun k => pt_lb _ _ H.hmd hT k
  have hpt_pos : ∀ k : ℕ, 0 < pt (1/b) d T k :=
    fun k => lt_of_lt_of_le hm (hpt_lo k)
  have hpt_hi : ∀ k : ℕ, k ≤ T → pt (1/b) d T k ≤ d :=
    fun k hk => pt_ub _ _ H.hmd hT hk
  have hek_pos : ∀ k : ℕ, 0 < 1/(pt (1/b) d T (k+1)) := fun k => by
    have := hpt_pos (k+1)
    positivity
  have hek_le_b : ∀ k : ℕ, 1/(pt (1/b) d T (k+1)) ≤ b := by
    intro k
    have h1 : 1/(pt (1/b) d T (k+1)) ≤ 1/(1/b) :=
      one_div_le_one_div_of_le hm (hpt_lo (k+1))
    rwa [one_div_one_div] at h1
  have ha_le_ek : ∀ k : ℕ, k + 1 ≤ T → a ≤ 1/(pt (1/b) d T (k+1)) := by
    intro k hk
    have h1 : a ≤ 1/d := by
      rw [le_div_iff₀ hd]
      exact H.had
    have h2 : 1/d ≤ 1/(pt (1/b) d T (k+1)) :=
      one_div_le_one_div_of_le (hpt_pos (k+1)) (hpt_hi (k+1) hk)
    linarith
  have hprod_ek : ∀ k : ℕ, (1/(pt (1/b) d T (k+1))) * pt (1/b) d T (k+1) ≤ 1 := by
    intro k
    rw [one_div_mul_cancel (hpt_pos (k+1)).ne']
  -- the pieces
  set A := winSet a b n with hA
  set R := winSet c (1/b) n with hR
  set Ak : ℕ → Finset ℕ := fun k => winSet a (1/(pt (1/b) d T (k+1))) n with hAk
  set Hk : ℕ → Finset ℕ :=
    fun k => winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n with hHk
  set U := A ∪ winSet c d n with hU
  set S := Finset.filter (fun pq : ℕ × ℕ => pq.1 * pq.2 ≤ n) U.offDiag with hSdef
  -- window inclusions
  have hRsub : R ⊆ winSet c d n := winSet_subset le_rfl H.hmd hc.le hm.le
  have hAksub : ∀ k, Ak k ⊆ A :=
    fun k => winSet_subset le_rfl (hek_le_b k) ha.le (hek_pos k).le
  have hHksub : ∀ k, k + 1 ≤ T → Hk k ⊆ winSet c d n := fun k hk =>
    winSet_subset (le_trans H.hcm (hpt_lo k)) (hpt_hi (k+1) hk) hc.le
      (hpt_pos (k+1)).le
  have hHkbig : ∀ k, k + 1 ≤ T → Hk k ⊆ winSet (1/b) d n := fun k hk =>
    winSet_subset (hpt_lo k) (hpt_hi (k+1) hk) hm.le (hpt_pos (k+1)).le
  -- piece memberships in S
  have hX1S : A.offDiag ⊆ S := by
    rintro ⟨p, r⟩ hpr
    obtain ⟨hp, hr, hne⟩ := Finset.mem_offDiag.1 hpr
    rw [hSdef, Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨Finset.mem_union_left _ hp, Finset.mem_union_left _ hr, hne⟩, ?_⟩
    exact winSet_pair_allowed hb hb hbb hp hr
  have hX2S : A ×ˢ R ⊆ S := by
    rintro ⟨p, r⟩ hpr
    obtain ⟨hp, hr⟩ := Finset.mem_product.1 hpr
    rw [hSdef, Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨Finset.mem_union_left _ hp,
      Finset.mem_union_right _ (hRsub hr), ?_⟩, ?_⟩
    · exact winSet_ne hb.le hm.le (Or.inl H.hbc) hp hr
    · refine winSet_pair_allowed hb hm ?_ hp hr
      rw [mul_one_div_cancel hb.ne']
  have hX3S : R ×ˢ A ⊆ S := by
    rintro ⟨r, p⟩ hpr
    obtain ⟨hr, hp⟩ := Finset.mem_product.1 hpr
    rw [hSdef, Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨Finset.mem_union_right _ (hRsub hr),
      Finset.mem_union_left _ hp, ?_⟩, ?_⟩
    · exact (winSet_ne hb.le hm.le (Or.inl H.hbc) hp hr).symm
    · refine winSet_pair_allowed hm hb ?_ hr hp
      rw [one_div_mul_cancel hb.ne']
  have hX4S : ∀ k, k + 1 ≤ T → Ak k ×ˢ Hk k ⊆ S := by
    intro k hk
    rintro ⟨p, r⟩ hpr
    obtain ⟨hp, hr⟩ := Finset.mem_product.1 hpr
    rw [hSdef, Finset.mem_filter, Finset.mem_offDiag]
    have hsep : 1/(pt (1/b) d T (k+1)) ≤ pt (1/b) d T k :=
      le_trans (hek_le_b k) (le_trans hbm (hpt_lo k))
    refine ⟨⟨Finset.mem_union_left _ (hAksub k hp),
      Finset.mem_union_right _ (hHksub k hk hr), ?_⟩, ?_⟩
    · exact winSet_ne (hek_pos k).le (hpt_pos (k+1)).le (Or.inl hsep) hp hr
    · exact winSet_pair_allowed (hek_pos k) (hpt_pos (k+1))
        (le_of_eq (one_div_mul_cancel (hpt_pos (k+1)).ne')) hp hr
  have hX5S : ∀ k, k + 1 ≤ T → Hk k ×ˢ Ak k ⊆ S := by
    intro k hk
    rintro ⟨r, p⟩ hpr
    obtain ⟨hr, hp⟩ := Finset.mem_product.1 hpr
    rw [hSdef, Finset.mem_filter, Finset.mem_offDiag]
    have hsep : 1/(pt (1/b) d T (k+1)) ≤ pt (1/b) d T k :=
      le_trans (hek_le_b k) (le_trans hbm (hpt_lo k))
    refine ⟨⟨Finset.mem_union_right _ (hHksub k hk hr),
      Finset.mem_union_left _ (hAksub k hp), ?_⟩, ?_⟩
    · exact (winSet_ne (hek_pos k).le (hpt_pos (k+1)).le (Or.inl hsep) hp hr).symm
    · refine winSet_pair_allowed (hpt_pos (k+1)) (hek_pos k) ?_ hr hp
      rw [mul_one_div, div_self (hpt_pos (k+1)).ne']
  -- component extractors
  set X4 := (Finset.range T).biUnion (fun k => Ak k ×ˢ Hk k) with hX4def
  set X5 := (Finset.range T).biUnion (fun k => Hk k ×ˢ Ak k) with hX5def
  have hX4_fst : ∀ pq ∈ X4, pq.1 ∈ A := by
    intro pq hpq
    obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.1 hpq
    exact hAksub k (Finset.mem_product.1 hmem).1
  have hX4_snd : ∀ pq ∈ X4, pq.2 ∈ winSet (1/b) d n := by
    intro pq hpq
    obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.1 hpq
    rw [Finset.mem_range] at hk
    exact hHkbig k (by omega) (Finset.mem_product.1 hmem).2
  have hX5_fst : ∀ pq ∈ X5, pq.1 ∈ winSet (1/b) d n := by
    intro pq hpq
    obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.1 hpq
    rw [Finset.mem_range] at hk
    exact hHkbig k (by omega) (Finset.mem_product.1 hmem).1
  have hX5_snd : ∀ pq ∈ X5, pq.2 ∈ A := by
    intro pq hpq
    obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.1 hpq
    exact hAksub k (Finset.mem_product.1 hmem).2
  -- window-level disjointness
  have dAR : Disjoint A R := winSet_disjoint hb.le hm.le (Or.inl H.hbc) n
  have dAB : Disjoint A (winSet (1/b) d n) :=
    winSet_disjoint hb.le hd.le (Or.inl hbm) n
  have dRB : Disjoint R (winSet (1/b) d n) :=
    winSet_disjoint hm.le hd.le (Or.inl le_rfl) n
  -- group-level disjointness
  have hX1fst : ∀ pq ∈ A.offDiag, pq.1 ∈ A :=
    fun pq h => (Finset.mem_offDiag.1 h).1
  have hX1snd : ∀ pq ∈ A.offDiag, pq.2 ∈ A :=
    fun pq h => (Finset.mem_offDiag.1 h).2.1
  have hX2fst : ∀ pq ∈ A ×ˢ R, pq.1 ∈ A :=
    fun pq h => (Finset.mem_product.1 h).1
  have hX2snd : ∀ pq ∈ A ×ˢ R, pq.2 ∈ R :=
    fun pq h => (Finset.mem_product.1 h).2
  have hX3fst : ∀ pq ∈ R ×ˢ A, pq.1 ∈ R :=
    fun pq h => (Finset.mem_product.1 h).1
  have hX3snd : ∀ pq ∈ R ×ˢ A, pq.2 ∈ A :=
    fun pq h => (Finset.mem_product.1 h).2
  have D12 : Disjoint A.offDiag (A ×ˢ R) := pairs_disjoint_snd hX1snd hX2snd dAR
  have D13 : Disjoint A.offDiag (R ×ˢ A) := pairs_disjoint_fst hX1fst hX3fst dAR
  have D14 : Disjoint A.offDiag X4 := pairs_disjoint_snd hX1snd hX4_snd dAB
  have D15 : Disjoint A.offDiag X5 := pairs_disjoint_fst hX1fst hX5_fst dAB
  have D23 : Disjoint (A ×ˢ R) (R ×ˢ A) := pairs_disjoint_fst hX2fst hX3fst dAR
  have D24 : Disjoint (A ×ˢ R) X4 := pairs_disjoint_snd hX2snd hX4_snd dRB
  have D25 : Disjoint (A ×ˢ R) X5 := pairs_disjoint_fst hX2fst hX5_fst dAB
  have D34 : Disjoint (R ×ˢ A) X4 := pairs_disjoint_fst hX3fst hX4_fst dAR.symm
  have D35 : Disjoint (R ×ˢ A) X5 := pairs_disjoint_fst hX3fst hX5_fst dRB
  have D45 : Disjoint X4 X5 := pairs_disjoint_fst hX4_fst hX5_fst dAB
  -- union, subset, cards
  have hsub : A.offDiag ∪ (A ×ˢ R) ∪ (R ×ˢ A) ∪ X4 ∪ X5 ⊆ S := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset hX1S hX2S) hX3S) ?_) ?_
    · rw [hX4def]
      apply Finset.biUnion_subset.2
      intro k hk
      rw [Finset.mem_range] at hk
      exact hX4S k (by omega)
    · rw [hX5def]
      apply Finset.biUnion_subset.2
      intro k hk
      rw [Finset.mem_range] at hk
      exact hX5S k (by omega)
  have hcardU : (A.offDiag ∪ (A ×ˢ R) ∪ (R ×ˢ A) ∪ X4 ∪ X5).card
      = A.offDiag.card + (A ×ˢ R).card + (R ×ˢ A).card + X4.card + X5.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact D12
    · rw [Finset.disjoint_union_left]
      exact ⟨D13, D23⟩
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨D14, D24⟩, D34⟩
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left,
        Finset.disjoint_union_left]
      exact ⟨⟨⟨D15, D25⟩, D35⟩, D45⟩
  -- slice pairwise disjointness for the biUnions
  have hslice_disj : ∀ j ∈ Finset.range T, ∀ k ∈ Finset.range T, j ≠ k →
      Disjoint (Hk j) (Hk k) := by
    intro j hj k hk hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact winSet_disjoint (hpt_pos (j+1)).le (hpt_pos (k+1)).le
        (Or.inl (pt_mono _ _ H.hmd hT (by omega))) n
    · exact winSet_disjoint (hpt_pos (j+1)).le (hpt_pos (k+1)).le
        (Or.inr (pt_mono _ _ H.hmd hT (by omega))) n
  have hX4card : X4.card = ∑ k ∈ Finset.range T, (Ak k).card * (Hk k).card := by
    rw [hX4def, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun k _ => Finset.card_product _ _
    · intro j hj k hk hjk
      exact pairs_disjoint_snd
        (fun pq h => (Finset.mem_product.1 h).2)
        (fun pq h => (Finset.mem_product.1 h).2)
        (hslice_disj j hj k hk hjk)
  have hX5card : X5.card = ∑ k ∈ Finset.range T, (Ak k).card * (Hk k).card := by
    rw [hX5def, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_product, Nat.mul_comm]
    · intro j hj k hk hjk
      exact pairs_disjoint_fst
        (fun pq h => (Finset.mem_product.1 h).1)
        (fun pq h => (Finset.mem_product.1 h).1)
        (hslice_disj j hj k hk hjk)
  -- conclude
  have hfinal := le_trans (le_of_eq hcardU.symm) (Finset.card_le_card hsub)
  rw [Finset.offDiag_card, Finset.card_product, Finset.card_product,
    hX4card, hX5card] at hfinal
  have hgoal : allowedPairCount (winSet a b n ∪ winSet c d n)
      (fun p q => p * q ≤ n) = S.card := rfl
  rw [hgoal]
  rw [Nat.mul_comm R.card A.card] at hfinal
  simp only [hAk, hHk] at hfinal
  omega

/-! ## The analytic lower bound and the assembly -/

/-- The pair-density constant of a band, with rational parameters cast to ℝ. -/
noncomputable def rhoC (a b c d : ℚ) : ℝ :=
  4 * ((b:ℝ) - (a:ℝ))^2 +
    8 * (((b:ℝ) - a) * (1/(b:ℝ) - c) +
      (Real.log (d:ℝ) - Real.log (1/(b:ℝ))) - (a:ℝ) * ((d:ℝ) - 1/(b:ℝ)))

/-- **Per-band pair count from PNT**: the ordered allowed pairs of the
band's window union reach `(rhoC − δ)·Y²` eventually. -/
lemma band_pair_count (hPNT : PrimeNumberTheorem) (H : BandHyp a b c d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (rhoC a b c d - δ) * (Y n)^2 ≤
      (allowedPairCount (winSet a b n ∪ winSet c d n)
        (fun p q => p * q ≤ n) : ℝ) := by
  classical
  have ha := H.ha
  have hb := H.hb
  have hc := H.hc
  have hm := H.hm
  have hd := H.hd
  -- slice endpoint facts (as in the counting lemma)
  have haR : (0:ℝ) < ((a:ℚ):ℝ) := by exact_mod_cast ha
  have hmR : ((1/b : ℚ) : ℝ) = 1/((b:ℚ):ℝ) := by push_cast; ring
  have hmRpos : (0:ℝ) < ((1/b : ℚ) : ℝ) := by exact_mod_cast hm
  have hdRpos : (0:ℝ) < ((d : ℚ) : ℝ) := by exact_mod_cast hd
  -- choose T to absorb the Riemann error
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt
    (16 * (((d:ℚ):ℝ) - ((1/b : ℚ):ℝ))^2 / (δ * ((1/b : ℚ):ℝ)^2))
  set T : ℕ := T₀ + 1 with hTdef
  have hT : 0 < T := Nat.succ_pos _
  have hTR : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
  have hTbig : 16 * (((d:ℚ):ℝ) - ((1/b : ℚ):ℝ))^2 / (δ * ((1/b : ℚ):ℝ)^2)
      < (T:ℝ) := by
    have h2 : (T₀ : ℝ) < (T:ℝ) := by exact_mod_cast Nat.lt_succ_self T₀
    linarith
  have herrT : 8 * ((((d:ℚ):ℝ) - ((1/b : ℚ):ℝ))^2 / ((T:ℝ) * ((1/b : ℚ):ℝ)^2))
      ≤ δ / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hTbig
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity)
      (by norm_num : (0:ℝ) < 2)]
    nlinarith [hTbig]
  -- per-slice facts
  have hpt_lo : ∀ k : ℕ, 1/b ≤ pt (1/b) d T k := fun k => pt_lb _ _ H.hmd hT k
  have hpt_pos : ∀ k : ℕ, 0 < pt (1/b) d T k :=
    fun k => lt_of_lt_of_le hm (hpt_lo k)
  have hpt_hi : ∀ k : ℕ, k ≤ T → pt (1/b) d T k ≤ d :=
    fun k hk => pt_ub _ _ H.hmd hT hk
  have hek_pos : ∀ k : ℕ, 0 < 1/(pt (1/b) d T (k+1)) := fun k => by
    have := hpt_pos (k+1)
    positivity
  have ha_le_ek : ∀ k : ℕ, k + 1 ≤ T → a ≤ 1/(pt (1/b) d T (k+1)) := by
    intro k hk
    have h1 : a ≤ 1/d := by
      rw [le_div_iff₀ hd]
      exact H.had
    have h2 : 1/d ≤ 1/(pt (1/b) d T (k+1)) :=
      one_div_le_one_div_of_le (hpt_pos (k+1)) (hpt_hi (k+1) hk)
    linarith
  -- limits of the pieces
  have hM := tendsto_winSet_card hPNT ha hb H.hab.le
  have hRt := tendsto_winSet_card hPNT hc hm H.hcm
  have hAkt : ∀ k ∈ Finset.range T,
      Tendsto (fun n : ℕ =>
        ((winSet a (1/(pt (1/b) d T (k+1))) n).card : ℝ) / Y n) atTop
      (𝓝 (2 * ((1/(pt (1/b) d T (k+1)) : ℚ):ℝ) - 2 * ((a:ℚ):ℝ))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact tendsto_winSet_card hPNT ha (hek_pos k) (ha_le_ek k (by omega))
  have hHkt : ∀ k ∈ Finset.range T,
      Tendsto (fun n : ℕ =>
        ((winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card : ℝ) / Y n) atTop
      (𝓝 (2 * ((pt (1/b) d T (k+1) : ℚ):ℝ) - 2 * ((pt (1/b) d T k : ℚ):ℝ))) :=
    fun k _ => tendsto_winSet_card hPNT (hpt_pos k) (hpt_pos (k+1))
      (pt_mono _ _ H.hmd hT (Nat.le_succ k))
  -- the combinatorial lower bound, divided by Y²
  set LB : ℕ → ℕ := fun n =>
    (winSet a b n).card * (winSet a b n).card - (winSet a b n).card
      + 2 * ((winSet a b n).card * (winSet c (1/b) n).card)
      + 2 * ∑ k ∈ Finset.range T,
          (winSet a (1/(pt (1/b) d T (k+1))) n).card *
            (winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card with hLBdef
  set PM : ℝ := 2 * ((b:ℚ):ℝ) - 2 * ((a:ℚ):ℝ) with hPM
  set PR : ℝ := 2 * ((1/b : ℚ):ℝ) - 2 * ((c:ℚ):ℝ) with hPR
  set PA : ℕ → ℝ := fun k => 2 * ((1/(pt (1/b) d T (k+1)) : ℚ):ℝ) - 2 * ((a:ℚ):ℝ)
    with hPA
  set PH : ℕ → ℝ := fun k =>
    2 * ((pt (1/b) d T (k+1) : ℚ):ℝ) - 2 * ((pt (1/b) d T k : ℚ):ℝ) with hPH
  have hLBt : Tendsto (fun n : ℕ => (LB n : ℝ) / (Y n)^2) atTop
      (𝓝 (PM * PM - PM * 0 + 2 * (PM * PR) +
        2 * ∑ k ∈ Finset.range T, PA k * PH k)) := by
    have t1 : Tendsto (fun n : ℕ =>
        ((winSet a b n).card : ℝ)/Y n * (((winSet a b n).card : ℝ)/Y n)
          - ((winSet a b n).card : ℝ)/Y n * (Y n)⁻¹) atTop
        (𝓝 (PM * PM - PM * 0)) :=
      (hM.mul hM).sub (hM.mul tendsto_Y_atTop.inv_tendsto_atTop)
    have t2 : Tendsto (fun n : ℕ =>
        2 * (((winSet a b n).card : ℝ)/Y n * (((winSet c (1/b) n).card : ℝ)/Y n)))
        atTop (𝓝 (2 * (PM * PR))) := (hM.mul hRt).const_mul 2
    have t3 : Tendsto (fun n : ℕ =>
        2 * ∑ k ∈ Finset.range T,
          (((winSet a (1/(pt (1/b) d T (k+1))) n).card : ℝ)/Y n) *
            (((winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card : ℝ)/Y n))
        atTop (𝓝 (2 * ∑ k ∈ Finset.range T, PA k * PH k)) := by
      apply Tendsto.const_mul
      exact tendsto_finset_sum _ (fun k hk => (hAkt k hk).mul (hHkt k hk))
    have tall := (t1.add t2).add t3
    refine Tendsto.congr' ?_ tall
    filter_upwards [tendsto_Y_atTop.eventually_gt_atTop 0] with n hY
    have hMM : (winSet a b n).card ≤ (winSet a b n).card * (winSet a b n).card := by
      rcases Nat.eq_zero_or_pos (winSet a b n).card with h | h
      · rw [h]
      · exact Nat.le_mul_of_pos_left _ h
    have hsumeq : ∑ k ∈ Finset.range T,
        (((winSet a (1/(pt (1/b) d T (k+1))) n).card : ℝ)/Y n) *
          (((winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card : ℝ)/Y n)
        = (∑ k ∈ Finset.range T,
            ((winSet a (1/(pt (1/b) d T (k+1))) n).card : ℝ) *
              ((winSet (pt (1/b) d T k) (pt (1/b) d T (k+1)) n).card : ℝ)) /
          (Y n)^2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
    rw [hsumeq, hLBdef]
    push_cast [Nat.cast_sub hMM]
    field_simp
  -- the limit dominates rhoC − δ/2
  have hlim_ge : rhoC a b c d - δ/2 ≤
      PM * PM - PM * 0 + 2 * (PM * PR) + 2 * ∑ k ∈ Finset.range T, PA k * PH k := by
    -- expand the slice sum
    have hterm : ∀ k ∈ Finset.range T, PA k * PH k =
        4 * ((((pt (1/b) d T (k+1) : ℚ):ℝ) - ((pt (1/b) d T k : ℚ):ℝ)) /
          ((pt (1/b) d T (k+1) : ℚ):ℝ))
        - 4 * ((a:ℚ):ℝ) *
          (((pt (1/b) d T (k+1) : ℚ):ℝ) - ((pt (1/b) d T k : ℚ):ℝ)) := by
      intro k hk
      have hposk : (0:ℝ) < ((pt (1/b) d T (k+1) : ℚ):ℝ) := by
        exact_mod_cast hpt_pos (k+1)
      have hcastinv : ((1/(pt (1/b) d T (k+1)) : ℚ):ℝ)
          = 1/((pt (1/b) d T (k+1) : ℚ):ℝ) := by push_cast; ring
      simp only [hPA, hPH]
      rw [hcastinv]
      field_simp
      ring
    have hsum1 : ∑ k ∈ Finset.range T, PA k * PH k =
        4 * (∑ k ∈ Finset.range T,
          ((((pt (1/b) d T (k+1) : ℚ):ℝ) - ((pt (1/b) d T k : ℚ):ℝ)) /
            ((pt (1/b) d T (k+1) : ℚ):ℝ)))
        - 4 * ((a:ℚ):ℝ) * (((d:ℚ):ℝ) - ((1/b : ℚ):ℝ)) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      congr 1
      have htel : ∑ k ∈ Finset.range T,
          ((((pt (1/b) d T (k+1) : ℚ):ℝ)) - (((pt (1/b) d T k : ℚ):ℝ)))
          = ((d:ℚ):ℝ) - ((1/b : ℚ):ℝ) := by
        rw [Finset.sum_range_sub (f := fun k => ((pt (1/b) d T k : ℚ):ℝ))]
        have e1 : ((pt (1/b) d T T : ℚ) : ℝ) = ((d:ℚ):ℝ) := by
          exact_mod_cast congrArg (fun x : ℚ => (x:ℝ)) (pt_last (1/b) d hT)
        have e0 : ((pt (1/b) d T 0 : ℚ) : ℝ) = ((1/b : ℚ):ℝ) := by
          exact_mod_cast congrArg (fun x : ℚ => (x:ℝ)) (pt_zero (1/b) d T)
        rw [e1, e0]
      rw [← htel, Finset.mul_sum]
    have hriemann := riemann_log_lower hm H.hmd hT
    -- assemble
    rw [hsum1]
    unfold rhoC
    have hca : ((a:ℚ):ℝ) = (a:ℝ) := rfl
    have hPMexp : PM = 2 * ((b:ℚ):ℝ) - 2 * ((a:ℚ):ℝ) := hPM
    have hmRR : (1/((b:ℚ):ℝ)) = ((1/b : ℚ):ℝ) := hmR.symm
    rw [hmRR]
    nlinarith [hriemann, herrT, sq_nonneg PM]
  -- conclude
  have hcount := fun n => pair_count_lower H hT n
  filter_upwards [hLBt.eventually (eventually_gt_nhds
      (show (PM * PM - PM * 0 + 2 * (PM * PR) +
        2 * ∑ k ∈ Finset.range T, PA k * PH k) - δ/2
        < PM * PM - PM * 0 + 2 * (PM * PR) +
          2 * ∑ k ∈ Finset.range T, PA k * PH k by linarith)),
    tendsto_Y_atTop.eventually_gt_atTop 0] with n hn hY
  have h1 : (LB n : ℝ) ≤ (allowedPairCount (winSet a b n ∪ winSet c d n)
      (fun p q => p * q ≤ n) : ℝ) := by exact_mod_cast hcount n
  have h2 : (rhoC a b c d - δ) * (Y n)^2 ≤ (LB n : ℝ) := by
    have h3 : rhoC a b c d - δ ≤ (LB n : ℝ) / (Y n)^2 := by linarith [hlim_ge, hn]
    calc (rhoC a b c d - δ) * (Y n)^2 ≤ (LB n : ℝ) / (Y n)^2 * (Y n)^2 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (LB n : ℝ) := by field_simp
  linarith

/-! ## The 20 bands satisfy the hypotheses -/

lemma bandHyp_holds : ∀ i : Fin 20,
    BandHyp (bandQ i).1 (bandQ i).2.1 (bandQ i).2.2.1 (bandQ i).2.2.2 := by
  intro i
  fin_cases i <;>
    exact ⟨by norm_num [bandQ], by norm_num [bandQ], by norm_num [bandQ],
      by norm_num [bandQ], by norm_num [bandQ], by norm_num [bandQ]⟩

lemma bandJmid_genJ (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    bandJmid a b c d
      = (b - a) * (1/b - c) + (Real.log d - Real.log (1/b)) - a * (d - 1/b) := by
  unfold bandJmid
  rw [Real.log_mul hd.ne' hb.ne', one_div, Real.log_inv]
  ring

lemma bandJtop_genJ (a b c d : ℝ) (hc : 0 < c) (hd : 0 < d) (hbc : 1/b = c) :
    bandJtop a b c d
      = (b - a) * (1/b - c) + (Real.log d - Real.log (1/b)) - a * (d - 1/b) := by
  unfold bandJtop
  rw [hbc, Real.log_div hd.ne' hc.ne']
  ring

/-- The certified band density constants agree with the cast form used in
the PNT derivation. -/
lemma bandRho_eq : ∀ i : Fin 20,
    bandRho i = rhoC (bandQ i).1 (bandQ i).2.1 (bandQ i).2.2.1 (bandQ i).2.2.2 := by
  intro i
  fin_cases i <;>
      (unfold bandRho rhoC
       norm_num [bandQ]) <;>
    first
    | (rw [bandJmid_genJ _ _ _ _ (by norm_num) (by norm_num)]
       norm_num)
    | (rw [bandJtop_genJ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
       norm_num)
    | norm_num

/-- `WindowPairCount` follows from the prime number theorem. -/
theorem windowPairCount_of_PNT (hPNT : PrimeNumberTheorem) :
    WindowPairCount := by
  intro δ hδ
  rw [Filter.eventually_all]
  intro i
  have h := band_pair_count hPNT (bandHyp_holds i) hδ
  filter_upwards [h] with n hn
  rw [bandSet_eq_union i n, bandRho_eq i]
  exact hn

/-! ## The final theorem from the Prime Number Theorem alone -/

/-- **Final theorem (PNT only)**: assuming the prime number theorem as the
single external input, for every `c < 3.499` and all sufficiently large
`n`,

  `π(n) + c · n^{3/4} / (log n)^{3/2} ≤ F(n)` . -/
theorem erdosF_lower_3499_PNT (hPNT : PrimeNumberTheorem) {c : ℝ}
    (hc : c < 3.499) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ)
        + c * ((n : ℝ) ^ ((3 : ℝ) / 4) / Real.log n ^ ((3 : ℝ) / 2))
        ≤ (erdosF n : ℝ) :=
  erdosF_lower_3499_final (windowPrimeCount_of_PNT hPNT)
    (windowPairCount_of_PNT hPNT) (shortIntervalPrimes_of_PNT hPNT) hc

end Erdos425

/-! ### From `Erdos425/Instance.lean` -/

/-
# A concrete, fully verified instance of the band construction

We instantiate the structural theorem `productSidon_carrier` with explicit
data generated by `exp/03_instance.py`:

* two bands, each a copy of the **polarity graph of PG(2,3)** (the Erdős–
  Rényi graph ER₃: 13 vertices, 24 edges, C₄-free — the same graph family
  the real 12-band construction uses), with vertices mapped to two disjoint
  sets of 13 primes around √n for n = 1 002 001;
* a baseline of 10 small primes disjoint from both supports.

All hypotheses of the structural theorem (looplessness, primality of
endpoints, C₄-freeness, separated supports, safe baseline) are verified by
the Lean kernel via `decide` on explicit Boolean checkers, and bridged to
the `Prop`-level hypotheses by the generic lemmas below.

Hence `ProductSidon (instanceFamily.carrier instanceBaseline)` is a theorem
with no axioms beyond mathlib's standard three, and no `sorry`.
-/

namespace Erdos425

set_option maxRecDepth 100000

namespace Instance425

/-! ## Generic list-based band machinery -/

/-- Symmetrised adjacency from an explicit edge list. -/
def AdjL (L : List (ℕ × ℕ)) (p q : ℕ) : Prop := (p, q) ∈ L ∨ (q, p) ∈ L

/-- Both orientations of an edge list. -/
def oriented (L : List (ℕ × ℕ)) : List (ℕ × ℕ) := L ++ L.map (fun e => (e.2, e.1))

/-- Left endpoints of all oriented edges: the support as a list. -/
def fstList (L : List (ℕ × ℕ)) : List ℕ := (oriented L).map Prod.fst

lemma adjL_symm {L : List (ℕ × ℕ)} {p q : ℕ} (h : AdjL L p q) : AdjL L q p :=
  h.symm

lemma adjL_mem_oriented {L : List (ℕ × ℕ)} {p q : ℕ} (h : AdjL L p q) :
    (p, q) ∈ oriented L := by
  rcases h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_map.2 ⟨(q, p), h, rfl⟩)

lemma support_mem {L : List (ℕ × ℕ)} {p : ℕ} (h : ∃ q, AdjL L p q) :
    p ∈ fstList L := by
  obtain ⟨q, hq⟩ := h
  exact List.mem_map.2 ⟨(p, q), adjL_mem_oriented hq, rfl⟩

/-! ### Boolean checkers and their bridges -/

/-- no loops in the edge list -/
def looplessCheck (L : List (ℕ × ℕ)) : Bool := L.all fun e => e.1 != e.2

/-- all support elements belong to a reference list -/
def supportSubCheck (L : List (ℕ × ℕ)) (ref : List ℕ) : Bool :=
  (fstList L).all fun p => decide (p ∈ ref)

/-- no 4-cycle: there is no oriented edge path f1 f2 f3 f4 closing a cycle on
four distinct vertices.  Guards are ordered so that the kernel prunes early. -/
def c4Check (L : List (ℕ × ℕ)) : Bool :=
  (oriented L).all fun f1 => (oriented L).all fun f2 =>
    (f1.2 != f2.1) || (f1.1 == f2.1) ||
    ((oriented L).all fun f3 =>
      (f2.2 != f3.1) || (f1.1 == f3.1) || (f2.1 == f3.1) ||
      ((oriented L).all fun f4 =>
        (f3.2 != f4.1) || (f4.2 != f1.1) ||
        (f1.1 == f4.1) || (f2.1 == f4.1) || (f3.1 == f4.1)))

/-- the supports of two edge lists are disjoint -/
def disjointCheck (L L' : List (ℕ × ℕ)) : Bool :=
  (fstList L).all fun p => decide (p ∉ fstList L')

/-- a baseline list avoids the support of an edge list -/
def safeCheck (bl : List ℕ) (L : List (ℕ × ℕ)) : Bool :=
  bl.all fun p => decide (p ∉ fstList L)

lemma loopless_of_check {L : List (ℕ × ℕ)} (h : looplessCheck L = true) :
    ∀ p, ¬ AdjL L p p := by
  intro p hp
  have hmem : (p, p) ∈ L := by rcases hp with h' | h' <;> exact h'
  have := List.all_eq_true.1 h (p, p) hmem
  simp at this

lemma prime_of_subcheck {L : List (ℕ × ℕ)} {ref : List ℕ}
    (h : supportSubCheck L ref = true) (href : ∀ p ∈ ref, Nat.Prime p) :
    ∀ p q, AdjL L p q → p.Prime := by
  intro p q hpq
  have hm : p ∈ fstList L := support_mem ⟨q, hpq⟩
  have := List.all_eq_true.1 h p hm
  rw [decide_eq_true_eq] at this
  exact href p this

lemma disjoint_of_check {L L' : List (ℕ × ℕ)} (h : disjointCheck L L' = true) :
    ∀ p, (∃ q, AdjL L p q) → (∃ q, AdjL L' p q) → False := by
  intro p h1 h2
  have m1 := support_mem h1
  have m2 := support_mem h2
  have := List.all_eq_true.1 h p m1
  rw [decide_eq_true_eq] at this
  exact this m2

lemma safe_of_check {bl : List ℕ} {L : List (ℕ × ℕ)} (h : safeCheck bl L = true) :
    ∀ p, p ∈ bl → ¬ (∃ q, AdjL L p q) := by
  intro p hp hsup
  have := List.all_eq_true.1 h p hp
  rw [decide_eq_true_eq] at this
  exact this (support_mem hsup)

/-- Bridge from the Boolean C₄ checker to the `Prop`-level C₄-freeness. -/
lemma c4free_of_check {L : List (ℕ × ℕ)} (h : c4Check L = true) :
    ∀ w x y z : ℕ, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
      AdjL L w x → AdjL L x y → AdjL L y z → AdjL L z w → False := by
  intro w x y z hwx hwy hwz hxy hxz hyz h1 h2 h3 h4
  have m1 : (w, x) ∈ oriented L := adjL_mem_oriented h1
  have m2 : (x, y) ∈ oriented L := adjL_mem_oriented h2
  have m3 : (y, z) ∈ oriented L := adjL_mem_oriented h3
  have m4 : (z, w) ∈ oriented L := adjL_mem_oriented h4
  have A1 := List.all_eq_true.1 h (w, x) m1
  have A2 := List.all_eq_true.1 A1 (x, y) m2
  simp only [bne_self_eq_false, Bool.false_or,
    beq_eq_false_iff_ne.mpr hwx, Bool.false_or] at A2
  have A3 := List.all_eq_true.1 A2 (y, z) m3
  simp only [bne_self_eq_false, Bool.false_or,
    beq_eq_false_iff_ne.mpr hwy, beq_eq_false_iff_ne.mpr hxy, Bool.false_or] at A3
  have A4 := List.all_eq_true.1 A3 (z, w) m4
  simp only [bne_self_eq_false, Bool.false_or,
    beq_eq_false_iff_ne.mpr hwz, beq_eq_false_iff_ne.mpr hxz,
    beq_eq_false_iff_ne.mpr hyz, Bool.or_self] at A4
  exact absurd A4 (by simp)

/-! ## The explicit data (generated by exp/03_instance.py) -/

/-- Band 1: ER₃ polarity graph on the 13 largest primes below √1002001. -/
def band1Edges : List (ℕ × ℕ) :=
  [(911, 919), (911, 941), (911, 967), (911, 983), (919, 941), (919, 947),
   (919, 953), (929, 937), (929, 941), (929, 977), (929, 991), (937, 941),
   (937, 971), (937, 997), (947, 953), (947, 977), (947, 997), (953, 971),
   (953, 991), (967, 983), (967, 991), (967, 997), (971, 983), (977, 983)]

/-- Band 2: ER₃ polarity graph on the 13 smallest primes above √1002001. -/
def band2Edges : List (ℕ × ℕ) :=
  [(1009, 1013), (1009, 1031), (1009, 1049), (1009, 1063), (1013, 1031),
   (1013, 1033), (1013, 1039), (1019, 1021), (1019, 1031), (1019, 1061),
   (1019, 1069), (1021, 1031), (1021, 1051), (1021, 1087), (1033, 1039),
   (1033, 1061), (1033, 1087), (1039, 1051), (1039, 1069), (1049, 1063),
   (1049, 1069), (1049, 1087), (1051, 1063), (1061, 1063)]

/-- Baseline: ten small primes, disjoint from both supports. -/
def baselinePrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

/-- The two band edge lists. -/
def bandList : Fin 2 → List (ℕ × ℕ)
  | ⟨0, _⟩ => band1Edges
  | ⟨1, _⟩ => band2Edges

/-! ### Kernel-verified checks -/

lemma check_loopless : ∀ i : Fin 2, looplessCheck (bandList i) = true := by decide

/-- The 26 support primes of the two bands. -/
def supportPrimes : List ℕ :=
  [911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087]

lemma check_support_sub :
    ∀ i : Fin 2, supportSubCheck (bandList i) supportPrimes = true := by decide

lemma support_primes_prime : ∀ p ∈ supportPrimes, Nat.Prime p := by
  intro p hp
  fin_cases hp <;> norm_num

lemma check_c4_band1 : c4Check band1Edges = true := by decide

lemma check_c4_band2 : c4Check band2Edges = true := by decide

lemma check_disjoint : disjointCheck band1Edges band2Edges = true := by decide

lemma check_safe : ∀ i : Fin 2, safeCheck baselinePrimes (bandList i) = true := by decide

lemma check_baseline_prime : ∀ p ∈ baselinePrimes, Nat.Prime p := by
  intro p hp
  fin_cases hp <;> norm_num

/-! ## The instance -/

/-- The two-band family on the explicit data. -/
def instanceFamily : BandFamily (Fin 2) where
  Adj i := AdjL (bandList i)
  symm _ _ _ h := adjL_symm h
  loopless i := loopless_of_check (check_loopless i)
  prime_of_adj i _ _ h :=
    prime_of_subcheck (check_support_sub i) support_primes_prime _ _ h
  c4free i := by
    have hc : c4Check (bandList i) = true := by
      match i with
      | ⟨0, _⟩ => exact check_c4_band1
      | ⟨1, _⟩ => exact check_c4_band2
    exact c4free_of_check hc

/-- The explicit baseline as a set. -/
def instanceBaseline : Set ℕ := {p | p ∈ baselinePrimes}

lemma instance_separated : instanceFamily.Separated := by
  intro i j p hi hj
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact (disjoint_of_check check_disjoint p hi hj).elim
  | ⟨1, _⟩, ⟨0, _⟩ => exact (disjoint_of_check check_disjoint p hj hi).elim
  | ⟨1, _⟩, ⟨1, _⟩ => rfl

lemma instance_safe : instanceFamily.SafeBaseline instanceBaseline := by
  intro i p hp hsup
  exact safe_of_check (check_safe i) p hp hsup

/-- **The verified instance**: the explicit 58-element set
(10 baseline primes + 2 × 24 semiprimes from the two ER₃ polarity bands)
is product-Sidon. -/
theorem instance_productSidon :
    ProductSidon (instanceFamily.carrier instanceBaseline) :=
  instanceFamily.productSidon_carrier check_baseline_prime
    instance_separated instance_safe

/-- Sample membership: `929 * 937` (an edge of band 1) is in the set. -/
example : (929 * 937 : ℕ) ∈ instanceFamily.carrier instanceBaseline :=
  Or.inr ⟨0, 929, 937, Or.inl (by decide), rfl⟩

/-- Sample membership: the baseline prime `29` is in the set. -/
example : (29 : ℕ) ∈ instanceFamily.carrier instanceBaseline :=
  Or.inl (show (29 : ℕ) ∈ baselinePrimes by decide)

end Instance425

end Erdos425

/-! ### Axiom audit -/

#print axioms Erdos425.erdosF_lower_3499_PNT
#print axioms Erdos425.windowPrimeCount_of_PNT
#print axioms Erdos425.windowPairCount_of_PNT
#print axioms Erdos425.shortIntervalPrimes_of_PNT
#print axioms Erdos425.BandFamily.productSidon_carrier
#print axioms Erdos425.Polarity.exists_dense_c4free
#print axioms Erdos425.exists_band_of_graph
#print axioms Erdos425.C12_gt_3499
#print axioms Erdos425.C20_gt_3499
#print axioms Erdos425.erdosF_ge_primeCounting
#print axioms Erdos425.Instance425.instance_productSidon
