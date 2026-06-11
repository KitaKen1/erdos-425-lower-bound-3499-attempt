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
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Ring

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
