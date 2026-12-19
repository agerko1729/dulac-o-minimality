module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

/-!
# Signed sums over flags (Lemma 2.1)

A list records the strata after the initial stratum, in descending order.
The last stratum also occurs as a separate argument. Deleting a ray in
the product boundary must leave this last argument unchanged.

The calculations work over a commutative ring and take values in a module.
They apply in particular to integer incidence coefficients and real integrals.
There are no measure or smoothness assumptions in the algebraic identity.
-/

namespace SharpLN.Flags

open scoped BigOperators

set_option autoImplicit false

variable {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]

/-- Pull an evaluation back by inserting one ray to the left. -/
def prepend (t : ι) (f : List ι → ι → M) : List ι → ι → M :=
  fun p z => f (t :: p) z

/-- The possible nonzero terms, including the empty flag at the initial stratum. -/
def Incident (a : ι → ι → R) (s : ι) : List ι → ι → Prop
  | [], z => s = z
  | t :: p, z => a s t ≠ 0 ∧ Incident a t p z

/-- Sum at a fixed length, weighted by the product of adjacent incidences. -/
def flagSum (a : ι → ι → R) : ℕ → ι → (List ι → ι → M) → M
  | 0, s, f => f [] s
  | n+1, s, f => ∑ t, a s t • flagSum a n t (prepend t f)

/-- Boundary of the terminal stratum, before the product orientation sign. -/
def lastFace (a : ι → ι → R) (f : List ι → ι → M) (p : List ι) (z : ι) : M :=
  ∑ t, a z t • f p t

/-- Zero faces of the ray factors. The first sign is minus. Passing
a factor changes the sign of every remaining term. -/
def rayFaces (f : List ι → ι → M) : List ι → ι → M
  | [], _ => 0
  | t :: p, z => - f p z - rayFaces (prepend t f) p z

/-- Boundary evaluation for a list of oriented intervals followed by
one stratum, when the primitive vanishes on the outer interval faces. -/
def productBoundary (a : ι → ι → R) (f : List ι → ι → M) (p : List ι) (z : ι) : M :=
  rayFaces f p z + (-1 : R)^p.length • lastFace a f p z

variable (a : ι → ι → R)

/-- For independent oriented chains, a linear boundary operator squaring to
zero on each chain gives the incidence relation used below. -/
theorem incidence_sq_zero (V : ι → M) (hV : LinearIndependent R V) (d : M →ₗ[R] M)
    (hform : ∀ s, d (V s) = ∑ t, a s t • V t)
    (hd : ∀ s, d (d (V s)) = 0) (s u : ι) :
    ∑ t, a s t * a t u = 0 := by
  have h := hd s
  simp only [hform, map_sum, map_smul, Finset.smul_sum, smul_smul] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_smul] at h
  exact Fintype.linearIndependent_iff.mp hV _ h u

theorem flagSum_congr (n : ℕ) (s : ι) {f g : List ι → ι → M}
    (h : ∀ p z, p.length = n → Incident a s p z → f p z = g p z) :
    flagSum a n s f = flagSum a n s g := by
  induction n generalizing s f g with
  | zero => exact h [] s rfl rfl
  | succ n ih =>
    unfold flagSum
    apply Finset.sum_congr rfl
    intro t _
    by_cases ha : a s t = 0
    · simp only [ha, zero_smul]
    · rw [ih t (f := prepend t f) (g := prepend t g)]
      intro p z hn hp
      exact h (t :: p) z (congrArg Nat.succ hn) ⟨ha, hp⟩

theorem flagSum_add (n : ℕ) (s : ι) (f g : List ι → ι → M) :
    flagSum a n s (fun p z => f p z + g p z) = flagSum a n s f + flagSum a n s g := by
  induction n generalizing s f g with
  | zero => rfl
  | succ n ih =>
    simp only [flagSum, ← Finset.sum_add_distrib, ← smul_add]
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (a s t • ·) (ih t (prepend t f) (prepend t g))

theorem flagSum_smul (n : ℕ) (s : ι) (c : R) (f : List ι → ι → M) :
    flagSum a n s (fun p z => c • f p z) = c • flagSum a n s f := by
  induction n generalizing s f with
  | zero => rfl
  | succ n ih =>
    simp only [flagSum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [smul_comm c]
    exact congrArg (a s t • ·) (ih t (prepend t f))

theorem flagSum_neg (n : ℕ) (s : ι) (f : List ι → ι → M) :
    flagSum a n s (fun p z => - f p z) = - flagSum a n s f := by
  simpa only [neg_one_smul] using flagSum_smul a n s (-1 : R) f

/-- Skipping a nonterminal ray gives zero after summing the two incidences
on either side. The other factors may depend on every surviving ray. -/
theorem skip_first (haa : ∀ s u, ∑ t, a s t * a t u = 0)
    (n : ℕ) (s : ι) (f : List ι → ι → M) :
    (∑ t, a s t • flagSum a (n+1) t f) = 0 := by
  simp only [flagSum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, haa, zero_smul, Finset.sum_const_zero]

/-- After summation, exactly the last ray face survives, with the sign
opposite to that of the terminal boundary one length earlier. -/
theorem ray_cancel (haa : ∀ s u, ∑ t, a s t * a t u = 0)
    (n : ℕ) (s : ι) (f : List ι → ι → M) :
    flagSum a (n+1) s (rayFaces f) = - ((-1 : R)^n • flagSum a n s (lastFace a f)) := by
  induction n generalizing s f with
  | zero => simp [flagSum, rayFaces, prepend, lastFace]
  | succ n ih =>
    calc
      flagSum a (n+1+1) s (rayFaces f) =
          ∑ t, a s t • (- flagSum a (n+1) t f +
            (-1 : R)^n • flagSum a n t (prepend t (lastFace a f))) := by
        rw [flagSum]
        apply Finset.sum_congr rfl
        intro t _
        change a s t • flagSum a (n+1) t
          (fun p z => - f p z - rayFaces (prepend t f) p z) = _
        simp only [sub_eq_add_neg, flagSum_add, flagSum_neg, ih, neg_neg]
        rfl
      _ = - (∑ t, a s t • flagSum a (n+1) t f) +
          (-1 : R)^n • flagSum a (n+1) s (lastFace a f) := by
        simp only [flagSum, smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.smul_sum, smul_comm ((-1 : R)^n)]
      _ = _ := by rw [skip_first a haa]; simp [pow_succ]

theorem flagSum_productBoundary (n : ℕ) (s : ι) (f : List ι → ι → M) :
    flagSum a n s (productBoundary a f) =
      flagSum a n s (rayFaces f) + (-1 : R)^n • flagSum a n s (lastFace a f) := by
  rw [← flagSum_smul, ← flagSum_add]
  apply flagSum_congr
  intro p z hp _
  simp only [productBoundary, hp]

/-- At a finite truncation only the boundary of the bottom layer remains. -/
theorem truncated_boundary (haa : ∀ s u, ∑ t, a s t * a t u = 0)
    (n : ℕ) (s : ι) (f : List ι → ι → M) :
    (∑ j ∈ Finset.range (n+1), flagSum a j s (productBoundary a f)) =
      (-1 : R)^n • flagSum a n s (lastFace a f) := by
  induction n with
  | zero => simp [flagSum, productBoundary, rayFaces]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, flagSum_productBoundary, ray_cancel a haa]
    simp only [← add_assoc, add_neg_cancel, zero_add]

theorem lastFace_vanishes (rank : ι → ℕ) (hr : ∀ s t, a s t ≠ 0 → rank t < rank s)
    (n : ℕ) (s : ι) (f : List ι → ι → M) (hn : rank s ≤ n) :
    flagSum a n s (lastFace a f) = 0 := by
  induction n generalizing s f with
  | zero =>
    rw [flagSum, lastFace]
    apply Finset.sum_eq_zero
    intro t _
    have ha : a s t = 0 := by
      by_contra ha
      have := hr s t ha
      omega
    rw [ha, zero_smul]
  | succ n ih =>
    rw [flagSum]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ha : a s t = 0
    · rw [ha, zero_smul]
    · have ht : rank t ≤ n := by have := hr s t ha; omega
      change a s t • flagSum a n t (lastFace a (prepend t f)) = 0
      rw [ih t (prepend t f) ht, smul_zero]

/-- The universal flag cancellation. The flags of length zero are included. -/
theorem boundary_sum_zero (rank : ι → ℕ)
    (hr : ∀ s t, a s t ≠ 0 → rank t < rank s)
    (haa : ∀ s u, ∑ t, a s t * a t u = 0)
    (s : ι) (f : List ι → ι → M) :
    (∑ j ∈ Finset.range (rank s + 1), flagSum a j s (productBoundary a f)) = 0 := by
  rw [truncated_boundary a haa, lastFace_vanishes a rank hr _ s f le_rfl, smul_zero]

/-- Algebraic part of the signed identity in the manuscript. In the proposed
application, `T` evaluates a pushed-forward truncated product on a top form.
`f` evaluates its primitive. The local product rule must hold on incident
flags. This theorem does not construct currents or prove that rule. -/
theorem signed_identity (rank : ι → ℕ)
    (hr : ∀ s t, a s t ≠ 0 → rank t < rank s)
    (haa : ∀ s u, ∑ t, a s t * a t u = 0)
    (s : ι) (T f : List ι → ι → M)
    (hprod : ∀ p z, Incident a s p z → T p z = productBoundary a f p z) :
    (∑ j ∈ Finset.range (rank s + 1), flagSum a j s T) = 0 := by
  rw [← boundary_sum_zero a rank hr haa s f]
  apply Finset.sum_congr rfl
  intro j _
  exact flagSum_congr a j s (fun p z _ => hprod p z)

end SharpLN.Flags
