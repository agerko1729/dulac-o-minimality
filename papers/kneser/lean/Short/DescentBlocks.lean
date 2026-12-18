import Short.DescentTriangular

/-!
# Substitution by a unit lower triangular matrix on each block

The chosen block changes by the entries strictly below the diagonal.
Every other variable, including every retained variable, is fixed.
-/

noncomputable section

open MvPolynomial
open scoped Classical

namespace Short.Descent

variable {R B K : Type*} [CommRing R] (d : B → ℕ)

abbrev Index (K : Type*) := (Σ b : B, Fin (d b)) ⊕ K
abbrev Entries := (b : B) → Fin (d b) → Fin (d b) → R

def Wt (i : B) : Index d K → ℕ
  | Sum.inl ⟨b, r⟩ => if i = b then r.val + 1 else 0
  | Sum.inr _ => 0

def entryDelta (A : Entries (R := R) d) (i : B) :
    Index d K → MvPolynomial (Index d K) R
  | Sum.inl ⟨b, r⟩ =>
    if i = b then ∑ s ∈ Finset.Iio r, C (A b r s) * X (Sum.inl ⟨b, s⟩) else 0
  | Sum.inr _ => 0

def blockMap (A : Entries (R := R) d) (i : B) :
    MvPolynomial (Index d K) R →ₐ[R] MvPolynomial (Index d K) R :=
  aeval (fun x => X x + entryDelta d A i x)

theorem blockMap_lowersVariables (A : Entries (R := R) d) :
    LowersVariables (Wt d) (blockMap (K := K) d A) := by
  intro i x a ha
  rw [blockMap, aeval_X, add_sub_cancel_left] at ha
  rcases x with ⟨b, r⟩ | k
  · by_cases he : i = b
    · subst b
      simp only [entryDelta, ↓reduceIte, mem_support_iff, coeff_sum] at ha
      obtain ⟨s, hs, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      have hh (j : B) :
          Finsupp.weight (Wt d j) a = Wt d j (Sum.inl ⟨i, s⟩ : Index d K) :=
        ((isWeightedHomogeneous_X R (Wt d j) (Sum.inl ⟨i, s⟩ : Index d K)).C_mul
          (A i r s)) ha'
      constructor
      · rw [hh]
        simpa [Wt] using (Finset.mem_Iio.mp hs)
      · intro j hj
        simp [hh j, Wt, hj]
    · simp [entryDelta, he] at ha
  · simp [entryDelta] at ha

theorem blockMap_lowers (A : Entries (R := R) d) :
    Lowers (Wt d) (fun i p => blockMap (K := K) d A i p) :=
  (blockMap_lowersVariables d A).lowers

theorem blockMap_orbit_stabilizes [Fintype B] (A : Entries (R := R) d)
    (pick : ℕ → B) (hrecur : ∀ i n, ∃ m ≥ n, pick m = i)
    {p : MvPolynomial (Index d K) R} (hp : p ≠ 0) :
    ∃ N f, f ≠ 0 ∧ (∀ n ≥ N, orbit (Wt d) (fun i p => blockMap d A i p) pick p n = f) ∧
      ∀ i, IsWeightedHomogeneous (Wt d i) f (weightedTotalDegree (Wt d i) f) ∧
        blockMap d A i f = f :=
  orbit_stabilizes (blockMap_lowers d A) pick hrecur hp

end Short.Descent
