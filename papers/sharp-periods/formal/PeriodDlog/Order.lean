module

public import PeriodGeometry.Model

@[expose] public section

/-!
# A triangular retraction onto a space of linear measurements

Process the measurements in their given order. Change the
retraction only when the next row can distinguish two inputs
indistinguishable by all earlier rows. This gives a triangular
projection even for a redundant list of forms.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset Matrix Set

variable {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℂ)

def Separates (k : Fin p) (u : Space n) : Prop :=
  (∀ i < k, (M *ᵥ u) i = 0) ∧ (M *ᵥ u) k = 1

structure Choice where
  vector : Fin p → Space n
  orthogonal : ∀ k i, i < k → (M *ᵥ vector k) i = 0
  pivot : ∀ k, (∃ u, Separates M k u) → (M *ᵥ vector k) k = 1

theorem choose : Nonempty (Choice M) := by
  have h (k : Fin p) : ∃ v, (∀ i < k, (M *ᵥ v) i = 0) ∧
      ((∃ u, Separates M k u) → (M *ᵥ v) k = 1) := by
    by_cases he : ∃ u, Separates M k u
    · obtain ⟨u, ho, hu⟩ := he
      exact ⟨u, ho, fun _ => hu⟩
    · exact ⟨0, by simp, fun h => (he h).elim⟩
  choose v hv hu using h
  exact ⟨⟨v, hv, hu⟩⟩

namespace Choice

variable {M} (C : Choice M)

def correct (B : Matrix (Fin n) (Fin p) ℂ) (k : Fin p) : Matrix (Fin n) (Fin p) ℂ :=
  Matrix.of fun i j => B i j + ((if j = k then 1 else 0) - (M*B) k j) * C.vector k i

theorem correct_apply (B : Matrix (Fin n) (Fin p) ℂ) (k : Fin p) (x : Space p) :
    C.correct B k *ᵥ x = B *ᵥ x + (x k - (M *ᵥ (B *ᵥ x)) k) • C.vector k := by
  rw [mulVec_mulVec]
  funext i
  simp only [correct, mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [mul_right_comm _ (C.vector k i), ← Finset.sum_mul, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_comm (C.vector k i)]

theorem earlier (B : Matrix (Fin n) (Fin p) ℂ) {i k : Fin p} (hi : i < k) (x : Space p) :
    (M *ᵥ (C.correct B k *ᵥ x)) i = (M *ᵥ (B *ᵥ x)) i := by
  rw [correct_apply, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    C.orthogonal k i hi, smul_zero, add_zero]

theorem restores (B : Matrix (Fin n) (Fin p) ℂ) (k : Fin p) (y : Space n)
    (he : ∀ i < k, (M *ᵥ (B *ᵥ (M *ᵥ y))) i = (M *ᵥ y) i) :
    (M *ᵥ (C.correct B k *ᵥ (M *ᵥ y))) k = (M *ᵥ y) k := by
  let w := y - B *ᵥ (M *ᵥ y)
  have hw (i) : (M *ᵥ w) i = (M *ᵥ y) i - (M *ᵥ (B *ᵥ (M *ᵥ y))) i := by
    unfold w
    rw [mulVec_sub, Pi.sub_apply]
  rw [correct_apply, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, ← hw]
  by_cases hh : (M *ᵥ w) k = 0
  · rw [hh, zero_smul, add_zero]
    exact (sub_eq_zero.mp ((hw k).symm.trans hh)).symm
  have hp : Separates M k (((M *ᵥ w) k)⁻¹ • w) := by
    constructor
    · intro i hi
      rw [mulVec_smul, Pi.smul_apply, hw i, he i hi, sub_self, smul_zero]
    · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hh]
  rw [C.pivot k ⟨_, hp⟩, smul_eq_mul, mul_one, hw]
  abel

end Choice

end SharpPeriods.Dlog
