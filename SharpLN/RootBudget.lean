module

public import SharpLN.RootTest
public import SharpLN.RootPersistence
import Mathlib.Tactic.Linarith

/-!
# One projection step for a polynomial family

Vanishing data alone determine the degree, nullification and
distinct complex root count of the specialized polynomial.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Polynomial Set

noncomputable section

variable {σ : Type*} {d L : ℕ} {x y : σ → ℝ} {p : Family σ}

def survey (p : Family σ) (d : ℕ) : Finset (Base σ) := by
  classical
  exact (Finset.range (d+1)).image p.coeff ∪ (Finset.range (d+1)).image (fun j => test p d (j+1))

theorem survey_card (p : Family σ) (d : ℕ) : (survey p d).card ≤ 2*(d+1) := by
  classical
  unfold survey
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
    Finset.card_image_le).trans_eq ?_)
  simp [two_mul]

theorem survey_degree (hp : ∀ i, (p.coeff i).totalDegree ≤ L) {q : Base σ} (h : q ∈ survey p d) :
    q.totalDegree ≤ 4*(d+1)*L := by
  classical
  simp only [survey, Finset.mem_union, Finset.mem_image, Finset.mem_range] at h
  rcases h with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
  · exact (hp _).trans (Nat.le_mul_of_pos_left _ (by omega))
  · exact (test_degree p hp).trans (Nat.mul_le_mul_right _ (by omega))

def Same (s : Finset (Base σ)) (x y : σ → ℝ) : Prop :=
  ∀ q ∈ s, MvPolynomial.eval x q = 0 ↔ MvPolynomial.eval y q = 0

theorem Same.symm {s : Finset (Base σ)} (h : Same s x y) : Same s y x :=
  fun q hq => (h q hq).symm

theorem Same.mono {s t : Finset (Base σ)} (h : Same s x y) (ht : t ⊆ s) : Same t x y :=
  fun q hq => h q (ht hq)

def specialize (p : Family σ) (x : σ → ℝ) := p.map (point x)

theorem Same.coeff (h : Same (survey p d) x y) (hd : p.natDegree ≤ d) (j : ℕ) :
    (specialize p x).coeff j = 0 ↔ (specialize p y).coeff j = 0 := by
  classical
  by_cases hj : j ≤ d
  · have hm : p.coeff j ∈ survey p d :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    simpa [specialize, point] using h _ hm
  · simp [specialize, coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp hj))]

theorem Same.null (h : Same (survey p d) x y) (hd : p.natDegree ≤ d) :
    specialize p x = 0 ↔ specialize p y = 0 := by
  simp only [Polynomial.ext_iff, coeff_zero, h.coeff hd]

theorem Same.degree (h : Same (survey p d) x y) (hd : p.natDegree ≤ d) :
    (specialize p x).natDegree = (specialize p y).natDegree := by
  apply le_antisymm <;> rw [natDegree_le_iff_coeff_eq_zero]
  · exact fun j hj => (h.coeff hd j).mpr (coeff_eq_zero_of_natDegree_lt hj)
  · exact fun j hj => (h.coeff hd j).mp (coeff_eq_zero_of_natDegree_lt hj)

private theorem count_le (h : Same (survey p d) x y) (hd : p.natDegree ≤ d) :
    (specialize p x).roots.toFinset.card ≤ (specialize p y).roots.toFinset.card := by
  classical
  by_cases hx : specialize p x = 0
  · simp [hx]
  have hy := (h.null hd).not.mp hx
  let j := (specialize p y).roots.toFinset.card
  have hj : j ≤ d := (distinct_le_degree _).trans (natDegree_map_le.trans hd)
  have hm : test p d (j+1) ∈ survey p d :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  have hz := (h _ hm).mpr ((test_zero p y hd (Nat.succ_pos j) hy).mpr (Nat.lt_succ_self j))
  exact Nat.le_of_lt_succ ((test_zero p x hd (Nat.succ_pos j) hx).mp hz)

theorem Same.count (h : Same (survey p d) x y) (hd : p.natDegree ≤ d) :
    (specialize p x).roots.toFinset.card = (specialize p y).roots.toFinset.card :=
  le_antisymm (count_le h hd) (count_le h.symm hd)

end
end SharpLN.Delineation
