module

public import OrdersQuestion
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
open Set 
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

variable {D : Set ℝ} {x y z : ℝ}

/-- Rank is zero-based. It also counts the cuts strictly below a point
lying in a complementary interval. -/
def rank (D : Set ℝ) (x : ℝ) := (D ∩ Iio x).ncard

theorem rank_le (hf : D.Finite) (x : ℝ) : rank D x ≤ D.ncard := ncard_le_ncard inter_subset_left hf

theorem rank_lt (hf : D.Finite) (hx : x ∈ D) : rank D x < D.ncard :=
  ncard_lt_ncard ⟨inter_subset_left,fun h => lt_irrefl x (h hx).2⟩ hf

theorem rank_mono (hf : D.Finite) : Monotone (rank D) :=
  fun _ _ h => ncard_le_ncard (inter_subset_inter_right D (Iio_subset_Iio h)) (hf.subset inter_subset_left)

theorem rank_cut (hf : D.Finite) (hz : z ∈ D) (h₁ : x ≤ z) (h₂ : z < y) : rank D x < rank D y :=
  ncard_lt_ncard ⟨inter_subset_inter_right D (Iio_subset_Iio (h₁.trans h₂.le)),
    fun h => h₁.not_gt (h ⟨hz,h₂⟩).2⟩ (hf.subset inter_subset_left)

theorem rank_inj (hf : D.Finite) : InjOn (rank D) D :=
  (show StrictMonoOn (rank D) D from fun _ hx _ _ h => rank_cut hf hx le_rfl h).injOn

theorem rank_same (h : x ≤ y) (hsub : Ico x y ⊆ Dᶜ) : rank D x = rank D y := by
  have he : D ∩ Iio x = D ∩ Iio y := by
    refine Subset.antisymm (inter_subset_inter_right D (Iio_subset_Iio h)) ?_
    exact fun z hz => ⟨hz.1,lt_of_not_ge fun h' => hsub ⟨h',hz.2⟩ hz.1⟩
  exact congrArg Set.ncard he

variable {A : Type}
def row (S : Set (A × ℝ)) (n : ℕ) := {p ∈ S | rank (fibre S p.1) p.2 = n}

theorem row_unique {S : Set (A × ℝ)} (hf : ∀ a, (fibre S a).Finite) (n : ℕ) (a : A) :
    (fibre (row S n) a).Subsingleton :=
  fun _ hx _ hy => rank_inj (hf a) hx.1 hy.1 (hx.2.trans hy.2.symm)

end Speissegger.AlgebraicSections
