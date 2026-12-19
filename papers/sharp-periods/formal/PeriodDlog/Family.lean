module

public import PeriodDlog.Residues
public import PeriodDlog.Cover
public import PeriodGeometry.RecursiveCost

@[expose] public section

/-!
# Global graph estimates for flat logarithmic systems on affine arrangements

There is one compact source per ordering of the measurements.
The resulting estimates are simultaneous in the scalar rows
and the real sections of the pulled-back system.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset Set Matrix MvPolynomial SharpPeriods.AlgebraicChart SharpPeriods.Exponential SharpPeriods.Horizontal

variable {n p r b k d : ℕ}

theorem suffix_degree (i : ℕ) : (suffix p i).totalDegree ≤ p := by
  unfold suffix
  refine (totalDegree_finsetProd ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin p, 1 := Finset.sum_le_sum fun j _ => by split <;> simp
    _ = p := by simp

namespace Forms

variable {A : Forms n p} (F : A.Frame) (R : Fin p → Mat r)
  (hf : Horizontal.Flat (A.left R) A.base) (hr : ∀ i, (R i).IsHermitian)

theorem Frame.coordinate_degree (i : Fin (n+1)) : (F.coordinate i).totalDegree ≤ p := by
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  exact suffix_degree _

def Frame.part (h : p ≤ b) : Part (A.ordinary R hf) b where
  n := p
  a := 0
  l := r
  chart := F.chart
  model := F.model R hf
  degrees i := ⟨(F.coordinate_degree i.castSucc).trans h, (F.coordinate_degree _).trans h⟩
  circles := (F.model R hf).circles_of_real (F.real R hf hr)
  compact := F.compact
  isCompact := F.isCompact
  sub := by rw [F.part_eq]; exact F.sub

theorem Frame.part_image (h : p ≤ b) :
    (F.part R hf hr h).image = point F.map '' (F.compact ∩ F.good) := by
  change point F.map '' (F.compact ∩ F.chart.good) = _
  rw [F.good_eq]

abbrev Orders (p : ℕ) := Equiv.Perm (Fin p)

def orderIndex (p : ℕ) : Orders p ≃ Fin p.factorial :=
  Fintype.equivFinOfCardEq (by simp [Orders,Fintype.card_perm])

variable (S : A.Select) (I : Input k n d b) (h : p ≤ b) (hz : MapsTo (baseMap I.map) I.source A.base)

def family : Family (A.ordinary R hf) I p.factorial where
  part i := (frame S ((orderIndex p).symm i)).part R hf hr h
  dense := by
    intro x hx
    obtain ⟨σ,hσ⟩ := cover S _ (hz hx)
    refine subset_closure ⟨hx, Set.mem_iUnion.mpr ⟨orderIndex p σ, ?_⟩⟩
    rwa [Equiv.symm_apply_apply,Frame.part_image]

include hr h hz in
theorem graph_cost (v c : ℕ) :
    ∃ f e, ∀ (Q : Pairing k r v c) (X : RealSpace k → Space r),
      Q.regular I.source → (A.ordinary R hf).RealSolution I.source (baseMap I.map) X →
        Psi ((v+v)+k) (valueGraph I.source (Q.value X)) f e := by
  let T := Classical.choice A.select_exists
  exact (family R hf hr T I h hz).graph_cost v c

end Forms

end SharpPeriods.Dlog
