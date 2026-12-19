module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section

/-!
# Quadratic regularization on a compact convex set

Take the infimum with a positive quadratic penalty,
then the supremum with twice that penalty. Keeping
both optimizations on the fixed compact set makes
the description finite and semialgebraic.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open Set Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Body (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  S : Set E
  compact : IsCompact S
  convex : Convex ℝ S
  nonempty : S.Nonempty
  g : C(S,ℝ)

namespace Body

variable (B : Body E) (t : ℝ) (x z : E)

def penalty (y : B.S) := B.g y + t*‖z-y.val‖^2

def lower := sInf (B.penalty t z '' univ)

def score := B.lower t z - 2*t*‖z-x‖^2

def candidate (y : B.S) := B.penalty t z y - 2*t*‖z-x‖^2

theorem continuous_lower : Continuous (B.lower t) := by
  let : CompactSpace B.S := isCompact_iff_compactSpace.mp B.compact
  apply isCompact_univ.continuous_sInf
  change Continuous (fun w : E × B.S => B.g w.2 + t*‖w.1-w.2.val‖^2)
  fun_prop

theorem continuous_score : Continuous (B.score t x) := by
  unfold score
  exact (B.continuous_lower t).sub (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))

theorem optimal : ∃ y, B.lower t z = B.penalty t z y ∧ ∀ v, B.lower t z ≤ B.penalty t z v := by
  let : CompactSpace B.S := isCompact_iff_compactSpace.mp B.compact
  let : Nonempty B.S := B.nonempty.to_subtype
  have hf : Continuous (B.penalty t z) := by unfold penalty; fun_prop
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  have h : IsLeast (B.penalty t z '' univ) (B.penalty t z y) :=
    ⟨⟨y,mem_univ _,rfl⟩,by rintro _ ⟨v,_,rfl⟩; exact hy (mem_univ _)⟩
  exact ⟨y,h.csInf_eq,fun v => h.csInf_eq.le.trans (hy (mem_univ v))⟩

theorem score_le (y : B.S) : B.score t x z ≤ B.candidate t x z y :=
  sub_le_sub_right ((B.optimal t z).choose_spec.2 y) _

theorem score_eq : ∃ y, B.score t x z = B.candidate t x z y := by
  obtain ⟨y,hy,_⟩ := B.optimal t z
  exact ⟨y,by rw [score,candidate,hy]⟩

theorem maximum : ∃ z ∈ B.S, ∀ w ∈ B.S, B.score t x w ≤ B.score t x z :=
  B.compact.exists_isMaxOn B.nonempty (B.continuous_score t x).continuousOn

def point := (B.maximum t x).choose

theorem point_mem : B.point t x ∈ B.S := (B.maximum t x).choose_spec.1

def value := B.score t x (B.point t x)

theorem score_max (hz : z ∈ B.S) : B.score t x z ≤ B.value t x := (B.maximum t x).choose_spec.2 z hz

theorem characterize (u : ℝ) :
    u = B.value t x ↔ (∃ z ∈ B.S, ∀ y, u ≤ B.candidate t x z y) ∧
      ∀ z ∈ B.S, ∃ y, B.candidate t x z y ≤ u := by
  constructor
  · rintro rfl
    refine ⟨⟨_,B.point_mem t x,fun y => B.score_le t x _ y⟩,fun z hz => ?_⟩
    obtain ⟨y,hy⟩ := B.score_eq t x z
    exact ⟨y,hy.symm.le.trans (B.score_max t x z hz)⟩
  · rintro ⟨⟨z,hz,hz'⟩,h⟩
    obtain ⟨y,hy⟩ := B.score_eq t x z
    obtain ⟨v,hv⟩ := h _ (B.point_mem t x)
    exact le_antisymm ((hz' y).trans (hy.symm.le.trans (B.score_max t x z hz)))
      ((B.score_le t x _ v).trans hv)

end Body


end SharpPeriods.Stokes
