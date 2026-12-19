module

public import PeriodSphere.System
public import PeriodSphere.Chart

@[expose] public section

/-!
# An open parameter domain for a lift of the entire real sphere
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

namespace System

variable {a n q : ℕ} (P : System a n q)

theorem smooth_denom (j : Fin q) : ContDiff ℂ ⊤ (fun z : CSpace a × CSpace (n+1) => P.denom z.1 z.2 j) := by
  apply smooth_eval
  rintro (i|i)
  · exact (contDiff_apply ℂ _ i).comp contDiff_fst
  exact (contDiff_apply ℂ _ i).comp contDiff_snd

theorem smooth_assign (i : Variable a n q) :
    ContDiff ℂ ⊤ (fun z : CSpace a × Point n q => assign z.1 z.2 i) := by
  rcases i with ((i|i)|i)
  · exact (contDiff_apply ℂ _ i).comp contDiff_fst
  · exact (contDiff_apply ℂ _ (Fin.castAdd q i)).comp contDiff_snd
  · exact (contDiff_apply ℂ _ (Fin.natAdd (n+1) i)).comp contDiff_snd

theorem smooth_weight : ContDiff ℂ ⊤ (fun z : CSpace a × Point n q => P.weight z.1 z.2) :=
  smooth_eval _ smooth_assign

theorem smooth_system : ContDiff ℂ ⊤ (fun z : CSpace a × Point n q => P.system z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  simp only [system_eq]
  exact smooth_eval _ smooth_assign

theorem weight_vertical (s : CSpace a) : ContDiff ℂ ⊤ (P.weight s) :=
  P.smooth_weight.comp (f := fun x => (s,x)) (contDiff_const.prodMk contDiff_id)

theorem vertical (s : CSpace a) : ContDiff ℂ ⊤ (P.system s) :=
  P.smooth_system.comp (f := fun x => (s,x)) (contDiff_const.prodMk contDiff_id)

theorem vertical_denom (s : CSpace a) (j : Fin q) : ContDiff ℂ ⊤ (fun y => P.denom s y j) :=
  (P.smooth_denom j).comp (f := fun x => (s,x)) (contDiff_const.prodMk contDiff_id)

def region := {s : CSpace a | ∀ y ∈ sphere n, ∀ j, 0 < (P.denom s (extendReal y) j).re}
def branch : Set (Space a) := read ⁻¹' P.region

theorem region_open : IsOpen P.region := by
  let : CompactSpace (sphere n) := isCompact_iff_compactSpace.mp (compact n)
  let Q := {z : CSpace a × ↥(sphere n) | ∃ j, (P.denom z.1 (extendReal z.2.val) j).re ≤ 0}
  have hc : IsClosed Q := by
    simp only [Q,ofPred_exists]
    refine isClosed_iUnion_of_finite (fun j => ?_)
    have hf := (P.smooth_denom j).continuous
    have hu : Continuous (fun z : CSpace a × ↥(sphere n) => (z.1,extendReal z.2.val)) :=
      continuous_fst.prodMk ((extendReal_continuous _).comp (continuous_subtype_val.comp continuous_snd))
    have hv := hf.comp hu
    have hw := Complex.continuous_re.comp hv
    exact isClosed_le hw continuous_const
  have he : P.region = (Prod.fst '' Q)ᶜ := by
    ext s
    constructor
    · rintro hs ⟨⟨t,y⟩,⟨j,hj⟩,rfl⟩
      exact not_le_of_gt (hs y.val y.2 j) hj
    · exact fun h y hy j => lt_of_not_ge (fun hh => h ⟨(s,⟨y,hy⟩),⟨j,hh⟩,rfl⟩)
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl

theorem branch_open : IsOpen P.branch := P.region_open.preimage (read_continuous a)

end System
end SharpPeriods.Sphere
