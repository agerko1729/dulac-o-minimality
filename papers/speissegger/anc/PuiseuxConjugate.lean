module
public import PuiseuxRectangle
public import FixedFlow

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

open Question Dulac.Surface
namespace Rectangle

variable {a b : Plane} {V : Plane → Plane} {x y : Plane}

/-- Under an affine chart map the squared horizontal component gives
a strictly positive change of speed on the domain of the slope. -/
theorem square_speed (p : Plane) (hp : (V p).1 ≠ 0) :
    (V p).1 • V p = (V p).1^2 • InitialValue.velocity (Fixed.slope V) p := by
  apply Prod.ext
  · change (V p).1 * (V p).1 = (V p).1^2 * 1
    ring
  · change (V p).1 * (V p).2 = (V p).1^2 * ((V p).2 / (V p).1)
    field_simp

theorem carry {F G : Plane → Plane} {D E : Set Plane} {g : Plane → Plane}
    {L : Plane →L[ℝ] Plane} {v : Plane → ℝ} (hg : ∀ z, HasFDerivAt g L z)
    (hm : MapsTo g D E) (hc : ContinuousOn v D)
    (hv : ∀ z ∈ D, 0 < v z) (he : ∀ z ∈ D, L (F z) = v z • G (g z))
    (hr : Runs F D x y) : Runs G E (g x) (g y) := by
  obtain ⟨T,η,hT,hi,hf,hd⟩ := hr
  have hη : MapsTo η (Icc 0 T) D := fun t ht => (hd t ht).2
  have hcont : ContinuousOn η (Icc 0 T) :=
    fun t ht => (hd t ht).1.continuousAt.continuousWithinAt
  rw [← hi,← hf]
  refine DulacOmin.runs_of_speed (γ := g ∘ η) hT (hc.comp hcont hη)
    (fun t ht => hv _ (hη ht)) ?_ (hm.comp hη)
  intro t ht
  simpa only [he _ (hη ht),Function.comp_apply] using
    (hg _).comp_hasDerivAt t (hd t ht).1

theorem Good.runs (h : Good a b) (hc : ContinuousOn V (Fixed.region a b V)) :
    Runs (field a b V) (lift a b ⁻¹' Fixed.region a b V) (lower a b x) (lower a b y) ↔
      Runs (InitialValue.velocity (Fixed.slope V)) (Fixed.region a b V) x y := by
  let D := Fixed.region a b V
  let r := fun p => (V p).1^2
  have hv (p) (hp : p ∈ D) : 0 < r p := sq_pos_of_ne_zero hp.2
  have hr : ContinuousOn r D := hc.fst.pow 2
  have hl (z : Plane) : HasFDerivAt (lift a b) (scale (radius a b)) z :=
    (scale _).hasFDerivAt.const_add _
  have hb (z : Plane) : HasFDerivAt (lower a b) (backscale a b) z := by
    unfold lower
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using (backscale a b).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const (center a b))
  constructor
  · intro hf
    have hm : MapsTo (lift a b) (lift a b ⁻¹' D) D := fun _ hz => hz
    have he (z) (hz : z ∈ lift a b ⁻¹' D) : scale (radius a b) (field a b V z) =
        r (lift a b z) • InitialValue.velocity (Fixed.slope V) (lift a b z) := by
      rw [field,h.left,square_speed _ hz.2]
    simpa only [h.lift_lower] using (carry hl hm
      (hr.comp (fun z _ => (hl z).continuousAt.continuousWithinAt) hm)
      (fun z hz => hv _ (hm hz)) he hf)
  intro hf
  have hm : MapsTo (lower a b) D (lift a b ⁻¹' D) := by
    intro z hz
    simpa [h.lift_lower] using hz
  refine carry hb hm (hr.inv₀ fun z hz => (hv z hz).ne') (fun z hz => inv_pos.mpr (hv z hz)) ?_ hf
  intro z hz
  rw [field,h.lift_lower,square_speed _ hz.2,map_smul]
  exact (inv_smul_smul₀ (hv z hz).ne' _).symm

end Rectangle

end Speissegger.Puiseux
