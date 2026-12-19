module

public import PeriodIntrinsic.Pieces

@[expose] public section

/-!
# Integration of the intrinsically specified density
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Filter MeasureTheory Stokes Forms Volumes

open scoped Topology

namespace Atlas

variable {a n m d : ℕ} {A : Atlas a n m} {W : Set (RealSpace a)} {t : RealSpace a}
  {S : Set (RealSpace m)} {ω : Field n m} {g : RealSpace (a+n) → RealSpace m}

theorem Regular.region_eq (h : A.Regular t S) (ht : t ∈ W) (hg : MapsTo (Jet.slice g t) (simplex n) S) :
    A.region (box W (simplex n)) g t = simplex n := by
  ext x
  refine ⟨fun ⟨_,hi⟩ => (mem_box.mp hi.1.1).2,fun hx => ?_⟩
  obtain ⟨i,hi⟩ := h.cover _ (hg hx)
  apply A.first_exists
  refine ⟨i,mem_box.mpr ⟨ht,hx⟩,?_⟩
  rw [initial_append]
  exact hi

theorem Realizes.scalar_ae (hω : A.Realizes t S ω) (h : A.Regular t S) (ht : t ∈ W)
    (hg : MapsTo (Jet.slice g t) (simplex n) S) (hd : Signs (mapGraph (simplex n) (Jet.slice g t)) d)
    (L : ℂ →L[ℝ] ℝ) :
    A.scalar (box W (simplex n)) g L t =ᵐ[volume.restrict (simplex n)]
      fun x => L (density (Jet.slice g t) ω x) := by
  rw [← Measure.restrict_congr_set (interior_simplex_ae n)]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,ae_restrict_of_ae (analytic_ae hd)] with x hx hy
  have hs : ∀ᶠ y in 𝓝 x, y ∈ simplex n := mem_interior_iff_mem_nhds.mp hx
  have hz := interior_subset hx
  have hh : x ∈ A.region (box W (simplex n)) g t := (h.region_eq ht hg).symm ▸ hz
  obtain ⟨i,hi⟩ := hh
  let f : Test S n := ⟨Jet.slice g t,x,hy hz,hs.mono (fun _ h' => hg h')⟩
  have hp : f.atPoint ∈ (A.chart i).patch t := by
    have h' := hi.1.2
    rw [initial_append] at h'
    exact h'
  obtain ⟨e⟩ := h.extension i f.atPoint f.mem hp
  rw [A.scalar_eq _ _ L hi,(A.chart i).piece_eq L t x f.smooth
    (hs.mono (fun _ h' => mem_box.mpr ⟨ht,h'⟩)) f.enters e]
  exact congrArg (fun w : Form n n ℂ => L (w (Cycles.frame n))) (hω.value f hp).symm

theorem Realizes.integral (hω : A.Realizes t S ω) (h : A.Regular t S) (ht : t ∈ W)
    (hg : MapsTo (Jet.slice g t) (simplex n) S) (hd : Signs (mapGraph (simplex n) (Jet.slice g t)) d)
    (hc : ContinuousOn (Jet.slice g t) (simplex n)) (L : ℂ →L[ℝ] ℝ) :
    let V := A.region (box W (simplex n)) g
    let v := A.scalar (box W (simplex n)) g L
    t ∈ convergence V v ∧ Volumes.value V v t = L (simplexIntegral (Jet.slice g t) ω) := by
  have hη : ContinuousOn ω S := fun x hx => (hω.smooth x hx).continuousAt.continuousWithinAt
  have hi := simplex_integrable hd hc (hη.mono hg.image_subset)
  have he := hω.scalar_ae h ht hg hd L
  dsimp only
  unfold Volumes.value convergence
  simp only [mem_ofPred_eq]
  rw [h.region_eq ht hg]
  exact ⟨(L.integrable_comp hi).congr he.symm,(integral_congr_ae he).trans (L.integral_comp_comm hi)⟩

end Atlas

end SharpPeriods.Intrinsic
