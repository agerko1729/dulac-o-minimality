module

public import PeriodIntrinsic.Family
public import PeriodIntrinsic.Scalar

@[expose] public section

/-!
# Bounding the individual face integrals on a product family
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating Transport Transport.Flags Chains Counts Charts

open Volumes hiding Fits
open Cycles.Size (Fits height)

variable {a n m d N j : ℕ} {X : Type} [TopologicalSpace X]
  {F : Frame X m} {B : Bundle (RealSpace a) X}
  {W U : Set (RealSpace a)} {T : Triangulation B W} (R : T.Realization m d)
  {Y : Set T.K} {S : RealSpace a → Set X} {A : Atlas a n m}

theorem face_scalar (hr : R.coordinates = F.map) (hA : A.Bounded N j) (hu : U ⊆ W)
    (hs : ∀ t ∈ U, A.Regular t (F.map '' S t))
    (hy : ∀ t ht, ∀ x ∈ Y, (underlying (T.inFiber t ht) x).val ∈ S t)
    (ha : Fits N j a) (hn : Fits N j n) (hm : Fits N j m) (hd : Fits N j d)
    (σ : pieces T.K n) (hσ : σ.val ∈ within Y n) (L : ℂ →L[ℝ] ℝ) :
    Scalar U (fun t => L (R.data (A.form F S) t σ.val)) (upper (j+44) N) := by
  let g := sliceMap (entry σ) R.map
  have hp : j ≤ j+2 := by omega
  have hv := graph_slice (entry_poly σ) (fun _ hx => R.contains (entry_mem σ hx)) R.graph
  have hb : Fits N (j+2) (n+1+d) := ((hn.add (Size.Fits.one N)).add hd).widen (by omega)
  have hg : Low N (j+2) (· ∈ mapGraph (box W (simplex n)) g) := Low.of_signs hv hb
  refine (hA.widen hp).simplex L hg (ha.widen hp) (hn.widen hp) (hm.widen hp) hu (fun t ht => ?_)
  let h := hu ht
  refine ⟨F.map '' S t,_,hs t ht,(hs t ht).realizes,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hY,he⟩ := R.coordinates_mem σ hσ t h (mem_image_of_mem _ hx)
    refine ⟨_,hy t h _ hY,?_⟩
    rw [← he,← hr]
    rfl
  · apply (sample_continuous ((R.toAmbient t h).comp σ.val)).congr
    intro x hx
    unfold g
    rw [slice_apply,sample,asDelta_mem hx,ContinuousMap.comp_apply]
    exact (R.at_simplex σ t h ⟨x,hx⟩).symm
  · rw [R.data_eq _ σ t h,Atlas.form_eq]

end SharpPeriods.Intrinsic
