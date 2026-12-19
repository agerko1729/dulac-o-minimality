module

public import SharpLN.ProductDilation
public import SharpLN.ChartMember

/-!
# The real charts are parametrized on open rectangles

The real image of each closed counting product is in
the image of an open rectangle. Its complex chart retains
a charged buffer on the dilated product.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.Charts

noncomputable section

open Annular Annular.Refinement

def boxSize (k : ℕ) := FrameChart.format (Dilation.elementary k) k

theorem boxSize_primrec : Primrec boxSize := FrameChart.format_primrec.comp Dilation.elementary_primrec .id

namespace Member

variable {n k : ℕ} {C : Cell n} {δ : ℝ} (U : Member C δ k true)

def source := Dilation.source (product U.axes) U.positive

def box := Dilation.box (product U.axes) U.h

def frame : FrameChart U.source (Annular.Dilation.ratio U.h)
    (C.extend δ).domain (C.extend δ).frame (C.dim + U.p) (boxSize k) :=
  (Dilation.chart (product U.axes) U.positive U.enlarged U.inverse
    (by simpa using U.chart.chain.dim_le)).thenMap U.chart

theorem frame_eq (z) : U.frame.map z = U.chart.map (Dilation.scale U.h z) := rfl

def point (x : RealSpace C.dim) := realCoords (U.frame.map (liftReal x))

theorem in_box {x : RealSpace C.dim} (hx : x ∈ U.box) : liftReal x ∈ U.source.K 1 :=
  (Dilation.in_box (product U.axes) U.positive hx).1

theorem inside {x : RealSpace C.dim} (hx : x ∈ U.box) :
    liftReal x ∈ U.source.P (Annular.Dilation.ratio U.h) :=
  U.source.K_subset_P U.frame.chain.enlarged (U.in_box hx)

theorem real_frame {x : RealSpace C.dim} (hx : x ∈ U.box) : C.realPart (U.frame.map (liftReal x)) := by
  rw [frame_eq]
  apply U.real rfl _ (Dilation.into (product U.axes) U.positive (U.inside hx))
  intro i
  refine ⟨by simp [Dilation.scale, liftReal], fun hi => ?_⟩
  have ht := (Dilation.in_box (product U.axes) U.positive hx).2 i ((mem_euler _ _).mpr hi)
  simpa [Dilation.scale, liftReal] using mul_pos (show 0 < Annular.Dilation.ratio U.h from Real.exp_pos _) ht

theorem point_eq {x : RealSpace C.dim} (hx : x ∈ U.box) : liftReal (U.point x) = U.frame.map (liftReal x) :=
  C.lift_realPart (U.real_frame hx)

theorem real_point {x : RealSpace C.dim} (hx : x ∈ U.box) : U.point x ∈ (C.extend δ).realDomain :=
  (C.extend δ).in_realDomain ((C.realPart_extend δ _).mpr (U.real_frame hx)) (U.frame.into (U.inside hx))

theorem point_lift {y : RealSpace n} (hy : liftReal y ∈ U.image) : ∃ x ∈ U.box, U.point x = y := by
  obtain ⟨v, hv, hr, he⟩ := hy
  obtain ⟨x, hx, heq⟩ := Dilation.lift (product U.axes) U.positive hv (fun i => (hr rfl i).1)
    (fun i hi => (hr rfl i).2 ((mem_euler _ _).mp hi))
  change Dilation.scale _ (liftReal x) = v at heq
  refine ⟨x, hx, ?_⟩
  rw [point, frame_eq, heq, he]
  rfl

end Member

end

end SharpLN.LN.Charts
