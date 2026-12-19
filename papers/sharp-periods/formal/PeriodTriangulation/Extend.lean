module

public import PeriodTriangulation.Chart
public import PeriodTriangulation.Stack

@[expose] public section

/-!
# Extending a lower-dimensional chart

After the lower chart makes ties and signs constant
on open faces, the continuous stack gives an
embedding compatible with each original test.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open MvPolynomial

variable {a m d : ℕ} {s : Finset (RPoly (a+(m+1)))} {W : Set (RealSpace a)}
  {C : Chart W m} {c : Sheet m s d}

structure Extension (C : Chart W m) (c : Sheet m s d) where
  point : W
  guard : W ⊆ c.valid
  labels : ∀ e, C.Respects (c.signRegion e)

namespace Extension

variable (E : Extension C c)

def coordinates (x : W × C.shape) : c.base :=
  ⟨C.total x,by simpa only [Sheet.base,mem_ofPred_eq,Chart.total,initial_append] using E.guard x.1.2⟩

theorem coordinates_continuous : Continuous E.coordinates := C.total_continuous.subtype_mk _

theorem pattern {x y : W × C.shape} (he : support x.2.val = support y.2.val) :
    c.Pattern (E.coordinates x) (E.coordinates y) := fun e => E.labels e x y he

def heights := c.heights.pull E.coordinates_continuous

theorem aligned : E.heights.ConstantTies := fun _ _ he => (E.pattern he).ties

abbrev shape := E.heights.nodes E.point C.down

def transform : W × E.shape ≃ₜ (W × C.shape) × line :=
  E.heights.stack E.point C.down C.sub E.aligned

theorem slot (x : W × E.shape) : (E.transform x).1.1 = x.1 := rfl

theorem lower (x : W × E.shape) : (E.transform x).1.2.val = blend (rowSum x.2.val) := rfl

def run (x : W × E.shape) := c.axis.tilt (C.map (E.transform x).1) (E.transform x).2.val

theorem high (x : W × E.shape) : c.axis.high (E.run x) = (E.transform x).2.val := c.axis.high_tilt _ _

theorem low (x : W × E.shape) : c.axis.low (E.run x) = C.map (E.transform x).1 := c.axis.low_tilt _ _

theorem continuous : Continuous E.run := by
  have hl := C.continuous.comp (continuous_fst.comp E.transform.continuous)
  have hr := continuous_subtype_val.comp (continuous_snd.comp E.transform.continuous)
  exact c.axis.continuous.comp (hl.prodMk hr)

theorem injective (x y : W × E.shape) (hw : x.1 = y.1) (he : E.run x = E.run y) : x = y := by
  have hh := congrArg c.axis.high he
  have hl := congrArg c.axis.low he
  rw [high,high] at hh
  rw [low,low] at hl
  apply E.transform.injective
  exact Prod.ext (C.inj _ _ hw hl) (Subtype.ext hh)

theorem cover (w : W) (y : RealSpace (m+1)) (hy : y ∈ cube (m+1)) :
    ∃ x, E.run (w,x) = y := by
  obtain ⟨z,hz⟩ := C.covers w _ (c.axis.low_mem hy)
  obtain ⟨⟨u,x⟩,hx⟩ := E.transform.surjective ((w,z),⟨_,c.axis.high_mem hy⟩)
  have he : u = w := congrArg (fun z => z.1.1) hx
  subst u
  exact ⟨x,by rw [run,hx,hz,c.axis.tilt_inverse]⟩

def upper : Chart W (m+1) where
  V := Node (Face C.V) c.order
  shape := E.shape
  sub _ hx := hx.1
  down := Heights.downward (core_downward _)
  map := E.run
  continuous := E.continuous
  inj := E.injective
  covers := E.cover

theorem total (x : W × E.shape) : E.upper.total x =
    c.axis.place (E.coordinates (E.transform x).1).val (E.transform x).2.val := by
  change Fin.append x.1.val (E.run x) = c.axis.place (C.total _) _
  rw [Chart.total,Axis.place_append,slot,run]

theorem respects (p : RPoly (a+(m+1))) (hp : p ∈ s) : E.upper.Respects {z | 0 < eval z p} := by
  change ∀ x y : W × E.shape, support x.2.val = support y.2.val →
    (0 < eval (E.upper.total x) p ↔ 0 < eval (E.upper.total y) p)
  intro x y he
  rw [total,total]
  have h := E.pattern (E.heights.stack_support E.point C.down C.sub E.aligned he)
  obtain ⟨i,hi,hx,hy,hl,hr⟩ := E.heights.stack_band E.point C.down C.sub E.aligned he
  exact h.sign hi hx hy hl hr hp

end Extension


end SharpPeriods.Triangulating
