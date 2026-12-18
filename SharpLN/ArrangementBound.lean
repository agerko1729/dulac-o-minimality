module

public import SharpLN.PairMatch
public import SharpLN.FaceBounds

/-!
# Uniform fibers on the interior of a regular arrangement

This is a pointwise degree argument for the changing
directions in Lemma 2.1. The analytic hypotheses appear
in `Arrangement`. The lower-dimensional counting input
is `LowerBound`. Only realized open faces count towards
the budget, even if the family of formal words is large.

For each word of length j take the closed region on
which its j ordered cuts vanish and the remaining
labels have the prescribed weak signs. Attach a closed
positive orthant and add the corresponding rays to g.
Their uniform positive speeds and the compact clipping
region make the joint map proper (`ConeFamily`).

Use g as local coordinates on the original patch. Write
A for the signed cuts in these coordinates and V for
the matrix of the ordered rays. The inverse parameters
solve A(y - Vt) = 0. The weight is the sign of
(-1)^j det(DA V), which is locally constant by
transversality (`ConeModels`).

At a point with one extra equality, `TrackPair`
identifies the matching cone. A last ray meets its
parent. At an intermediate zero parameter, exchange
the neighboring cuts, or reverse the sign of a cut
introduced between the two stages. In either case
the other rays agree. The determinant formulas in
`LastSide` and `RaySide` give equal weights on opposite
sides and opposite weights on the same side.

The images with two extra equalities have codimension
at least two (`EdgeDimension`). Along a dense family of
lines missing these images, the signed counts at generic
targets agree locally, even across regular faces. They
vanish below the clipping region (`PairMatch`).
Every length-zero term is positive. Count the remaining
terms by length and realized face, then use openness to
include all target points.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Arrangement

open Set Function Module Filter
open scoped Topology

noncomputable section

variable {I X E : Type*} [DecidableEq I] [Fintype I] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {age : I → ℕ}
  {H : I → X → ℝ} {g : X → E} {d : Finset I → Finset I → E} {l : E →L[ℝ] ℝ}
  (a : Arrangement g age H d l)

abbrev top (_a : Arrangement g age H d l) := (Word.root age).face H

def topMap (x : a.top) := g x.val

omit [Fintype I] [TopologicalSpace X] in
theorem root_face (age : I → ℕ) (H : I → X → ℝ) :
    (Word.root age).face H = {x | ∀ i, age i = 0 → 0 < H i x} := by
  ext x
  have hu : (Word.root age).active 0 = ∅ := by simp [Word.active]
  change (x ∈ (Word.root age).closed H ∧ _) ↔ _
  rw [Word.root_closed,hu]
  exact ⟨fun h i hi => lt_of_le_of_ne (h.1 i hi) (h.2 i hi.le (by simp)).symm,
    fun h => ⟨fun i hi => (h i hi).le,fun i hi _ => (h i (Nat.eq_zero_of_le_zero hi)).ne'⟩⟩

theorem open_top : IsOpen a.top := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hp := hx.1
  rw [top,root_face] at hx ⊢
  apply eventually_all.mpr
  intro i
  by_cases hi : age i = 0
  · exact ((a.cut_cont hp i).tendsto.eventually (lt_mem_nhds (hx i hi))).mono (fun _ h _ => h)
  · exact Eventually.of_forall fun _ h => (hi h).elim

theorem opens : IsOpenMap a.topMap := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let c := a.chart x.val x.prop.1
  have h := (a.open_top.isOpenMap_subtype_val U hU).mem_nhds (mem_image_of_mem _ hx)
  filter_upwards [c.tendsto.eventually h,c.right] with z hz he
  obtain ⟨y,hy,he'⟩ := hz
  exact ⟨y,hy,(congrArg g he').trans he⟩

variable [FiniteDimensional ℝ E] {k F N : ℕ}

theorem generic_bound (hk : finrank ℝ E = k) (hb : LowerBound g age H d k N)
    (hF : ∀ j ≤ k, {u : Word age j | (u.face H).Nonempty}.encard ≤ F)
    (y : E) (hy : y ∉ a.exceptions 1) (hf : (a.imagePoint ⁻¹' {y}).Finite)
    (hz : count a.imagePoint a.mark y = 0) :
    (a.topMap ⁻¹' {y}).encard ≤ ((k+1)*F*N : ℕ) := by
  classical
  let s := hf.toFinset
  let t := s.filter (fun w => w.size = 0)
  let u := s.filter (fun w => 0 < w.size)
  have ht : t.card ≤ u.card := by
    apply a.compare
    simpa only [count,dite_eq_left hf] using hz
  have hu : u.card ≤ (k+1)*F*N := by
    apply a.lower_fibers hk hb hF
    intro w hw
    obtain ⟨hw,hp⟩ := Finset.mem_filter.mp hw
    have he : a.imagePoint w = y := hf.mem_toFinset.mp hw
    have hd : ¬ 1 ≤ w.depth := fun h => hy ⟨w,h,he⟩
    exact ⟨hp,w.depth_zero (by omega),he⟩
  let f (x : a.top) := Track.make (Word.root age) x.val 0 x.prop.1 le_rfl
  have hi : Injective f := fun x y he => Subtype.ext (congrArg Track.x he)
  have hm : MapsTo f (a.topMap ⁻¹' {y}) t := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨hf.mem_toFinset.mpr ?_,rfl⟩
    change g x.val + (Word.root age).rays d 0 = y
    rw [map_zero,add_zero]
    exact hx
  refine (encard_le_encard_of_injOn hm hi.injOn).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.mpr (ht.trans hu)

include a in
/-- The interior of the initial clipping region has at
most (k+1)FN preimages of each target, where F bounds
the number of realized words of any one length and N
bounds each positive-length projected fiber. -/
theorem bound [T2Space X] [SecondCountableTopology X] (hk : finrank ℝ E = k) (hk' : 2 ≤ k)
    (v : E) (hv : l v = 1) (hb : LowerBound g age H d k N)
    (hF : ∀ j ≤ k, {u : Word age j | (u.face H).Nonempty}.encard ≤ F) (y : E) :
    ((Word.root age).face H ∩ g ⁻¹' {y}).encard ≤ ((k+1)*F*N : ℕ) := by
  have hd := a.regular_dense (hk.symm ▸ hk') v hv
  have hh : Dense {z | (a.topMap ⁻¹' {z}).encard ≤ ((k+1)*F*N : ℕ)} :=
    hd.mono (fun z h => a.generic_bound hk hb hF z h.1 h.2.1 h.2.2)
  have hg := fiber_le_of_dense a.opens hh y
  have he : (Word.root age).face H ∩ g ⁻¹' {y} = Subtype.val '' (a.topMap ⁻¹' {y}) :=
    subset_antisymm (fun z h => ⟨⟨z,h.1⟩,h.2,rfl⟩) (by rintro _ ⟨z,h,rfl⟩; exact ⟨z.prop,h⟩)
  rw [he,Subtype.val_injective.encard_image]
  exact hg

end

end SharpLN.FiberDescent.Degree.Arrangement
