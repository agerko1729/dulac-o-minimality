module

public import SharpLN.CutWords
public import SharpLN.RaySide
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The finite disjoint family of closed cones

The compact clipping region bounds the initial height.
Positive ray speeds make the joint map proper.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Filter Function Module
open scoped Topology

noncomputable section

variable {I X E : Type*} [DecidableEq I] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {age : I → ℕ} {n : ℕ} (u : Word age n)
  {g : X → E} {d : Finset I → Finset I → E} {l : E →L[ℝ] ℝ} {H : I → X → ℝ}

abbrev Index (age : I → ℕ) := Σ n : ℕ, Word age n

instance word_finite [Finite I] : Finite (Word age n) :=
  Finite.of_injective (fun u => (u.pick,u.neg)) (fun u _ h => u.eq_of (congrArg Prod.fst h) (congrArg Prod.snd h))

instance index_finite [Fintype I] : Finite (Index age) := by
  have hi (i : Index age) : i.1 < Fintype.card I+1 := by
    simpa using Nat.lt_succ_of_le (Fintype.card_le_of_injective i.2.pick i.2.unique)
  let f (i : Index age) : Σ n : Fin (Fintype.card I+1), Word age n.val := ⟨⟨i.1,hi i⟩,i.2⟩
  exact Finite.of_injective f (fun i j h => congrArg (fun t => (⟨t.1.val,t.2⟩ : Index age)) h)

def Word.domain (H : I → X → ℝ) := (u.closed H) ×ˢ Ici (0 : Params n)

abbrev Track (age : I → ℕ) (H : I → X → ℝ) := Σ i : Index age, (i.2.domain H)

namespace Arrangement

variable (a : Arrangement g age H d l)

def imagePoint (_a : Arrangement g age H d l) (x : Track age H) : E :=
  restrictPush g (x.1.2.rays d) (x.1.2.domain H) x.2

def localCuts (u : Word age n) (x : X) (hx : x ∈ u.closed H) :=
  u.cuts H ∘ (a.chart x (u.to_root H hx)).inv

def mark (w : Track age H) : ℤ :=
  weight (fderiv ℝ (a.localCuts w.1.2 w.2.val.1 w.2.prop.1) (g w.2.val.1)) (w.1.2.rays d)

variable {x : X}

include a in
theorem cut_cont (hx : x ∈ (Word.root age).closed H) (i : I) : ContinuousAt (H i) x := by
  let c := a.chart x hx
  have he : (H i ∘ c.inv) ∘ g =ᶠ[𝓝 x] H i := c.left.mono (fun _ h => congrArg (H i) h)
  exact ((a.smooth x hx i).continuousAt.comp c.forward).congr_of_eventuallyEq he.symm

include a in
theorem signed_cont (u : Word age n) (hx : x ∈ (Word.root age).closed H) (i : I) :
    ContinuousAt (u.signed H i) x := by
  change ContinuousAt (fun y => u.signed H i y) x
  by_cases hi : i ∈ u.neg
  · simp only [Word.signed,hi,↓reduceIte]
    exact (a.cut_cont hx i).neg
  · simpa only [Word.signed,hi,↓reduceIte] using a.cut_cont hx i

theorem cuts_smooth (u : Word age n) (hx : x ∈ u.closed H) :
    ContDiffAt ℝ 1 (a.localCuts u x hx) (g x) := by
  apply contDiffAt_pi.mpr
  intro j
  have h := a.smooth x (u.to_root H hx) (u.pick j)
  by_cases hi : u.pick j ∈ u.neg
  · simpa only [localCuts,comp_apply,Word.cuts,Word.signed,hi,↓reduceIte] using h.neg
  · simpa only [localCuts,comp_apply,Word.cuts,Word.signed,hi,↓reduceIte,Function.comp_def] using h

include a in
theorem compact_word (u : Word age n) : IsCompact (u.closed H) := by
  let T := (Word.root age).closed H
  let _ := isCompact_iff_compactSpace.mp a.compact
  have h (i : I) : Continuous (fun x : T => u.signed H i x.val) :=
    continuous_iff_continuousAt.mpr fun x => (a.signed_cont u x.prop i).comp continuous_subtype_val.continuousAt
  have hh : IsClosed {x : T | x.val ∈ u.closed H} := by
    have he : {x : T | x.val ∈ u.closed H} =
        {x | (fun j => u.signed H (u.pick j) x.val) = 0} ∩ ⋂ (i) (_ : age i ≤ n), {x | 0 ≤ u.signed H i x.val} := by
      ext z; simp [Word.closed,Word.cuts,funext_iff]
    rw [he]
    exact (isClosed_eq (continuous_pi (fun i => h _)) continuous_const).inter
      (isClosed_iInter (fun i => isClosed_iInter (fun _ => isClosed_le continuous_const (h i))))
  have he : Subtype.val '' {x : T | x.val ∈ u.closed H} = u.closed H :=
    subset_antisymm (by rintro _ ⟨z,hz,rfl⟩; exact hz) (fun z hz => ⟨⟨z,u.to_root H hz⟩,hz,rfl⟩)
  rw [← he]
  exact hh.isCompact.image continuous_subtype_val

include a in
theorem compact_push (u : Word age n) : Continuous (restrictPush g (u.rays d) (u.domain H)) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((a.chart _ (u.to_root H x.prop.1)).forward.comp (f := fun x : u.domain H => x.val.1) continuous_subtype_val.fst.continuousAt).add
      ((u.rays d).continuous.continuousAt.comp (f := fun x : u.domain H => x.val.2) continuous_subtype_val.snd.continuousAt)

include a in
theorem lower_top : ∃ b, ∀ x ∈ (Word.root age).closed H, b ≤ l (g x) := by
  have h : ContinuousOn (l ∘ g) ((Word.root age).closed H) :=
    fun x hx => (l.continuous.continuousAt.comp (a.chart x hx).forward).continuousWithinAt
  obtain ⟨b,hb⟩ := (a.compact.image_of_continuousOn h).bddBelow
  exact ⟨b,fun x hx => hb (mem_image_of_mem _ hx)⟩

include a in
theorem heights (u : Word age n) (x : u.domain H) :
    l (g x.val.1) ≤ l (restrictPush g (u.rays d) (u.domain H) x) ∧
      ∀ i, x.val.2 i / 2 ≤ l (restrictPush g (u.rays d) (u.domain H) x) - l (g x.val.1) := by
  have hi (i) := a.positive _ u i ⟨_,x.prop.1⟩
  have hp (i) : 0 ≤ x.val.2 i := x.prop.2 i
  have ht (i) : x.val.2 i / 2 ≤ x.val.2 i * l (u.ray d i) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hi i) (hp i)
  have hv (i) : 0 ≤ x.val.2 i * l (u.ray d i) := (div_nonneg (hp i) (by norm_num)).trans (ht i)
  simp only [restrictPush,push,Word.rays_apply,map_add,map_sum,map_smul,smul_eq_mul,add_sub_cancel_left]
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hv i)),fun i =>
    (ht i).trans (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i))⟩

theorem lower_image : ∃ b, ∀ x, b ≤ l (a.imagePoint x) := by
  obtain ⟨b,hb⟩ := a.lower_top
  exact ⟨b,fun x => (hb _ (x.1.2.to_root H x.2.prop.1)).trans (a.heights _ x.2).1⟩

include a in
theorem truncated (u : Word age n) (M : ℝ) :
    IsCompact {x : u.domain H | ∀ i, x.val.2 i ≤ M} := by
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' {x : u.domain H | ∀ i, x.val.2 i ≤ M} =
      u.closed H ×ˢ Icc 0 (fun _ => M) := by
    ext z
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨x.prop.1,x.prop.2,hx⟩,
      fun h => ⟨⟨z,h.1,h.2.1⟩,h.2.2,rfl⟩⟩
  rw [he]
  exact (a.compact_word u).prod isCompact_Icc

theorem proper [Fintype I] : IsProperMap a.imagePoint := by
  have hc : Continuous a.imagePoint := continuous_sigma (fun i => a.compact_push i.2)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,?_⟩
  intro K hK
  obtain ⟨b,hb⟩ := a.lower_top
  obtain ⟨t,ht⟩ := (hK.image l.continuous).bddAbove
  let M := 2*(t-b)
  let U := fun i : Index age => {x : i.2.domain H | ∀ j, x.val.2 j ≤ M}
  let f := fun (i : Index age) (x : i.2.domain H) => (⟨i,x⟩ : Track age H)
  have hv : IsCompact (⋃ i, f i '' U i) :=
    isCompact_iUnion (fun i => (a.truncated _ M).image (continuous_sigmaMk (σ := fun i : Index age => ↥(i.2.domain H)) (i := i)))
  refine hv.of_isClosed_subset (hK.isClosed.preimage hc) ?_
  rintro ⟨i,x⟩ hx
  refine mem_iUnion_of_mem i ⟨x,?_,rfl⟩
  have hlo := hb _ (i.2.to_root H x.prop.1)
  have hhi : l (restrictPush g (i.2.rays d) (i.2.domain H) x) ≤ t := ht (mem_image_of_mem _ hx)
  intro j
  unfold M
  linarith [(a.heights i.2 x).2 j]

end Arrangement

end

end SharpLN.FiberDescent.Degree
