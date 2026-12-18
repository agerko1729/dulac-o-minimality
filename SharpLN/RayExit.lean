module

public import SharpLN.CompactExit
public import SharpLN.ChainSmooth
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

/-!
# Following a real ray in the image of a square holomorphic system

Cut the source by a compact box. On the inverse image of the
real axis in the distinguished target coordinate, assume the
Jacobian is nonsingular. The inverse function theorem then
provides local advances and prevents collisions. Only the
boundary exits have to be counted.
-/

namespace SharpLN.Annular.Ray

open Set Function Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

abbrev V (ι : Type*) := ι → ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real axis in the distinguished target coordinate. -/
def line (i : ι) (t : ℝ) : V ι := Pi.single i (t : ℂ)

omit [Fintype ι] in
@[simp] theorem line_apply (i : ι) (t : ℝ) : line i t i = t := Pi.single_eq_same _ _

omit [Fintype ι] in
@[simp] theorem line_zero (i : ι) : line i 0 = 0 := by simp [line]

omit [Fintype ι] in
theorem line_cont (i : ι) : Continuous (line i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simpa only [line_apply] using Complex.continuous_ofReal
  · simp only [line, Pi.single_eq_of_ne h]
    exact continuous_const

def trace (F : V ι → V ι) (i : ι) (K : Set (V ι)) : Set (V ι) :=
  {x | x ∈ K ∧ F x = line i (F x i).re}

variable {F : V ι → V ι} {i : ι} {K : Set (V ι)}

omit [Fintype ι] in
theorem compact_trace (hK : IsCompact K) (hF : ContinuousOn F K) :
    IsCompact (trace F i K) := by
  have hr := ((line_cont i).comp (Complex.continuous_re.comp (continuous_apply i))).comp_continuousOn hF
  have hc : IsClosed (trace F i K) := hK.isClosed.isClosed_eq hF hr
  exact hK.of_isClosed_subset hc (fun _ h => h.1)

omit [DecidableEq ι] in
private theorem inverse {x : V ι} (hf : HasStrictFDerivAt F (fderiv ℂ F x) x)
    (hi : Injective (fderiv ℂ F x)) :
    ∃ g : V ι → V ι, g (F x) = x ∧ ContinuousAt g (F x) ∧
      (∀ᶠ y in 𝓝 (F x), F (g y) = y) ∧ ∃ U ∈ 𝓝 x, InjOn F U := by
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ F x) (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have h : HasStrictFDerivAt F (e : V ι →L[ℂ] V ι) x := hf
  let g := h.localInverse F e x
  refine ⟨g, h.localInverse_apply_image, h.localInverse_continuousAt, h.eventually_right_inverse,
    {y | g (F y) = y}, h.eventually_left_inverse, fun y hy z hz he => ?_⟩
  exact hy.symm.trans ((congrArg g he).trans hz)

private def height (x : trace F i K) : ℝ := (F x.val i).re

private theorem local_inj (x : trace F i K) (hf : HasStrictFDerivAt F (fderiv ℂ F x.val) x.val)
    (hi : Injective (fderiv ℂ F x.val)) : ∃ U ∈ 𝓝 x, InjOn height U := by
  obtain ⟨_, _, _, _, U, hu, hj⟩ := inverse hf hi
  refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hu, ?_⟩
  intro y hy z hz he
  exact Subtype.ext (hj hy hz (y.property.2.trans ((congrArg (line i) he).trans z.property.2.symm)))

private theorem advances (x : trace F i K) (hx : K ∈ 𝓝 x.val)
    (hf : HasStrictFDerivAt F (fderiv ℂ F x.val) x.val)
    (hi : Injective (fderiv ℂ F x.val)) : CompactExit.Advances height x := by
  classical
  obtain ⟨g, hg, hc, he, _⟩ := inverse hf hi
  have hx' : F x.val = line i (height x) := x.property.2
  rw [hx'] at hg hc he
  let u := g ∘ line i
  have hu : u (height x) = x.val := hg
  have cu : ContinuousAt u (height x) := hc.comp (line_cont i).continuousAt
  have hK : ∀ᶠ t in 𝓝 (height x), u t ∈ K := cu.preimage_mem_nhds (hu.symm ▸ hx)
  have he' : ∀ᶠ t in 𝓝 (height x), F (u t) = line i t := (line_cont i).continuousAt.eventually he
  let v (t : ℝ) : trace F i K := if h : u t ∈ trace F i K then ⟨u t, h⟩ else x
  have hv : (fun t => (v t).val) =ᶠ[𝓝 (height x)] u := by
    filter_upwards [hK, he'] with t ht ht'
    have hm : u t ∈ trace F i K := ⟨ht, by simp [ht']⟩
    simp only [v, dite_true, hm]
  refine ⟨v, Subtype.ext (hv.self_of_nhds.trans hu), ?_, ?_⟩
  · exact tendsto_subtype_rng.mpr (cu.congr_of_eventuallyEq hv)
  filter_upwards [hv.filter_mono nhdsWithin_le_nhds, he'.filter_mono nhdsWithin_le_nhds] with t h h'
  simp [height, h, h']

/-- Inject a finite sample of zeros into a finite set covering the
boundary of the compact box along the trace. -/
theorem exit {α : Type*} [Finite α] {D : Set (V ι)} (hK : IsCompact K)
    (hf : ∀ x ∈ K, HasStrictFDerivAt F (fderiv ℂ F x) x)
    (hi : ∀ x ∈ trace F i K, Injective (fderiv ℂ F x))
    (hd : D.Finite) (he : ∀ x ∈ trace F i K, x ∉ D → K ∈ 𝓝 x)
    (z : α → V ι) (hz : Injective z) (hmem : ∀ j, z j ∈ K ∧ F (z j) = 0) :
    ∃ y : α → V ι, Injective y ∧ ∀ j, y j ∈ D := by
  let T := trace F i K
  have hcont : ContinuousOn F K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have : CompactSpace T := isCompact_iff_compactSpace.mp (compact_trace hK hcont)
  let D' : Set T := Subtype.val ⁻¹' D
  have ht : Continuous (fun x : T => F x.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hcont.mono (show T ⊆ K from fun _ h => h.1))
  have hc : Continuous (height : T → ℝ) := Complex.continuous_re.comp ((continuous_apply i).comp ht)
  let Z (j : α) : T := ⟨z j, (hmem j).1, by simp [(hmem j).2]⟩
  have hZ : Injective Z := fun _ _ h => hz (congrArg Subtype.val h)
  have ha (x : T) (hx : x ∉ D') : CompactExit.Advances height x :=
    advances x (he _ x.property hx) (hf _ x.property.1) (hi _ x.property)
  obtain ⟨y, hy, hm⟩ := CompactExit.inject_into_exits hc
    (hd.preimage Subtype.val_injective.injOn)
    (fun x _ => local_inj x (hf _ x.property.1) (hi _ x.property))
    (fun x _ => ha x) Z hZ (fun j => by simp [height, Z, (hmem j).2]) (fun j => ha (Z j))
  exact ⟨Subtype.val ∘ y, Subtype.val_injective.comp hy, hm⟩

end

end SharpLN.Annular.Ray
