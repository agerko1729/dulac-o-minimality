module

public import SharpLN.CompactSeparation
public import SharpLN.StrictMinima

/-!
# Counting samples on a positive part of a zero set

Minimize `f - t * h t` near each of finitely many separated
components, for small positive `t`. On the compact boundary of
each neighborhood either `f` has increased strictly or `h 0`
has dropped strictly. This argument needs no regularity or
finiteness of the components.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Minima

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- Inclusion in the larger space can identify components but
cannot separate points in a single component. -/
theorem enlarge_component {S T : Set X} (hs : S ⊆ T) (x y : S)
    (he : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    ConnectedComponents.mk (⟨x.val, hs x.prop⟩ : T) =
      ConnectedComponents.mk (⟨y.val, hs y.prop⟩ : T) := by
  have h : x.val ∈ connectedComponentIn S y := by
    rw [connectedComponentIn_eq_image y.prop]
    exact ⟨x, ConnectedComponents.coe_eq_coe'.mp he, rfl⟩
  have ht := connectedComponentIn_mono y.val hs h
  rw [connectedComponentIn_eq_image (hs y.prop)] at ht
  obtain ⟨w, hw, heq⟩ := ht
  have hh : w = (⟨x.val, hs x.prop⟩ : T) := Subtype.ext heq
  rw [← hh]
  exact ConnectedComponents.coe_eq_coe'.mpr hw

def tilted (f : X → ℝ) (h : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  f x - t * h t x

theorem barrier {C U : Set X} (hc : IsCompact C) (hu : IsOpen U)
    {f : X → ℝ} (hf : Continuous f) (hn : ∀ y, 0 ≤ f y)
    {h : ℝ → X → ℝ} (hh : Continuous (Function.uncurry h)) {x : X}
    (hx : x ∈ C ∩ U) (h0 : f x = 0)
    (hcut : ∀ y ∈ C ∩ closure U, f y = 0 → h 0 x ≤ h 0 y → y ∈ interior C ∩ U) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ U, IsLocalMin (tilted f h t) y := by
  let B := C ∩ closure U
  let V := interior C ∩ U
  have hk : IsCompact B := hc.inter_right isClosed_closure
  have ho : IsOpen V := isOpen_interior.inter hu
  have sub : V ⊆ B := inter_subset_inter interior_subset subset_closure
  have hx' : x ∈ B := ⟨hx.1, subset_closure hx.2⟩
  have hcont : Continuous (Function.uncurry (tilted f h)) :=
    (hf.comp continuous_snd).sub (continuous_fst.mul hh)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ B \ V, 0 < t → tilted f h t x < tilted f h t y := by
    apply (hk.diff ho).eventually_forall_of_forall_eventually
    intro y hy
    have hcst : Continuous (fun z : ℝ × X => (z.1, x)) := continuous_fst.prodMk continuous_const
    by_cases hfy : f y = 0
    · have hyx : h 0 y < h 0 x := lt_of_not_ge fun ht => hy.2 (hcut y hy.1 hfy ht)
      have hnear : ∀ᶠ z : ℝ × X in 𝓝 (0, y), h z.1 z.2 < h z.1 x :=
        hh.continuousAt.eventually_lt (hh.comp hcst).continuousAt hyx
      filter_upwards [hnear] with z hz ht
      unfold tilted
      exact (sub_lt_sub_left (mul_lt_mul_of_pos_left hz ht) (f x)).trans_le
        (sub_le_sub_right (by rw [h0]; exact hn _) _)
    · have hxy : tilted f h 0 x < tilted f h 0 y := by
        simpa [tilted, h0] using lt_of_le_of_ne (hn y) (Ne.symm hfy)
      have hnear : ∀ᶠ z : ℝ × X in 𝓝 (0, y), tilted f h z.1 x < tilted f h z.1 z.2 :=
        (hcont.comp hcst).continuousAt.eventually_lt hcont.continuousAt hxy
      exact hnear.mono fun _ hz _ => hz
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with t he ht
  have htcont : Continuous (tilted f h t) := hcont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y, hy, hm⟩ := hk.exists_isMinOn ⟨x, hx'⟩ htcont.continuousOn
  have hv : y ∈ V := by
    by_contra hn
    exact (he y ⟨hy, hn⟩ ht).not_ge (hm hx')
  exact ⟨y, hv.2, hm.isLocalMin (mem_of_superset (ho.mem_nhds hv) sub)⟩

/-- Each sampled component has a local minimum of the same tilted
function in its own neighborhood. The controlled compact part of
the level set may depend on the sample. -/
theorem level_sample [T2Space X] [NormalSpace X] {C S : Set X} (hc : IsCompact C)
    {f : X → ℝ} (hf : Continuous f) (hn : ∀ y, 0 ≤ f y)
    {h : ℝ → X → ℝ} (hh : Continuous (Function.uncurry h)) {k : ℕ}
    (x : Fin k → S) (hi : Function.Injective (fun i => ConnectedComponents.mk (x i)))
    (hx : ∀ i, (x i).val ∈ C ∧ f (x i) = 0 ∧ 0 < h 0 (x i))
    (hs : ∀ y ∈ C, f y = 0 → 0 < h 0 y → y ∈ S ∩ interior C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (k : ℕ∞) ≤ {y | IsLocalMin (tilted f h t) y}.encard := by
  classical
  let K := C ∩ {y | f y = 0 ∧ ∃ i, h 0 (x i) ≤ h 0 y}
  have hk : IsCompact K := by
    have hg : Continuous (h 0) := hh.comp (continuous_const.prodMk continuous_id)
    apply hc.inter_right
    rw [ofPred_and, ofPred_exists]
    exact (isClosed_eq hf continuous_const).inter
      (isClosed_iUnion_of_finite fun _ => isClosed_le continuous_const hg)
  have hk' : K ⊆ S ∩ interior C := by
    rintro y ⟨hy, hfy, i, hhy⟩
    exact hs y hy hfy ((hx i).2.2.trans_le hhy)
  let w : Fin k → K := fun i => ⟨x i, (hx i).1, (hx i).2.1, i, le_rfl⟩
  have hwi : Function.Injective (fun i => ConnectedComponents.mk (w i)) := by
    intro i j he
    apply hi
    exact enlarge_component (hk'.trans inter_subset_left) (w i) (w j) he
  obtain ⟨U, hU, hd, hcl⟩ := separate_sample hk w hwi
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ∃ y ∈ U i, IsLocalMin (tilted f h t) y := by
    apply eventually_all.mpr
    intro i
    refine barrier hc (hU i).1 hf hn hh ⟨(hx i).1, (hU i).2⟩ (hx i).2.1 ?_
    intro y hy hfy hhy
    have hy' : y ∈ K := ⟨hy.1, hfy, i, hhy⟩
    exact ⟨(hk' hy').2, hcl i ⟨hy', hy.2⟩⟩
  filter_upwards [he] with t ht
  choose y hy hm using ht
  refine (le_encard_iff_exists_fin_injective _ k).mpr ⟨y, hm, ?_⟩
  intro i j he
  by_contra hn
  exact Set.disjoint_left.mp (hd i j hn) (hy i) (he.symm ▸ hy j)

end SharpLN.Minima
