module

public import SharpLN.RefinedCover
public import SharpLN.LogApproximationCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Products of axis charts

Refined boxes carry a uniform log-modulus approximation for
every nonzero polynomial output of the old chain. The slope
is zero on coordinates which have become ordinary.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Refinement

noncomputable section

open Set Deep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → Axis)

def inner : Axis → ℝ
  | none => 0
  | some E => E.inner

def product : Product ι where
  euler := Finset.univ.filter fun i => (e i).isSome
  inner i := inner (e i)
  nonneg i _ := by cases e i with | none => exact le_rfl | some E => exact E.inner_bounds.1
  le_one i _ := by cases e i with | none => exact zero_le_one | some E => exact E.inner_bounds.2.le

omit [DecidableEq ι] in
@[simp] theorem mem_euler (i : ι) : i ∈ (product e).euler ↔ (e i).isSome := by simp [product]

omit [DecidableEq ι] in
theorem count_iff (z : ι → ℂ) : z ∈ (product e).K 1 ↔ ∀ i, z i ∈ count (e i) := by
  constructor
  · intro hz i
    refine ⟨hz.1 i, fun E he => ?_⟩
    simpa [product, inner, he] using hz.2 i (by simp [he])
  · intro hz
    refine ⟨fun i => (hz i).1, fun i hi => ?_⟩
    cases he : e i with
    | none => simp [he] at hi
    | some E => simpa [product, inner, he] using (hz i).2 E he

omit [DecidableEq ι] in
theorem buffer_iff (R : ℝ) (z : ι → ℂ) : z ∈ (product e).P R ↔ ∀ i, z i ∈ buffer (e i) R := by
  constructor
  · intro hz i
    refine ⟨hz.1 i, fun E he => ?_⟩
    simpa [product, inner, he] using hz.2 i (by simp [he])
  · intro hz
    refine ⟨fun i => (hz i).1, fun i hi => ?_⟩
    cases he : e i with
    | none => simp [he] at hi
    | some E => simpa [product, inner, he] using (hz i).2 E he

theorem frame (z : ι → ℂ) (i : ι) : (product e).frame z i = weight (e i) (z i) := by
  simp only [Product.frame, mem_euler, weight]

abbrev Box (D : ℝ) := ∀ i, Map D (e i)

variable {e} {D β R h : ℝ} (T : Box e D)

def axes (i : ι) := (T i).source
def source := product (axes T)
def apply (β : ℝ) (z : ι → ℂ) (i : ι) := (T i).apply β (z i)

def regions (β : ℝ) := fun i => (T i).region β

omit [DecidableEq ι] in
theorem image (hb : 0 < β) (hh : h ≤ 1) (hh' : Real.exp h ≤ 2)
    {z : ι → ℂ} (hz : z ∈ (source T).P (Real.exp h)) :
    apply T β z ∈ univ.pi (regions T β) :=
  fun i _ => (T i).image hb hh hh' ((buffer_iff _ _ z).mp hz i)

omit [DecidableEq ι] in
theorem within (hd : 0 < D) (hb : 0 ≤ β) (hR : 1 + 2 * β < R) (hl : 1 < R * (1 - 2 * β)) :
    univ.pi (regions T β) ⊆ (product e).P R :=
  fun _ hz => (buffer_iff _ _ _).mpr fun i => (T i).within hd hb hR hl (hz i (mem_univ _))

theorem boxes {B L : ℕ} (hB : 2 ≤ B) (V : ι → Set ℂ) (hV : ∀ i, V i ⊆ count (e i)) :
    ∃ S : Finset (Box e L), S.card ≤ cost L B ^ Fintype.card ι ∧
      ((∀ i z, z ∈ V i → realAt (e i) z) → ∀ T ∈ S, ∀ i, (T i).real) ∧
      ∀ z ∈ univ.pi V, ∃ T ∈ S, z ∈ apply T (scale B) '' (source T).K 1 := by
  classical
  choose s hs hr hc using fun i => axis_cover (e i) (D := L) hB (V i) (hV i)
  let S := Fintype.piFinset s
  refine ⟨S, ?_, ?_, ?_⟩
  · change (Fintype.piFinset s).card ≤ _
    rw [Fintype.card_piFinset]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => hs i)
  · exact fun h T hT i => hr i (h i) (T i) (Fintype.mem_piFinset.mp hT i)
  · intro z hz
    choose T hT v hv he using fun i => hc i (z i) (hz i (mem_univ _))
    exact ⟨T, Fintype.mem_piFinset.mpr hT, v, (count_iff _ _).mpr hv, funext he⟩

theorem data {B N f m k d : ℕ} (G : Chain (product e) (Real.exp h) m k) (H : Poly ι m)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hg : 1 / h ≤ (B : ℝ)) (hu : Real.exp h ≤ B) (hk : k ≤ B)
    (hf : 0 < f) (hd : H.totalDegree ≤ d) (hn : ∀ z ∈ (product e).P (Real.exp h), onGraph H G.val z ≠ 0)
    (hc : ∀ t, RegularCounts 1 0 (FrameChart.format B k) d t → t ≤ N)
    (hD : D = depthBound B f (slopeBound B N)) (hb : 0 < β) (hs : 8 * β ≤ 1 / D)
    (hR : 1 + 2 * β < Real.exp (h / 2)) (hl : 1 < Real.exp (h / 2) * (1 - 2 * β))
    {u : ℝ} (hu' : u ≤ 1) (hu'' : Real.exp u ≤ 2) :
    ∃ (c : ι → ℤ) (b : ℝ), (∀ i, |c i| ≤ slopeBound B N) ∧
      (∀ i ∉ (source T).euler, c i = 0) ∧
      ∀ z ∈ (source T).P (Real.exp u),
        |value G H (apply T β z) - (b + ∑ i, (c i : ℝ) * (-Real.log ‖z i‖))| < LN.tolerance f := by
  have hD' : 64 < D := hD.symm ▸ (depth_estimates B f (slopeBound B N) hf).1
  let U := regions T β
  let S := (source T).euler
  have hdeep (i : ι) (hi : i ∈ S) : ∃ E, e i = some E ∧
      (∀ w ∈ U i, D ≤ DeepLog.depth E (-Real.log ‖w‖)) ∧
      ∀ v, (T i).apply β v = factor D * v := by
    cases he : (T i).source with
    | none => simp [S, source, axes, he] at hi
    | some E => exact (T i).deep he
  have hsub : S ⊆ (product e).euler := by
    intro i hi
    obtain ⟨E, he, _⟩ := hdeep i hi
    simp [he]
  have hU := within T (show 0 < D by linarith) hb.le hR hl
  obtain ⟨c, b, hc', hc₀, hval⟩ := of_counts G H hh hh₁ hg hu hk hf hd hn hc U hU S hsub (by
    intro i hi
    obtain ⟨E, he, hcore, _⟩ := hdeep i hi
    exact ⟨E, by simp [product, he, inner], by rwa [← hD]⟩) (by
    intro i hi
    have he : (T i).source = none := by simpa [S, source, axes] using hi
    rw [← hD]
    exact (T i).small (product e) i (mem_euler _ _) he hb.le hs
      ((div_le_one (by linarith)).mpr (by linarith)))
  refine ⟨c, b + ∑ i, (c i : ℝ) * (D + 1), hc', hc₀, fun z hz => ?_⟩
  have hv := hval _ (image T hb hu' hu'' hz)
  have he (i : ι) : (c i : ℝ) * (-Real.log ‖apply T β z i‖) =
      (c i : ℝ) * (D + 1) + (c i : ℝ) * (-Real.log ‖z i‖) := by
    by_cases hi : i ∈ S
    · obtain ⟨_, _, _, hscale⟩ := hdeep i hi
      rw [apply, hscale, factor_depth (Product.nonzero hz hi), mul_add, add_comm]
    · simp [hc₀ i hi]
  simpa only [he, Finset.sum_add_distrib, add_assoc] using hv

end

end SharpLN.Annular.Refinement
