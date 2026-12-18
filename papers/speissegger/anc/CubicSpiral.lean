module
public import CubicTime
public import Speissegger.Boundary

/-! # A polynomial slice of the actual first-hit graph -/

@[expose] public section
noncomputable section
open Set Real Filter Topology
namespace Speissegger.Cubic
open Question
open Boundary (path radius time inlet outlet)

variable {ε t δ : ℝ}

/-- Comparing with the point on the unit circle of the same angle. -/
theorem close (h : 0 < ε) (h₁ : ε < 1) (ht : t ∈ Icc 0 (time ε)) :
    path ε t ∈ tube (3*ε) := by
  have hl : 1 ≤ radius ε t := by
    simpa [radius] using (Boundary.radius_mono h).monotone ht.1
  have hu : radius ε t ≤ Boundary.size ε := by
    rw [← Boundary.at_time h]
    exact (Boundary.radius_mono h).monotone ht.2
  have hb : radius ε t - 1 < 2*ε := by unfold Boundary.size at hu; nlinarith
  refine ⟨by linarith,(cos t,sin t),?_,?_⟩
  · change cos t ^ 2 + sin t ^ 2 = 1
    linarith [sin_sq_add_cos_sq t]
  calc
    normSq (path ε t - (cos t,sin t)) =
        ε^2 + 2*ε*(radius ε t-1)*cos t + (radius ε t-1)^2 := by
      dsimp [normSq,path]
      linear_combination (radius ε t - 1)^2 * (sin_sq_add_cos_sq t)
    _ ≤ (ε+(radius ε t-1))^2 := by
      have hr : 0 ≤ 2*ε*(radius ε t-1) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left (cos_le_one t) hr]
    _ < _ := pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)

theorem eventually_tube {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), tube (3*ε) ⊆ tube r := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r/3 by linarith)] with ε h
  rintro z ⟨hp,p,hp',hs⟩
  exact ⟨hr,p,hp',hs.trans_le (pow_le_pow_left₀ hp.le (by linarith [h.2]) 2)⟩

theorem slice (s : Bool) (h : 0 < ε) (hδ : ε < δ) (h₁ : ε < 1)
    {U : Set Plane} (hU : tube (3*ε) ⊆ U) :
    hit (field s ε) δ U ε (ε^2) ↔ cos (time ε) = -1 := by
  rw [hit_iff s h]
  constructor
  · rintro ⟨_,_,T,γ,⟨hT,hd,_⟩,hx,hy⟩
    rw [Boundary.path_unique hd hx (right_mem_Icc.mpr hT.le)] at hy
    obtain ⟨rfl,hc⟩ := (Boundary.hit_iff h).mp hy
    exact hc
  intro hc
  refine ⟨⟨h,hδ⟩,⟨sq_pos_of_pos h,by nlinarith⟩,time ε,path ε,
    ⟨Boundary.time_pos h,fun t _ => Boundary.path_deriv ε t,
      fun t _ => Boundary.path_regular ε t,?_,fun t ht => hU (close h h₁ ht)⟩,
      Boundary.path_start ε,(Boundary.hit_iff h).mpr ⟨rfl,hc⟩⟩
  rintro t ht ⟨k,hk,he⟩
  exact Boundary.no_early_hit h hc ht.2 hk.1 he.symm

theorem obstruction : Obstruction := by
  intro L _ ho hsq s δ hδ B U hu hf
  have hd : (univ : Set ℝ).DefinableMap L (fun x : Fin 1 → ℝ => ![x 0,x 0,(x 0)^2]) := by
    intro i
    fin_cases i
    · exact DefinableFun.proj L
    · exact DefinableFun.proj L
    exact hsq
  have hs : (univ : Set ℝ).Definable₁ L
      {x | x ∈ B ∧ hit (field s x) δ (U x) x (x^2)} :=
    Definable.preimage_map hd hf
  obtain ⟨v,hv,hg⟩ := Boundary.stable ho hs
  obtain ⟨u,hup,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
  let b := min (min v u) (min δ 1)
  have hb : 0 < b := lt_min (lt_min hv hup) (lt_min hδ zero_lt_one)
  have bv : b ≤ v := (min_le_left _ _).trans (min_le_left _ _)
  have bu : b ≤ u := (min_le_left _ _).trans (min_le_right _ _)
  have bδ : b ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have bo : b ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have he (x : ℝ) (hx : x ∈ Ioo 0 b) :
      (x,x^2) ∈ Boundary.hits δ 4 ↔ x ∈ B ∧ hit (field s x) δ (U x) x (x^2) := by
    have hz := hu' (show x ∈ Ioo 0 u from ⟨hx.1,hx.2.trans_le bu⟩)
    have hd' := hx.2.trans_le bδ
    have ho' := hx.2.trans_le bo
    rw [Boundary.slice hx.1 hd' ho' (by linarith),
      slice s hx.1 hd' ho' hz.2]
    exact ⟨fun h => ⟨hz.1,h⟩,fun h => h.2⟩
  obtain ⟨x,hx,y,hy,hyes,hno⟩ := Boundary.switches hb hδ (show (0:ℝ)<4 by norm_num)
  apply hno
  apply (he _ hy).mpr
  exact (hg x ⟨hx.1,hx.2.trans_le bv⟩ y ⟨hy.1,hy.2.trans_le bv⟩).mp ((he _ hx).mp hyes)

end Speissegger.Cubic
