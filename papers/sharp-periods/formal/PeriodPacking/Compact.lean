module

public import PeriodPacking.Raw

@[expose] public section

/-!
# Uniform lift estimates from local data on compact sources
-/

namespace SharpPeriods.Packing

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Keeping local constraints under a common scale
-/

section Extra

open SharpLN.LN Boxes AlgebraicChart Horizontal

variable {n a j r l t T N : ℕ} {A : Affine n a} {B : Ordinary j r}

theorem CoeffBound.mono {q : CPoly n} (h : CoeffBound q T) (hT : T ≤ N) : CoeffBound q N :=
  ⟨h.1.trans hT,fun i => (h.2 i).trans (Nat.cast_le.mpr hT)⟩

theorem Estimates.mono {P : A.Model B l} {D : A.Disc} (h : Estimates P D T) (hT : T ≤ N) :
    Estimates P D N := by
  have he : (T:ℝ) ≤ N := Nat.cast_le.mpr hT
  refine ⟨h.pos.trans_le hT,h.dim.trans hT,h.aux.trans hT,h.rows.trans hT,
    fun i => (h.equations i).mono hT,fun i t q => (h.num i t q).mono hT,
    fun i t q => (h.den i t q).mono hT,fun i => (h.center i).trans he,h.radius.trans he,h.scale.trans he,?_⟩
  intro z y hz hy hm
  obtain ⟨hi,hu,hv⟩ := h.inverse z y hz hy hm
  have ff (b : ℂ) := mul_le_mul_of_nonneg_right he (norm_nonneg b)
  exact ⟨hi.trans (ff _),fun i t q => (hu i t q).trans (ff _),fun i h => (hv i h).trans (ff _)⟩

namespace RawChart

def GoodBy (W : RawChart j) (B : Ordinary j r) (E : W.Window B → Prop) (T : ℕ) (y : Space (W.n+W.a)) :=
  y ∈ W.good ∧ (∀ i, ‖y i‖ ≤ T) ∧ ∃ v : W.Window B, E v ∧ Estimates v.P v.D T ∧
    Metric.ball y (1/(T:ℝ)) ∩ W.good ⊆ half v.D

variable {W : RawChart j} {E : W.Window B → Prop} {y : Space (W.n+W.a)}

theorem GoodBy.toLift (h : W.GoodBy B E T y) : W.GoodLift B T y := by
  obtain ⟨hy,hx,v,_,he,hb⟩ := h
  exact ⟨hy,hx,v,he,hb⟩

theorem GoodBy.mono (h : W.GoodBy B E T y) (hT : T ≤ N) : W.GoodBy B E N y := by
  obtain ⟨hy,hx,v,he,hv,hb⟩ := h
  have hr : 1/(N:ℝ) ≤ 1/(T:ℝ) := one_div_le_one_div_of_le (Nat.cast_pos.mpr hv.pos) (Nat.cast_le.mpr hT)
  exact ⟨hy,fun i => (hx i).trans (Nat.cast_le.mpr hT),v,he,hv.mono hT,
    fun _ h => hb ⟨Metric.ball_subset_ball hr h.1,h.2⟩⟩

theorem GoodLift.mono (h : W.GoodLift B T y) (hT : T ≤ N) : W.GoodLift B N y := by
  obtain ⟨hy,hx,v,hv,hb⟩ := h
  exact ((show W.GoodBy B (fun _ => True) T y from ⟨hy,hx,v,True.intro,hv,hb⟩).mono hT).toLift

end RawChart

def CoversBy (W : Fin t → RawChart j) (B : Ordinary j r) (E : ∀ i, (W i).Window B → Prop) (T : ℕ) :=
  ∀ x ∈ B.base, ∃ (i : Fin t) (y : Space ((W i).n+(W i).a)),
    (W i).GoodBy B (E i) T y ∧ point (W i).map y = x

variable {W : Fin t → RawChart j} {E : ∀ i, (W i).Window B → Prop}

theorem CoversBy.toCover (h : CoversBy W B E T) : Covers W B T := by
  intro x hx
  obtain ⟨i,y,hy,he⟩ := h x hx
  exact ⟨i,y,hy.toLift,he⟩

theorem CoversBy.mono (h : CoversBy W B E T) (hT : T ≤ N) : CoversBy W B E N := by
  intro x hx
  obtain ⟨i,y,hy,he⟩ := h x hx
  exact ⟨i,y,hy.mono hT,he⟩

theorem Covers.mono (h : Covers W B T) (hT : T ≤ N) : Covers W B N := by
  intro x hx
  obtain ⟨i,y,hy,he⟩ := h x hx
  exact ⟨i,y,hy.mono hT,he⟩

end Extra

/-!
## Compact lifted polydiscs and the inner window
-/

section ClosedDisc

open SharpLN.LN Boxes AlgebraicChart Horizontal Metric

variable {n a : ℕ} {A : Affine n a}

def shell (D : A.Disc) (ρ : ℝ) := D.lift '' closedBall 0 ρ

theorem in_disc {b : ℝ} (hb : 0 ≤ b) (he : b < 32) : closedBall (0 : Space n) b ⊆ polydisc n 32 := by
  intro z hz i
  rw [mem_closedBall,dist_pi_le_iff hb] at hz
  simpa only [Pi.zero_apply,dist_zero_right] using (hz i).trans_lt he

theorem compact_shell (D : A.Disc) {b : ℝ} (hb : 0 ≤ b) (he : b < 32) : IsCompact (shell D b) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (fun z hz => (D.selector.analytic z (in_disc hb he hz)).continuousAt.continuousWithinAt)

theorem shell_part (D : A.Disc) {b : ℝ} (hb : 0 ≤ b) (he : b < 32) :
    shell D b ⊆ A.part ∩ ball D.center D.R := by
  rintro _ ⟨z,hz,rfl⟩
  have hu := in_disc hb he hz
  exact ⟨D.into hu,D.within hu⟩

theorem half_open (D : A.Disc) : IsOpen (RawChart.half D) :=
  isOpen_ball.inter (Cover.disc_open.preimage D.continuous_coordinate)

theorem half_center (D : A.Disc) : D.center ∈ RawChart.half D :=
  ⟨mem_ball_self D.radius,fun _ => by simp [Affine.Disc.coordinate]⟩

theorem half_inner (D : A.Disc) : RawChart.half D ⊆ D.inner :=
  fun _ hx => ⟨hx.1,fun i => (hx.2 i).trans (by norm_num)⟩

theorem half_shell (D : A.Disc) : RawChart.half D ∩ A.part ⊆ shell D (1/2) := by
  intro x hx
  refine ⟨D.coordinate x,?_,D.lift_coordinate hx.2 (half_inner D hx.1)⟩
  rw [mem_closedBall,dist_pi_le_iff (by norm_num)]
  exact fun i => by simpa using (hx.1.2 i).le

theorem coordinate_lift (D : A.Disc) {z : Space n} (hz : z ∈ polydisc n 32) :
    D.coordinate (D.lift z) = z := by
  ext i
  simp only [Affine.Disc.coordinate,D.coord hz,Equiv.apply_symm_apply,add_sub_cancel_left,
    mul_div_cancel_left₀ _ D.scale_ne]

theorem shell_inner (D : A.Disc) : shell D (1/2) ⊆ D.inner := by
  rintro _ ⟨z,hz,rfl⟩
  have h : z ∈ polydisc n 32 := in_disc (by norm_num) (by norm_num) hz
  refine ⟨D.within h,?_⟩
  change D.coordinate (D.lift z) ∈ polydisc n 1
  rw [coordinate_lift D h]
  rw [mem_closedBall,dist_pi_le_iff (by norm_num)] at hz
  exact fun i => (show ‖z i‖ ≤ 1/2 by simpa using hz i).trans_lt (by norm_num)

theorem shell_selector (D : A.Disc) {z : Space n} {y : Space (n+a)} (hz : ∀ i, ‖z i‖ ≤ 16)
    (hy : y ∈ ball D.center D.R) (h : evaluate A.eqs y = evaluate (A.targets D.center D.ρ D.order) z) :
    y ∈ shell D 16 := by
  have h' : z ∈ closedBall 0 16 := by
    rw [mem_closedBall,dist_pi_le_iff (by norm_num)]
    simpa using hz
  exact ⟨z,h',(D.selector.unique _ (in_disc (by norm_num) (by norm_num) h') _ hy h).symm⟩

end ClosedDisc

/-!
## Uniform polynomial and reciprocal bounds on the closed polydisc
-/

section CompactBound

open SharpLN.LN Boxes AlgebraicChart Horizontal Metric MvPolynomial

variable {n a j l r T : ℕ} {A : Affine n a} {B : Ordinary j r}

theorem coeff_of_size {p : CPoly n} (h : Size p T) : CoeffBound p T := by
  refine ⟨h.1,fun i => ?_⟩
  by_cases hi : i ∈ p.support
  · exact (Finset.single_le_sum (fun j _ => norm_nonneg (p.coeff j)) hi).trans h.2
  rw [not_ne_iff.mp (mem_support_iff.not.mp hi),norm_zero]
  exact Nat.cast_nonneg _

theorem eventually_bound (r : ℝ) : ∀ᶠ T : ℕ in atTop, r ≤ T :=
  (eventually_ge_atTop ⌈r⌉₊).mono fun _ h => (Nat.le_ceil r).trans (Nat.cast_le.mpr h)

theorem eventually_coeff (p : CPoly n) : ∀ᶠ T : ℕ in atTop, CoeffBound p T := by
  filter_upwards [eventually_bound (SharpLN.Polynomial.norm₁ p),eventually_ge_atTop p.totalDegree] with T h₁ h₂
  exact coeff_of_size ⟨h₂,h₁⟩

theorem eventually_values {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℂ}
    (h : IsCompact s) (hc : ContinuousOn f s) : ∀ᶠ T : ℕ in atTop, ∀ x ∈ s, ‖f x‖ ≤ T := by
  obtain ⟨a,ha⟩ := h.exists_bound_of_continuousOn hc
  exact (eventually_bound a).mono fun _ h₁ x hx => (ha x hx).trans h₁

theorem eventually_inverse {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℂ} (h : IsCompact s)
    (hc : ContinuousOn f s) (hf : ∀ x ∈ s, f x ≠ 0) : ∀ᶠ T : ℕ in atTop, ∀ x ∈ s, 1 ≤ T*‖f x‖ := by
  filter_upwards [eventually_values h (hc.inv₀ hf)] with T hT x hx
  rw [← inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (hf x hx)),← norm_inv]
  exact hT x hx

theorem continuous_poly (p : CPoly n) : Continuous (fun x => eval x p) :=
  continuous_iff_continuousAt.mpr (fun x => (eval_analytic p x).continuousAt)

theorem estimates_eventually (P : A.Model B l) (D : A.Disc) : ∀ᶠ T : ℕ in atTop, Estimates P D T := by
  let S := shell D 16
  have hc : IsCompact S := compact_shell D (by norm_num) (by norm_num)
  have hs : S ⊆ A.part ∩ ball D.center D.R := shell_part D (by norm_num) (by norm_num)
  have hh x : eval x D.selector.detPoly = (matrix A.eqs x).det := (eval x).map_det _
  have hi : ∀ᶠ T : ℕ in atTop, ∀ x ∈ S, 1 ≤ T*‖(matrix A.eqs x).det‖ := by
    simp only [← hh]
    refine eventually_inverse hc (continuous_poly D.selector.detPoly).continuousOn ?_
    intro x hx
    rw [hh]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (A.nonsingular _ (hs hx).1.1))
  have hu : ∀ᶠ T : ℕ in atTop, ∀ i t q, ∀ x ∈ S, 1 ≤ T*‖eval x (P.left i t q).den‖ :=
    eventually_all.mpr fun i => eventually_all.mpr fun t => eventually_all.mpr fun q =>
      eventually_inverse hc (continuous_poly (P.left i t q).den).continuousOn
        (fun x hx => P.left_regular x (hs hx).1 i t q)
  have hv : ∀ᶠ T : ℕ in atTop, ∀ i, A.u D.center i ≠ 0 → ∀ x ∈ S, 1 ≤ T*‖A.u x i‖ := by
    refine eventually_all.mpr fun i => ?_
    by_cases he : A.u D.center i = 0
    · exact .of_forall fun _ h => (h he).elim
    exact (eventually_inverse hc (A.u_continuous i).continuousOn (fun x hx => D.safe x (hs hx).2 i he)).mono
      fun _ h _ => h
  have he := eventually_all.mpr fun i => eventually_coeff (A.eqs i)
  have h₁ := eventually_all.mpr fun i => eventually_all.mpr fun t =>
    eventually_all.mpr fun q => eventually_coeff (P.left i t q).num
  have h₂ := eventually_all.mpr fun i => eventually_all.mpr fun t =>
    eventually_all.mpr fun q => eventually_coeff (P.left i t q).den
  have h₃ := eventually_all.mpr fun i => eventually_bound ‖D.center i‖
  filter_upwards [eventually_gt_atTop (n+a+l),he,h₁,h₂,h₃,eventually_bound D.R,eventually_bound D.ρ,hi,hu,hv]
    with T hT he h₁ h₂ h₃ h₄ h₅ hi hu hv
  refine ⟨by omega,by omega,by omega,by omega,he,h₁,h₂,h₃,h₄,h₅,?_⟩
  intro z y hz hy he'
  have hh := shell_selector D hz hy he'
  exact ⟨hi y hh,fun i t q => hu i t q y hh,fun i h => hv i h y hh⟩

end CompactBound

/-!
## Uniform lift estimates from local data on compact sources
-/

section CompactPacking

open SharpLN.LN Boxes AlgebraicChart Horizontal Metric

variable {j r t : ℕ} {B : Ordinary j r}

theorem small_eventually {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ T : ℕ in atTop, 1/(T:ℝ) ≤ ρ := by
  filter_upwards [eventually_gt_atTop 0,eventually_bound (1/ρ)] with T ht he
  rw [div_le_iff₀ (Nat.cast_pos.mpr ht),mul_comm]
  exact (div_le_iff₀ hρ).mp he

theorem RawChart.compact_lifts {W : RawChart j} {E : W.Window B → Prop}
    {K : Set (Space (W.n+W.a))} (hc : IsCompact K)
    (h : ∀ y ∈ K, ∃ v : W.Window B, E v ∧ v.D.center = y) :
    ∀ᶠ T : ℕ in atTop, ∀ y ∈ K, y ∈ W.good → W.GoodBy B E T y := by
  classical
  let J := {v : W.Window B // E v}
  let U (v : J) := RawChart.half v.val.D
  have hh : K ⊆ ⋃ v, U v := by
    intro y hy
    obtain ⟨v,hv,he⟩ := h y hy
    rw [← he]
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,half_center v.D⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => half_open _) hh
  have hU : K ⊆ ⋃ v : s, U v := by
    intro y hy
    obtain ⟨v,hv,h'⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,h'⟩
  obtain ⟨δ,hδ,hcover⟩ := lebesgue_number_lemma_of_metric hc (fun v : s => half_open v.val.val.D) hU
  have he := eventually_all.mpr fun v : s => estimates_eventually v.val.val.P v.val.val.D
  have hb := eventually_all.mpr fun i => eventually_values hc (continuous_apply i).continuousOn
  filter_upwards [he,hb,small_eventually hδ] with T h₁ h₂ h₃ y hy hg
  obtain ⟨v,hv⟩ := hcover y hy
  exact ⟨hg,fun i => h₂ i y hy,v.val.val,v.val.property,h₁ v,fun _ h => hv (ball_subset_ball h₃ h.1)⟩

/-- Additional local requirements such as a ball domain, dominance,
or fixed degree and width bounds pass through the selection. -/
theorem compact_covers {W : Fin t → RawChart j} {E : ∀ i, (W i).Window B → Prop}
    (K : ∀ i, Set (Space ((W i).n+(W i).a))) (hK : ∀ i, IsCompact (K i))
    (h : ∀ i y, y ∈ K i → ∃ v : (W i).Window B, E i v ∧ v.D.center = y)
    (hc : ∀ x ∈ B.base, ∃ (i : Fin t) (y : Space ((W i).n+(W i).a)),
      y ∈ K i ∧ y ∈ (W i).good ∧ point (W i).map y = x) :
    ∀ᶠ T : ℕ in atTop, CoversBy W B E T := by
  have he := eventually_all.mpr fun i => RawChart.compact_lifts (hK i) (h i)
  filter_upwards [he] with T hT x hx
  obtain ⟨i,y,hy,hg,hx⟩ := hc x hx
  exact ⟨i,y,hT i y hy hg,hx⟩

end CompactPacking

end
end SharpPeriods.Packing
