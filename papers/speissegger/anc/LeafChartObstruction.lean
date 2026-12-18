module
public import LeafChartQuestion
public import Speissegger.Boundary

/-! # Infinitely many returns to the diagonal at the excluded end -/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace Speissegger.LeafChart
open Question
open Example (unit)
set_option autoImplicit false

lemma cuts (a : ℝ) : ∀ᶠ x in 𝓝[<] (1:ℝ), x ≠ a ∧ (x < a ↔ 1 ≤ a) ∧ (a < x ↔ a < 1) := by
  rcases lt_or_ge a 1 with ha | ha
  · filter_upwards [Ioo_mem_nhdsLT ha] with x hx
    exact ⟨hx.1.ne',iff_of_false hx.1.not_gt ha.not_ge,iff_of_true hx.1 ha⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hh := (show x < 1 from hx).trans_le ha
  exact ⟨hh.ne,iff_of_true hh ha,iff_of_false hh.not_gt ha.not_gt⟩

lemma steady {S : Set ℝ} (h : PointOrInterval S) :
    ∃ q : Prop, ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ S ↔ q := by
  rcases h with ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | rfl
  · exact ⟨False,(cuts a).mono fun x hx => iff_false_intro hx.1⟩
  · exact ⟨a < 1 ∧ 1 ≤ b,((cuts a).and (cuts b)).mono fun x hx =>
      and_congr hx.1.2.2 hx.2.2.1⟩
  · exact ⟨1 ≤ a,(cuts a).mono fun _ hx => hx.2.1⟩
  · exact ⟨a < 1,(cuts a).mono fun _ hx => hx.2.2⟩
  exact ⟨True,Eventually.of_forall fun _ => Iff.rfl⟩

lemma stable {L : FirstOrder.Language} [L.Structure ℝ] (h : OMinimal L)
    {A S : Set ℝ} (hs : A.Definable₁ L S) :
    ∃ v < (1:ℝ), ∀ x ∈ Ioo v 1, ∀ y ∈ Ioo v 1, x ∈ S ↔ y ∈ S := by
  obtain ⟨n,P,rfl,hP⟩ := h A S hs
  choose q hq using fun i => steady (hP i)
  obtain ⟨v,hv,hg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (eventually_all.mpr hq)
  refine ⟨v,hv,fun x hx y hy => ?_⟩
  simp only [mem_iUnion]
  exact exists_congr (fun i => (hg hx i).trans (hg hy i).symm)

lemma any_phase {v : ℝ} (hv : v < 1) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ t ∈ unit, v < t ∧ sin (1/(1-t)) = sin θ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (1/(1-v)))
  let y := θ + (n:ℝ)*(2*π)
  have hy : (n:ℝ) ≤ y := by
    dsimp [y]
    nlinarith [two_le_pi,Nat.cast_nonneg (α := ℝ) n]
  have h₁ : 1 < y := ((le_max_left _ _).trans_lt hn).trans_le hy
  have h₂ : 1/(1-v) < y := ((le_max_right _ _).trans_lt hn).trans_le hy
  have hpos : 0 < y := zero_lt_one.trans h₁
  have hlow : 1/y < 1-v := by
    apply (div_lt_iff₀ hpos).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hv)).mp h₂
  refine ⟨1-1/y,⟨sub_pos.mpr (div_lt_one hpos |>.mpr h₁),sub_lt_self _ (one_div_pos.mpr hpos)⟩,
    by linarith,?_⟩
  rw [sub_sub_cancel,one_div_one_div]
  exact sin_add_nat_mul_two_pi θ n

theorem obstruction (L : FirstOrder.Language.{0,0}) [L.Structure ℝ] (ho : OMinimal L) :
    ¬ (univ : Set ℝ).Definable₂ L (graph unit changeCoord) := by
  intro h
  have hd : (univ : Set ℝ).DefinableMap L (fun x : Fin 1 → ℝ => ![x 0,x 0]) := by
    intro i
    fin_cases i <;> exact DefinableFun.proj L
  have hs : (univ : Set ℝ).Definable₁ L {x | x ∈ unit ∧ changeCoord x = x} :=
    Definable.preimage_map hd h
  obtain ⟨v,hv,hstab⟩ := stable ho hs
  obtain ⟨t,ht,ht',et⟩ := any_phase hv 0 le_rfl
  obtain ⟨u,hu,hu',eu⟩ := any_phase hv (π/2) (by positivity)
  have he : changeCoord t = t := by rw [changeCoord,et,sin_zero,mul_zero,add_zero]
  have he' := ((hstab t ⟨ht',ht.2⟩ u ⟨hu',hu.2⟩).mp ⟨ht,he⟩).2
  rw [changeCoord,eu,sin_pi_div_two,mul_one] at he'
  have hp : 0 < (1/8:ℝ)*u*(1-u)^3 := mul_pos (mul_pos (by norm_num) hu.1)
    (pow_pos (sub_pos.mpr hu.2) _)
  linarith

end Speissegger.LeafChart
