module

public import DulacOmin.EndpointsCharts
public import Hilbert16.Interior.BridgeSupply

@[expose] public section

/-! # Charts for the six transfer domains in the analytic source -/

noncomputable section
open Set Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge

namespace DulacOmin

variable {T : Set Atom} {Q : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {O : Domain Q} {K : Set Q} {m n : ℕ} {ρ R : ℝ}

omit [FiniteDimensional ℝ Q] in
/-- The unweighted root has independent length and damping arguments. -/
theorem root_mem {B : Damped Q n} (A : B.Kit O K ρ R) (hB : B.weighted = false)
    (w : Damped.Independent Q n × ℝ) :
    w ∈ (A.domain Domain.whole).U ↔ w.1.1 ∈ O.U ∧ ‖w.1.2.1‖ < A.cap ∧
      0 < w.1.2.2.1 ∧ 0 < w.1.2.2.2 ∧ |w.2| < A.cap := by
  rw [A.mem_domain, Model.mem_domain O A.pos]
  simp [Damped.encode, Model.slots, hB, Domain.whole, A.pos]

def rootChart {B : Damped Q n} (A : B.Kit O K ρ R) (hB : B.weighted = false)
    (C : Chart T O.U) : Chart T (A.domain Domain.whole).U := by
  have he : (A.domain Domain.whole).U =
      (O.U ×ˢ ({w : Amplitudes n | ‖w‖ < A.cap} ×ˢ (Ioi 0 ×ˢ Ioi 0))) ×ˢ
        {z : ℝ | |z| < A.cap} := by
    ext w
    simp only [root_mem A hB, mem_prod, mem_ofPred_eq, mem_Ioi, and_assoc]
  rw [he]
  exact (C.prod ((Chart.amplitudes A.pos).prod ((Chart.ray 0).prod (Chart.ray 0)))).prod
    (Chart.symmInterval A.pos)

def additiveChart (q : ℝ) {d : ℝ} (hd : 0 < d) : Chart T (Additive.domain q d).U := by
  have he : (Additive.domain q d).U =
      {w | q < w.1 ∧ w.1 < w.2.1 ∧ |w.2.2| < d} :=
    Set.ext fun _ => Additive.mem_domain _ _ hd.le
  rw [he]
  exact Chart.actions q hd

def largeChart {B : Box Q n} (A : Additive.Kit B O K ρ R) (C : Chart T O.U) :
    Chart T A.domain.U := by
  have he : A.domain.U =
      (O.U ×ˢ ({w : Amplitudes n | ‖w‖ < A.amplitude} ×ˢ
        (Additive.domain A.low A.width).U)) ×ˢ {z : ℝ | |z| < A.G.cap} := by
    ext w
    simp only [Additive.Kit.domain, Additive.mem_inputBox O A.positive A.G.pos,
      mem_prod, mem_ofPred_eq, and_assoc]
  rw [he]
  exact (C.prod ((Chart.amplitudes A.positive).prod (additiveChart A.low A.pos))).prod
    (Chart.symmInterval A.G.pos)

def annulusChart {f : KernelArg (Q × Amplitudes m) n → ℝ} {d δ : ℝ}
    {S : Profile m} {E : Profile n} {β : Amplitudes n}
    (A : Additive.Annulus.Kit f K d ρ R S E β) (hδ : 0 < δ) (C : Chart T O.U) :
    Chart T (A.dom O δ).U := by
  have he : (A.dom O δ).U =
      ((O.U ×ˢ {w : Amplitudes m | ‖w‖ < A.slowCap}) ×ˢ
        ({w : Amplitudes n | ‖w‖ < A.fastCap} ×ˢ
        (Additive.domain A.low δ).U)) ×ˢ {z : ℝ | |z| < A.G.cap} := by
    ext w
    simp only [A.mem_dom, mem_prod, mem_ofPred_eq, and_assoc]
  rw [he]
  exact ((C.prod (Chart.amplitudes A.slow_pos)).prod
    ((Chart.amplitudes A.fast_pos).prod (additiveChart A.low hδ))).prod (Chart.symmInterval A.G.pos)

def slot (c : ℝ) (b : Bool) (i : Fin 5) : Set ℝ :=
  if i = 0 then (if b then Ioi (1/2) else Ioo 0 2) else
  if i = 4 then Ioi 0 else {x | |x| < c}

def slotChart {c : ℝ} (hc : 0 < c) (b : Bool) (i : Fin 5) :
    Chart T (slot c b i) := by
  unfold slot
  split
  · split
    · exact Chart.ray _
    exact Chart.interval (by norm_num)
  split
  · exact Chart.ray _
  exact Chart.symmInterval hc

omit [FiniteDimensional ℝ Q] in
theorem box_mem {B : Box Q n} (A : B.Kit O K ρ R) (b : Bool) (w : Model.Point Q n) :
    w ∈ (A.domain b).U ↔ w.1.1 ∈ O.U ∧ ‖w.1.2.1‖ < A.cap ∧ 0 < w.1.2.2 0 ∧
      0 < Box.gap b (w.1.2.2 0) ∧ 0 < w.1.2.2 4 ∧ |w.1.2.2 1| < A.cap ∧
      |w.1.2.2 2| < A.cap ∧ |w.1.2.2 3| < A.cap ∧ |w.2| < A.cap := by
  rw [A.mem_domain, Model.mem_domain O A.pos]
  constructor
  · rintro ⟨⟨h, ha, hl, hw, _, hb, hB, hs⟩, hc, hg⟩
    exact ⟨h, ha, hl, hg, hw, hb, hB, hc, hs⟩
  rintro ⟨h, ha, hl, hg, hw, hb, hB, hc, hs⟩
  exact ⟨⟨h, ha, hl, hw, hc.trans_le (A.one.trans (by norm_num)), hb, hB, hs⟩, hc, hg⟩

def boxChart {B : Box Q n} (A : B.Kit O K ρ R) (b : Bool) (C : Chart T O.U) :
    Chart T (A.domain b).U := by
  have he : (A.domain b).U =
      (O.U ×ˢ ({w : Amplitudes n | ‖w‖ < A.cap} ×ˢ {w | ∀ i, w i ∈ slot A.cap b i})) ×ˢ
        {z : ℝ | |z| < A.cap} := by
    ext w
    rw [box_mem A]
    simp only [mem_prod, mem_ofPred_eq]
    constructor
    · rintro ⟨ho, ha, hl, hg, hw, hb, hB, hc, hs⟩
      refine ⟨⟨ho, ha, ?_⟩, hs⟩
      intro i
      fin_cases i
      · cases b
        · exact ⟨hl, sub_pos.mp hg⟩
        exact sub_pos.mp hg
      · exact hb
      · exact hB
      · exact hc
      exact hw
    rintro ⟨⟨ho, ha, h⟩, hs⟩
    have h₀ := h 0
    cases b
    · exact ⟨ho, ha, h₀.1, sub_pos.mpr h₀.2, h 4, h 1, h 2, h 3, hs⟩
    exact ⟨ho, ha, lt_trans (by norm_num : (0 : ℝ) < 1/2) h₀, sub_pos.mpr h₀,
      h 4, h 1, h 2, h 3, hs⟩
  rw [he]
  exact (C.prod ((Chart.amplitudes A.pos).prod (Chart.pi (slotChart A.pos b)))).prod
    (Chart.symmInterval A.pos)

private theorem cone_ratio (D : TwoClock.Cone m n) {p : ℝ × ℝ} (hp : p ∈ D.region.U) :
    D.slopes (p.2 / p.1) := by
  obtain ⟨hl, hlo, hhi, hs, hf⟩ := (D.mem_region p).mp hp
  have he (a b : ℝ) : (a + b * (p.2 / p.1)) * p.1 = a * p.1 + b * p.2 := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hl.ne']
  refine ⟨(lt_div_iff₀ hl).mpr hlo, (div_lt_iff₀ hl).mpr hhi, fun i => ?_, fun i => ?_⟩
  · apply (mul_lt_mul_iff_left₀ hl).mp
    rw [he, zero_mul]
    exact hs i
  apply (mul_lt_mul_iff_left₀ hl).mp
  rw [he]
  exact hf i

private theorem affine_between {x y z a b c : ℝ} (hz : z ∈ Icc x y)
    (hx : c < a + b * x) (hy : c < a + b * y) : c < a + b * z := by
  rcases le_total 0 b with hb | hb
  · exact hx.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hz.1 hb) a)
  exact hy.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hz.2 hb) a)

/-- Every slope region is an open interval or empty, even when additional
rate inequalities shorten it on either side. -/
theorem slopes_interval (D : TwoClock.Cone m n) (hn : D.region.U.Nonempty) :
    ∃ a b : ℝ, a < b ∧ {t | D.slopes t} = Ioo a b := by
  let S := {t | D.slopes t}
  obtain ⟨p, hp⟩ := hn
  have hn' : S.Nonempty := ⟨_, cone_ratio D hp⟩
  have ho : IsOpen S := by
    have he : S = (fun t : ℝ => (1, t)) ⁻¹' D.region.U := by
      ext t
      constructor
      · intro h
        simpa using D.on_graph zero_lt_one h
      intro h
      simpa [S] using cone_ratio D h
    rw [he]
    exact D.region.isOpen.preimage (continuous_const.prodMk continuous_id)
  have hc : S.OrdConnected := by
    constructor
    intro x hx y hy z hz
    exact ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2.1,
      fun i => affine_between hz (hx.2.2.1 i) (hy.2.2.1 i),
      fun i => affine_between hz (hx.2.2.2 i) (hy.2.2.2 i)⟩
  have h₁ : BddBelow S := ⟨D.low, fun _ h => h.1.le⟩
  have h₂ : BddAbove S := ⟨D.high, fun _ h => h.2.1.le⟩
  have hs : S ⊆ Ioo (sInf S) (sSup S) := by
    simpa [ho.interior_eq] using interior_mono (subset_Icc_csInf_csSup h₁ h₂)
  have hcon : IsConnected S := ⟨hn', hc.isPreconnected⟩
  exact ⟨_, _, nonempty_Ioo.mp (hn'.mono hs),
    Subset.antisymm hs (hcon.Ioo_csInf_csSup_subset h₁ h₂)⟩

theorem cone_chart (D : TwoClock.Cone m n) (hn : D.region.U.Nonempty) :
    Nonempty (Chart T D.region.U) := by
  obtain ⟨a, b, hab, he⟩ := slopes_interval D hn
  let A : Chart T (Ioi (0 : ℝ) ×ˢ Ioo a b) := (Chart.ray 0).prod (Chart.interval hab)
  refine ⟨⟨fun x => ((A.map x).1, (A.map x).2 * (A.map x).1),
    A.code.fst.pair (A.code.snd.mul A.code.fst), ?_, ?_, ?_⟩⟩
  · intro x
    have h := analyticAt_fst.comp (A.analytic x)
    exact h.prod ((analyticAt_snd.comp (A.analytic x)).mul h)
  · intro x
    have h := (A.into x).2
    have hs := (subset_of_eq he.symm) h
    exact D.on_graph (A.into x).1 hs
  intro p hp
  have hl := ((D.mem_region p).mp hp).1
  have ht : p.2 / p.1 ∈ Ioo a b := he ▸ cone_ratio D hp
  obtain ⟨w, hw⟩ := A.onto (p.1, p.2 / p.1) ⟨hl, ht⟩
  exact ⟨w, by simp [hw, hl.ne']⟩

def twoChart (D : TwoClock.Cone m n) {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (C : Chart T O.U) (H : Chart T D.region.U) : Chart T (D.domain O d c).U := by
  have he : (D.domain O d c).U =
      ((O.U ×ˢ {w : Amplitudes m | ‖w‖ < d}) ×ˢ
        ({w : Amplitudes n | ‖w‖ < c} ×ˢ D.region.U)) ×ˢ {z : ℝ | |z| < c} := by
    ext w
    simp only [D.mem_domain O hd hc, mem_prod, mem_ofPred_eq, and_assoc]
  rw [he]
  exact ((C.prod (Chart.amplitudes hd)).prod ((Chart.amplitudes hc).prod H)).prod
    (Chart.symmInterval hc)

end DulacOmin
