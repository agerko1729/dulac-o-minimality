module
public import LeafGateQuestion
public import Speissegger.Answer.Orientation
public import Speissegger.Recovery.Time
public import Mathlib.Analysis.ODE.ExistUnique

/-! # Local solutions in open regular cells and in tangent arcs -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace Speissegger.LeafGate
open Question Leaf
set_option autoImplicit false

variable {X : Space → Space} {D : Set Space} {p : Space}

def Through (X : Space → Space) (D : Set Space) (p : Space) :=
  ∀ t : ℝ, ∃ η : ℝ → Space, η t = p ∧
    ∀ᶠ u in 𝓝 t, HasDerivAt η (X (η u)) u ∧ X (η u) ≠ 0 ∧ η u ∈ D

theorem open_through (ha : AnalyticField X) (hp : p ∈ sphere) (hnz : X p ≠ 0)
    (hd : D ∈ 𝓝[sphere] p) : Through X D p := by
  intro t
  obtain ⟨n,hn,hvis⟩ := Sphere.exists_visible hp
  let w := intoChart n p
  let V := chartVelocity n X
  have hV : ContDiffAt ℝ 1 V w := (ha.ambient.chart n hn w (mem_univ _)).contDiffAt
  obtain ⟨γ,hγ,ε,hε,hs⟩ :=
    hV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  let η := Sphere.paint n ∘ γ
  have hy : η t = p := by
    change Sphere.paint n (γ t) = p
    rw [hγ]
    exact Sphere.paint_read hn hvis
  have he : ∀ᶠ u in 𝓝 t, HasDerivAt η (X (η u)) u := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right t hε)] with u hu
    apply ((Sphere.analytic_paint n _).differentiableAt.hasFDerivAt.comp_hasDerivAt
      u (hs u hu)).congr_deriv
    unfold V
    rw [chartVelocity_eq hn]
    exact Sphere.paint_apply ha.intrinsic.1 hn _
  have hη : Tendsto η (𝓝 t) (𝓝[sphere] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy ▸ he.self_of_nhds.continuousAt.tendsto,
      Eventually.of_forall fun u => (Sphere.paint_visible hn (γ u)).1⟩
  have hn' := ((ha.continuousOn p hp).tendsto.comp hη).eventually_ne hnz
  exact ⟨η,hy,he.and (hn'.and (hη hd))⟩

theorem tangent_through {γ : ℝ → Space}
    (hg : oriented X D (Icc 0 1) γ) (hm : γ (1/2) = p) : Through X D p := by
  obtain ⟨s,hc,hs⟩ := hg
  obtain ⟨r,S,hS,hr₀,hr₁,hr⟩ := Recovery.finite_clock zero_lt_one
    (hc.inv₀ (fun v hv => (hs _ hv).1.ne')) (fun v hv => inv_pos.mpr (hs _ hv).1)
  have hcont : ContinuousOn r (Icc 0 S) := fun u hu => (hr u hu).2.continuousAt.continuousWithinAt
  have hmid : (1/2:ℝ) ∈ Ioo (r 0) (r S) := by rw [hr₀,hr₁]; norm_num
  obtain ⟨a,ha,he⟩ := intermediate_value_Ioo hS.le hcont hmid
  let f := γ ∘ r
  have hf : RegularRun X D (Ioo 0 S) f := by
    intro v hv
    obtain ⟨hh,hd⟩ := hr v (Ioo_subset_Icc_self hv)
    obtain ⟨hp,hγ,hn,hD⟩ := hs _ hh
    exact ⟨(hγ.scomp v hd).congr_deriv (inv_smul_smul₀ hp.ne' _),hn,hD⟩
  intro t
  let g := fun u : ℝ => u + (a-t)
  have ht : g t = a := by unfold g; ring
  refine ⟨f ∘ g,by simp only [comp_apply,ht,f,he,hm],?_⟩
  have hgc : Continuous g := continuous_id.add continuous_const
  filter_upwards [hgc.continuousAt.eventually (isOpen_Ioo.mem_nhds (ht.symm ▸ ha))] with u hu
  exact ⟨(hf _ hu).1.comp_add_const u (a-t),(hf _ hu).2⟩

end Speissegger.LeafGate
