module
public import FixedFlow

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Fixed
open Question FamilyQuestion
set_option autoImplicit false

open InitialValue
variable {D : Set Plane} {f : Plane → ℝ}

/-- Nearby endpoints are represented by a single analytic graph even when
the signed time is zero. Compactness keeps the nearby solutions in D. -/
theorem local_graph {x : Plane} {s y : ℝ} (h : Reaches D f x (s,y))
    (ho : IsOpen D) (hf : AnalyticOnNhd ℝ f D) :
    ∃ g : Plane × ℝ → ℝ, AnalyticAt ℝ g (x,s) ∧
      ∀ᶠ q in 𝓝 (x,s), Reaches D f q.1 (q.2,g q) := by
  obtain ⟨η,hi,hm,hd⟩ := scaled_of_reaches h hf
  let p := fun q : Plane × ℝ => (q.2-q.1.1,q.1)
  obtain ⟨F,U,hU,δ,hδ,hF,hA⟩ := Dulac.GermFlow.analytic_along (s-x.1) zero_le_one hd
  rw [hi] at hU hF
  have hsub : Icc (0:ℝ) 1 ⊆ Ioo (-δ) (1+δ) :=
    fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ha (t) (ht : t ∈ Icc 0 1) : AnalyticAt ℝ F (p (x,s),t) :=
    ((hA _ (mem_of_mem_nhds hU)).2 _ (hsub ht)).1
  have hn : ∀ᶠ z in 𝓝 (p (x,s)), ∀ t ∈ Icc (0:ℝ) 1, F (z,t) ∈ D := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hv : F (p (x,s),t) ∈ D := (hF _ ht).symm ▸ hm ht
    exact (ha t ht).continuousAt (ho.mem_nhds hv)
  have hp : AnalyticAt ℝ p (x,s) :=
    (analyticAt_snd.sub (analyticAt_fst.comp analyticAt_fst)).prod analyticAt_fst
  let g := fun q : Plane × ℝ => (F (p q,1)).2
  have hg : AnalyticAt ℝ g (x,s) :=
    analyticAt_snd.comp ((ha 1 (right_mem_Icc.mpr zero_le_one)).comp
      (f := fun q => (p q,1)) (x := (x,s)) (hp.prod analyticAt_const))
  refine ⟨g,hg,?_⟩
  filter_upwards [hp.continuousAt hU,hp.continuousAt hn] with q hq hD
  obtain ⟨h₀,hder⟩ := hA _ hq
  have hr := reaches_of_scaled (η := fun t => F (p q,t)) (f := f)
    (fun t ht => (hder t (hsub ht)).2.1) hD
  rw [h₀] at hr
  simpa [p,g] using hr

end Speissegger.Fixed
