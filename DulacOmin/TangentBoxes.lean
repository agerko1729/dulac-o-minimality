module

public import Hilbert16.Assembly.Box

@[expose] public section

/-!
# Analytic flow boxes for fields defined locally

Adapted from `arc` and `box` in Alex Gerko's
[`Hilbert16/Assembly/Box.lean`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Hilbert16/Assembly/Box.lean),
distributed under 0BSD. Only analyticity along the reference arc is used.
-/

noncomputable section

open Dulac Hilbert16 Hilbert16.Holonomy Filter Set Function
open scoped Topology ContDiff

namespace DulacOmin.Tangency

variable {V : Plane → Plane} {x : Plane} {T : ℝ}

theorem arcAt (hT : 0 ≤ T) {γ : ℝ → Plane}
    (ha : ∀ t ∈ Icc 0 T, AnalyticAt ℝ V (γ t))
    (h₀ : γ 0 = x) (hd : ∀ t ∈ Icc 0 T, HasDerivAt γ (V (γ t)) t) :
    ∃ A : Arc V x T, ∀ t ∈ Icc 0 T, A.flow (0,t) = γ t := by
  let F := fun p : ℝ × Plane => V p.2
  have h : ∀ t ∈ Icc 0 T, GermFlow.Solution F 0 γ t :=
    fun t ht => ⟨hd _ ht,(ha t ht).comp_of_eq analyticAt_snd rfl⟩
  obtain ⟨f,U,hU,δ,hδ,href,hf⟩ := GermFlow.analytic_along 0 hT h
  let k := fun r => ((0:ℝ),sectionAt V x r)
  have hk (r) : AnalyticAt ℝ k r := analyticAt_const.prod (Rotation.point_analytic ..)
  have he : k 0 = (0,γ 0) := by simp [k,h₀]
  let g := fun p : Plane => f (k p.1,p.2)
  have hrun : ∀ᶠ r in 𝓝 (0:ℝ), g (r,0) = sectionAt V x r ∧
      ∀ t ∈ Ioo (-δ) (T+δ), AnalyticAt ℝ g (r,t) ∧
        HasDerivAt (fun s => g (r,s)) (V (g (r,t))) t := by
    filter_upwards [(hk 0).continuousAt (he.symm ▸ hU)] with r hr
    refine ⟨(hf _ hr).1,fun t ht => ?_⟩
    obtain ⟨ha,hd,_⟩ := (hf _ hr).2 _ ht
    exact ⟨ha.comp_of_eq (((hk r).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl,hd⟩
  exact ⟨⟨g,δ,hδ,hrun⟩,fun t ht => by simpa [g,he] using href t ht⟩

theorem boxAt (ha : AnalyticAt ℝ V x) (hn : V x ≠ 0) : Nonempty (Box V x) := by
  let γ := fun t : ℝ => x+t • V x
  have h₀ : γ 0 = x := by simp [γ]
  have hd : ∀ t ∈ Icc 0 0, HasDerivAt γ (V (γ t)) t := by
    intro t ht
    have ht' := le_antisymm ht.2 ht.1
    subst t
    rw [h₀]
    exact (((hasDerivAt_id' 0).smul_const (V x)).const_add x).congr_deriv (one_smul _ _)
  have hv (t : ℝ) (ht : t ∈ Icc 0 0) : AnalyticAt ℝ V (γ t) := by
    rw [le_antisymm ht.2 ht.1, h₀]
    exact ha
  obtain ⟨A,_⟩ := arcAt le_rfl hv h₀ hd
  let L := fderiv ℝ A.flow 0
  have hi : Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have he : w.1 • Rotation.J (V x) + w.2 • V x = 0 := (A.derivative le_rfl w).symm.trans hw
    have h := congrArg (det (V x)) he
    have h' : w.1 * det (V x) (Rotation.J (V x)) = 0 := by
      simp [det,-mul_eq_zero] at h ⊢
      linear_combination h
    have h₁ := (mul_eq_zero.mp h').resolve_right (Rotation.det_J_pos hn).ne'
    rw [h₁,zero_smul,zero_add,smul_eq_zero] at he
    exact Prod.ext h₁ (he.resolve_right hn)
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩).toContinuousLinearEquiv
  have ha' : AnalyticAt ℝ A.flow 0 := A.analytic ⟨le_rfl,le_rfl⟩
  have hd' : HasFDerivAt A.flow (e : Plane →L[ℝ] Plane) 0 := ha'.differentiableAt.hasFDerivAt
  have hc := ha'.contDiffAt (n := ω)
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hd' hω
  let c := hc.localInverse hd' hω
  have hl : ∀ᶠ q in 𝓝 (0:Plane), c (A.flow q) = q := hs.eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (A.flow 0), A.flow (c y) = y := hs.eventually_right_inverse
  have hb : AnalyticAt ℝ c (A.flow 0) := (hc.to_localInverse hd' hω).analyticAt
  have he := hl.self_of_nhds
  rw [A.base] at hr hb he
  exact ⟨⟨A,c,he,hb,hl,hr⟩⟩

end DulacOmin.Tangency
