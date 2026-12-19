module

public import PeriodAlteration.Global

@[expose] public section

/-!
# The order in local parameters
-/

namespace SharpPeriods.Alteration

open Set Filter AlgebraicChart
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Implicit local parameterizations at every chart point
-/

section Laws

open AlgebraicChart

variable {n a : ℕ}

theorem branch (V : Affine n a) {p : Space (n+a)} (hp : p ∈ V.part) :
    ∃ u : Space n → Space (n+a), Regular u 0 ∧ u 0 = p ∧
      ∀ᶠ t in 𝓝 0, u t ∈ V.part ∧ V.u (u t) = V.u p + t := by
  let l := (splitSpace n a).symm
  let E := evaluate V.eqs
  let g (t : Space n) := E p + l (t,0)
  let h (x : Space n × Space (n+a)) := E x.2 - g x.1
  have he := PolyMap.evaluate V.eqs
  have hg : PolyMap g := (PolyMap.const _).add ((PolyMap.identity.pair (.const _)).post l.toContinuousLinearMap)
  have hh : PolyMap h := (he.comp .snd).sub (hg.comp .fst)
  have hz : h (0,p) = 0 := by simp [h,g,show ((0,0) : Space n × Space a) = 0 from rfl]
  have hn : Nonsingular h (0,p) := by
    have hi := (matrix_inj _ _).mp (V.nonsingular p hp.1)
    intro v hv
    apply hi
    rw [map_zero]
    have h₁ := ((he.analytic p).differentiableAt.hasFDerivAt.comp (0,p)
      (ContinuousLinearMap.snd ℂ (Space n) (Space (n+a))).hasFDerivAt)
    have h₂ := ((hg.analytic 0).differentiableAt.hasFDerivAt.comp (0,p)
      (ContinuousLinearMap.fst ℂ (Space n) (Space (n+a))).hasFDerivAt)
    have hd := congrArg (fun x : (Space n × Space (n+a)) →L[ℂ] Space (n+a) => x (0,v)) (h₁.sub h₂).fderiv
    change D h (0,p) (0,v) = D E p v - D g 0 0 at hd
    rw [D_zero,sub_zero,hv] at hd
    exact hd.symm
  obtain ⟨u,hu,h₀,hu'⟩ := (hh.regular _).solve hz hn
  refine ⟨u,hu,h₀,?_⟩
  have ht : V.domain ∈ 𝓝 (u 0) := by rw [h₀]; exact V.isOpen.mem_nhds hp.1
  filter_upwards [hu.analytic.continuousAt ht,hu'] with t h₁ h₂
  have hval : E (u t) = E p + l (t,0) := sub_eq_zero.mp h₂
  have hf := congrArg (splitSpace n a) hval
  rw [map_add,(splitSpace n a).apply_symm_apply] at hf
  refine ⟨⟨h₁,fun i => ?_⟩,congrArg Prod.fst hf⟩
  have he' := congrArg (fun z => z.2 i) hf
  simpa [E,hp.2 i] using he'

end Laws

/-!
## The order in local parameters
-/

section Order

open AlgebraicChart

variable {n : ℕ}

def active (e : Exp n) (p : Space n) (i : Fin n) := if p i = 0 then e i else 0

theorem mon_translate (e : Exp n) (p t : Space n) :
    mon e (p+t) = mon (active e p) t * mon (e-active e p) (p+t) := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : p i = 0 <;> simp [active,h]

theorem inactive_ne (e : Exp n) (p : Space n) : mon (e-active e p) p ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  by_cases h : p i = 0 <;> simp [active,h]

theorem active_le (e : Exp n) (p : Space n) : degree (active e p) ≤ degree e := by
  apply Finset.sum_le_sum
  intro i _
  unfold active; split <;> simp

variable {f : Space n → ℂ} (A : Chart f) {p : Space (n+A.a)}

def Chart.order (A : Chart f) (p : Space (n+A.a)) := degree (active A.e (A.V.u p))

theorem Chart.normal_at (hp : p ∈ A.V.part) {v : Space n → Space (n+A.a)}
    (hv : Regular v 0) (he : v 0 = p)
    (hu : ∀ᶠ t in 𝓝 0, v t ∈ A.V.part ∧ A.V.u (v t) = A.V.u p + t) :
    ∃ u, Regular u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 0,
      f (evaluate A.π (v t)) = mon (active A.e (A.V.u p)) t * u t := by
  let e := A.e - active A.e (A.V.u p)
  let u t := mon e (A.V.u p + t) * pol A.unit (v t)
  refine ⟨u,((mon_regular _ _).pre ((PolyMap.const _).add .identity)).mul
    (hv.post (PolyMap.mv _)),?_,?_⟩
  · simpa [u,he,e,pol] using mul_ne_zero (inactive_ne A.e (A.V.u p)) (A.inv _ hp)
  filter_upwards [hu] with t ht
  rw [A.eqn _ ht.1,ht.2,mon_translate,mul_assoc]
  rfl

/-- The unit in the local monomial identity is nonzero. In particular a
diagonal parameter line sees exactly the displayed vanishing order. -/
theorem Chart.order_line (hp : p ∈ A.V.part) :
    ∃ γ : ℂ → Space (n+A.a), Regular γ 0 ∧ γ 0 = p ∧
      (∀ᶠ t in 𝓝 0, γ t ∈ A.V.part ∧ A.V.u (γ t) = A.V.u p + fun _ => t) ∧
      analyticOrderAt (fun t => f (evaluate A.π (γ t))) 0 = A.order p := by
  obtain ⟨v,hv,he,hu⟩ := branch A.V hp
  obtain ⟨u,hr,hn,h⟩ := A.normal_at hp hv he hu
  let l : ℂ → Space n := fun t _ => t
  have hl : PolyMap l := PolyMap.pi fun _ => .identity
  have ht : Tendsto l (𝓝 0) (𝓝 0) := (hl.analytic _).continuousAt
  have hv' := hv.pre (f := l) hl
  have hr' := hr.pre (f := l) hl
  let g t := f (evaluate A.π (v (l t)))
  have hh : g =ᶠ[𝓝 0] fun t => t ^ (A.order p) * u (l t) := by
    filter_upwards [ht.eventually h] with t hx
    change g t = mon _ (l t) * _ at hx
    rw [hx,mon]
    exact congrArg (· * u (l t)) (Finset.prod_pow_eq_pow_sum _ _ t)
  have ha : AnalyticAt ℂ g 0 := ((analyticAt_id.pow _).mul hr'.analytic).congr hh.symm
  refine ⟨fun t => v (l t),hv',he,ht.eventually hu,ha.analyticOrderAt_eq_natCast.mpr ?_⟩
  exact ⟨_,hr'.analytic,hn,by
    filter_upwards [hh] with t h₀
    simpa only [sub_zero,smul_eq_mul] using h₀⟩

theorem bounded_alteration {P : Boxes.CPoly n} (hP : P ≠ 0) :
    ∃ (s : Finset (Chart (pol P))) (M : ℕ), CompactLifting s ∧
      ∀ A ∈ s, ∀ p ∈ A.V.part, A.order p ≤ M := by
  obtain ⟨s,hs⟩ := global_alteration hP
  exact ⟨s,s.sup fun A => degree A.e,hs,fun A hA p _ =>
    (active_le A.e (A.V.u p)).trans (Finset.le_sup (f := fun A => degree A.e) hA)⟩

end Order

end
end SharpPeriods.Alteration
