module

public import PeriodAlteration.Order
public import PeriodAlteration.Tuples

@[expose] public section

/-!
# Ramification and change of root scale
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Degree of a monomial factor after pullback
-/

section Degree

variable {n k m : ℕ} {f g u : Space n → ℂ}

def diagonal (n : ℕ) (t : ℂ) : Space n := fun _ => t

theorem diagonal_poly (n : ℕ) : PolyMap (diagonal n) :=
  PolyMap.pi fun _ => .identity

def ord (f : Space n → ℂ) := analyticOrderAt (fun t => f (diagonal n t)) 0

theorem mon_order {e : Exp n} (hu : Regular u 0) (hn : u 0 ≠ 0)
    (h : ∀ᶠ x in 𝓝 0, f x = mon e x * u x) : ord f = degree e := by
  have hl := diagonal_poly n
  have ht : Tendsto (diagonal n) (𝓝 0) (𝓝 0) := (hl.analytic _).continuousAt
  have hv : AnalyticAt ℂ (fun t => u (diagonal n t)) 0 := (hu.pre (f := diagonal n) (x := 0) hl).analytic
  have he : (fun t => f (diagonal n t)) =ᶠ[𝓝 0] fun t => t ^ degree e * u (diagonal n t) := by
    filter_upwards [ht.eventually h] with t hx
    exact hx.trans (congrArg (· * u (diagonal n t)) (Finset.prod_pow_eq_pow_sum _ _ t))
  have ha : AnalyticAt ℂ (fun t => f (diagonal n t)) 0 := ((analyticAt_id.pow _).mul hv).congr he.symm
  refine ha.analyticOrderAt_eq_natCast.mpr ⟨_,hv,hn,?_⟩
  filter_upwards [he] with t h₀
  simpa only [sub_zero,smul_eq_mul] using h₀

def Bounded (k : ℕ) (f : Space n → ℂ) := Normal f ∧ ord f ≤ k

theorem Bounded.degree (h : Bounded k f) {e : Exp n} (hu : Regular u 0) (hn : u 0 ≠ 0)
    (he : ∀ᶠ x in 𝓝 0, f x = mon e x * u x) : Alteration.degree e ≤ k := by
  have h' := h.2
  rw [mon_order hu hn he] at h'
  exact_mod_cast h'

theorem bounded {e : Exp n} (he : degree e ≤ k) (hu : Regular u 0) (hn : u 0 ≠ 0)
    (h : ∀ᶠ x in 𝓝 0, f x = mon e x * u x) : Bounded k f := by
  refine ⟨⟨e,u,hu,hn,h⟩,?_⟩
  rw [mon_order hu hn h]
  exact_mod_cast he

theorem Bounded.congr (h : Bounded k f) (he : f =ᶠ[𝓝 0] g) : Bounded k g := by
  obtain ⟨e,u,hu,hn,h'⟩ := h.1
  exact bounded (h.degree hu hn h') hu hn ((he.and h').mono fun _ h => h.1.symm.trans h.2)

theorem Bounded.factor (h : Bounded k (fun x => f x * g x))
    (hf : Regular f 0) (hg : Regular g 0) : Bounded k f := by
  refine ⟨(h.1.factors hf hg).1,?_⟩
  have ht := diagonal_poly n
  have hh := analyticOrderAt_mul (hf.pre (f := diagonal n) (x := 0) ht).analytic (hg.pre (f := diagonal n) (x := 0) ht).analytic
  change ord (fun x => f x * g x) = ord f + ord g at hh
  exact (le_self_add.trans_eq hh.symm).trans h.2

theorem Bounded.ramified (h : Bounded k f) {l : ℕ} (hl : l ≠ 0) :
    Bounded (k*l) (fun x => f (powers l x)) := by
  obtain ⟨e,u,hu,hn,he⟩ := h.1
  have ha : Alteration.degree (fun i => e i * l) ≤ k*l := by
    simpa [Alteration.degree,Finset.sum_mul] using Nat.mul_le_mul_right l (h.degree hu hn he)
  have hv := powers_regular l (0 : Space n)
  have hu' : Regular u (powers l 0) := by simpa [hl] using hu
  apply bounded ha (hu'.comp hv) (by simpa [hl] using hn)
  have ht : Tendsto (powers l : Space n → Space n) (𝓝 0) (𝓝 0) := by
    simpa [hl] using hv.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually he] with t hh
  simpa only [mon_powers] using hh

theorem nonzero_pow (hf : Regular f 0) (hn : ¬ Null f 0) (k : ℕ) :
    ¬ Null (fun t => f t ^ k) 0 := by
  induction k with
  | zero => apply nonzero_of_value; simp
  | succ k ih => simpa only [pow_succ] using nonzero_mul (hf.pow k) hf ih hn

end Degree

/-!
## A single descent polynomial for the entire factor tree
-/

section Control

namespace Clusters

variable {n d D r m k : ℕ} {P : Probe.Source n d D} {S : Probe.Projection P}
  {β : Space m → Space n} {c : Space m → Space r}

/-- The roots of the current polynomial come from the initial polynomial
by an affine substitution. The scale may vanish on the divisor. -/
structure Traces (P : Probe.Source n d D) (β : Space m → Space n) (c : Space m → Space r) where
  a : Space m → ℂ
  b : Space m → ℂ
  shift : Regular a 0
  scale : Regular b 0
  nonzero : ¬ Null b 0
  roots : ∀ᶠ x in 𝓝 0, ∀ v, (form (c x)).IsRoot v → P.roots (β x) (a x+b x*v)

structure Control (S : Probe.Projection P) (β : Space m → Space n)
    (c : Space m → Space r) (k : ℕ) : Prop where
  le : r ≤ d
  reg : Regular c 0
  base : Regular β 0
  bound : Bounded k (fun x => pol S.A (β x))
  trace : Nonempty (Traces P β c)

def entry (c : Space m → Space r) (j : ℕ) (x : Space m) := (form (move (c x))).coeff j

theorem Control.entry (h : Control S β c k) (i : ℕ) : Regular (Clusters.entry c i) 0 :=
  (h.reg.post move_poly).post (form_poly i)

theorem Traces.witness (h : Traces P β c) (hr : 0 < r) :
    ∀ᶠ x in 𝓝 0, ∃ z : Space r, P.tuple (β x) z ∧
      ∀ i, Probe.coeff i z = h.b x^(r-i) * entry c i x := by
  filter_upwards [h.roots] with x hx
  obtain ⟨v,hv⟩ := tuple (form_monic (c x)) (form_nat (c x))
  refine ⟨fun i => h.a x+h.b x*v i,fun i => hx _ (hv.symm ▸ factors_root v i),fun i => ?_⟩
  unfold Probe.coeff entry
  rw [centered_affine _ hr,Polynomial.coeff_scaleRoots,← move_factors hr hv,form_nat,mul_comm]

theorem test {p : Space r → ℂ} (hp : Probe.Provides P p S.A) {w f : Space m → ℂ}
    (hβ : Regular β 0) (hb : Bounded k (fun x => pol S.A (β x)))
    (hw : Regular w 0) (hn : ¬ Null w 0) (hf : Regular f 0)
    (he : ∀ᶠ x in 𝓝 0, ∃ z, P.tuple (β x) z ∧ w x * f x = p z) :
    Null f 0 ∨ Bounded k f := by
  by_cases h : Null f 0
  · exact .inl h
  obtain ⟨u,hu,hg⟩ := hp _ 0 β _ hβ (hw.mul hf) he (nonzero_mul hw hf hn h)
  have hh : Bounded k (fun x => f x * (w x * u x)) := by
    refine hb.congr ?_
    filter_upwards [hg] with x hx
    rw [hx,mul_comm (w x),mul_assoc]
  exact .inr (hh.factor hf (hw.mul hu))

theorem Control.lower (h : Control S β c k) (i : ℕ) (hi : i < r) :
    Null (Clusters.entry c i) 0 ∨ Bounded k (Clusters.entry c i) := by
  obtain ⟨v⟩ := h.trace
  apply test (S.coeff r h.le i hi) h.base h.bound (v.scale.pow (r-i))
    (nonzero_pow v.scale v.nonzero (r-i)) (h.entry i)
  filter_upwards [v.witness (by omega)] with x hx
  obtain ⟨z,hz,he⟩ := hx
  exact ⟨z,hz,(he _).symm⟩

theorem Control.diff (h : Control S β c k) (i j : ℕ) (hi : i < r) (hj : j < r) :
    Null (comparison r (Clusters.entry c) i j) 0 ∨ Bounded k (comparison r (Clusters.entry c) i j) := by
  obtain ⟨v⟩ := h.trace
  let l := (r-i)*(r-j)
  apply test (S.comparison r h.le i hi j hj) h.base h.bound (v.scale.pow l)
    (nonzero_pow v.scale v.nonzero l) (((h.entry i).pow _).sub ((h.entry j).pow _))
  filter_upwards [v.witness (by omega)] with x hx
  obtain ⟨z,hz,he⟩ := hx
  refine ⟨z,hz,?_⟩
  simp only [Probe.comparison,he,mul_pow,← pow_mul,l,mul_comm (r-j),mul_sub]

theorem Control.prepared (h : Control S β c k) : Prepared r (Clusters.entry c) :=
  ⟨fun i hi => (h.lower i hi).imp_right And.left,fun i hi j hj => (h.diff i j hi hj).imp_right And.left⟩

end Clusters

end Control

/-!
## Ramification and change of root scale
-/

section Traces

variable {n m j : ℕ}

theorem Regular.power_pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space n → E} (hf : Regular f 0) (h : j ≠ 0) : Regular (fun t => f (powers j t)) 0 := by
  have hh : Regular f (powers j 0) := by simpa [h] using hf
  exact hh.comp (powers_regular j _)

theorem powers_tendsto (h : j ≠ 0) : Tendsto (powers j : Space n → _) (𝓝 0) (𝓝 0) := by
  simpa [h] using (powers_regular j (0 : Space n)).analytic.continuousAt.tendsto

theorem powers_nonzero {f : Space n → ℂ} (hf : Regular f 0) (hn : ¬ Null f 0) (h : j ≠ 0) :
    ¬ Null (fun t => f (powers j t)) 0 :=
  (powers_dom h).full.nonzero (powers_regular _ _).analytic.continuousAt
    (by simpa [h] using hf.analytic) (by simpa [h] using hn)

@[simp] theorem powers_mul (j k : ℕ) (x : Space n) : powers j (powers k x) = powers (j*k) x := by
  ext i; simp only [powers,← pow_mul,Nat.mul_comm]

@[simp] theorem powers_one (x : Space n) : powers 1 x = x := by ext; simp [powers]

namespace Clusters

variable {d D r s k : ℕ} {P : Probe.Source n d D} {S : Probe.Projection P}
  {β : Space m → Space n} {c : Space m → Space r} {v : Space m → Space s}

theorem Control.ramified (h : Control S β c k) (hj : j ≠ 0) :
    Control S (fun t => β (powers j t)) (fun t => c (powers j t)) (k*j) := by
  obtain ⟨w⟩ := h.trace
  refine ⟨h.le,h.reg.power_pull hj,h.base.power_pull hj,h.bound.ramified hj,?_⟩
  exact ⟨⟨_,_,w.shift.power_pull hj,w.scale.power_pull hj,powers_nonzero w.scale w.nonzero hj,
    (powers_tendsto hj).eventually w.roots⟩⟩

theorem Control.change (h : Control S β c k) (hs : s ≤ r) (hv : Regular v 0)
    {u t : Space m → ℂ} (hu : Regular u 0) (ht : Regular t 0) (hn : ¬ Null t 0)
    (he : ∀ᶠ x in 𝓝 0, ∀ z, (form (v x)).IsRoot z → (form (c x)).IsRoot (u x+t x*z)) :
    Control S β v k := by
  obtain ⟨w⟩ := h.trace
  refine ⟨hs.trans h.le,hv,h.base,h.bound,
    ⟨⟨_,_,w.shift.add (w.scale.mul hu),w.scale.mul ht,nonzero_mul w.scale ht w.nonzero hn,?_⟩⟩⟩
  filter_upwards [w.roots,he] with x hx he' z hz
  simpa only [mul_add,add_assoc,mul_assoc] using hx _ (he' z hz)

theorem Control.divisor (h : Control S β c k) (hs : s ≤ r) (hv : Regular v 0)
    (he : ∀ᶠ x in 𝓝 0, form (v x) ∣ form (c x)) : Control S β v k := by
  apply h.change (u := fun _ => 0) (t := fun _ => 1) hs hv (.const _ _) (.const _ _) (nonzero_of_value one_ne_zero)
  filter_upwards [he] with x hx z hz
  simp only [zero_add,one_mul]
  exact Polynomial.dvd_iff_isRoot.mp ((Polynomial.dvd_iff_isRoot.mpr hz).trans hx)

end Clusters

end Traces

end
end SharpPeriods.Alteration
