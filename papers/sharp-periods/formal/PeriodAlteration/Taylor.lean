module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import PeriodAlteration.Monomial
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite Taylor expansion with algebraic remainder
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Vertical jets of an algebraic germ
-/

section Jets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def jet : ℕ → (E × ℂ → ℂ) → E × ℂ → ℂ
  | 0, f => f
  | k+1, f => fun x => D (jet k f) x (0,1)

variable {p : E × ℂ} {f g : E × ℂ → ℂ}

theorem Regular.jet [FiniteDimensional ℂ E] (hf : Regular f p) (k : ℕ) :
    Regular (jet k f) p := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.direction (0,1)

theorem jet_congr (h : f =ᶠ[𝓝 p] g) (k : ℕ) : jet k f =ᶠ[𝓝 p] jet k g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    filter_upwards [ih.eventually_nhds] with y hy
    have he : jet k f =ᶠ[𝓝 y] jet k g := hy
    simp only [jet,D,he.fderiv_eq]

theorem jet_slice (hf : AnalyticAt ℂ f p) (k : ℕ) :
    jet k f p = iteratedDeriv k (fun t => f (p.1,t)) p.2 := by
  have hA (i : ℕ) (y : E × ℂ) (hy : AnalyticAt ℂ f y) : AnalyticAt ℂ (jet i f) y := by
    induction i with
    | zero => exact hy
    | succ i ih => exact ((ContinuousLinearMap.apply ℂ ℂ (0,1)).analyticAt _).comp ih.fderiv
  induction k generalizing p with
  | zero => simp [jet]
  | succ k ih =>
    obtain ⟨x,b⟩ := p
    have h : (fun t => jet k f (x,t)) =ᶠ[𝓝 b] iteratedDeriv k (fun t => f (x,t)) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hf.eventually_analyticAt] with t ht
      exact ih ht
    change D (jet k f) (x,b) (0,1) = iteratedDeriv (k+1) (fun t => f (x,t)) b
    rw [D_vertical (hA k _ hf),D,fderiv_apply_one_eq_deriv,h.deriv_eq,iteratedDeriv_succ]

theorem exists_jet (hf : AnalyticAt ℂ f p) (hn : ¬ Null (fun t => f (p.1,t)) p.2) :
    ∃ k, jet k f p ≠ 0 := by
  by_contra! h
  have ha : AnalyticAt ℂ (fun t => f (p.1,t)) p.2 := hf.comp (analyticAt_const.prod analyticAt_id)
  have hb : analyticOrderAt (fun t => f (p.1,t)) p.2 ≠ ⊤ := fun he =>
    hn (analyticOrderAt_eq_top.mp he)
  obtain ⟨n,he⟩ := ENat.ne_top_iff_exists.mp hb
  have hle := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := n+1) ha).mpr
    (fun j _ => (jet_slice hf j).symm.trans (h j))
  rw [← he] at hle
  have : n+1 ≤ n := by exact_mod_cast hle
  omega

theorem jet_shift (hf : AnalyticAt ℂ f p) {a : E → ℂ} (ha : AnalyticAt ℂ a p.1)
    (k : ℕ) :
    jet k (fun y => f (y.1,y.2+a y.1)) (p.1,p.2-a p.1) = jet k f p := by
  let u := fun y : E × ℂ => (y.1,y.2+a y.1)
  let x := (p.1,p.2-a p.1)
  have he : u x = p := by simp [u,x]
  have hu : AnalyticAt ℂ u x := analyticAt_fst.prod (analyticAt_snd.add (ha.comp (x := x) analyticAt_fst))
  rw [jet_slice (hf.fun_comp_of_eq hu he),jet_slice hf]
  change iteratedDeriv k (fun t => f (p.1,t + a p.1)) (p.2-a p.1) = _
  rw [iteratedDeriv_comp_add_const k (fun t => f (p.1,t))]
  simp

end Jets

/-!
## Finite Taylor expansion with algebraic remainder
-/

section Taylor

def series {E : Type*} (d : ℕ) (a : ℕ → E → ℂ) (z : E × ℂ) :=
  ∑ k ∈ Finset.range d, z.2^k * a k z.1

def expand {E : Type*} (d : ℕ) (a : ℕ → E → ℂ) (H : E × ℂ → ℂ) (z : E × ℂ) :=
  series d a z + z.2^d * H z

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {t : ℂ} {f H : E × ℂ → ℂ} {a : ℕ → E → ℂ} {d k : ℕ}

theorem Regular.expanded (ha : ∀ k < d, Regular (a k) x) (hH : Regular H (x,t)) :
    Regular (expand d a H) (x,t) :=
  (Regular.sum _ fun k hk => ((PolyMap.snd.regular _).pow k).mul
    ((ha k (Finset.mem_range.mp hk)).pre (f := Prod.fst) .fst)).add
      (((PolyMap.snd.regular _).pow d).mul hH)

theorem Regular.vertical_extract [FiniteDimensional ℂ E] (hf : Regular f (x,0)) :
    ∃ a : E → ℂ, ∃ b : E × ℂ → ℂ, Regular a x ∧ Regular b (x,0) ∧
      ∀ᶠ z : E × ℂ in 𝓝 (x,0), f z = a z.1 + z.2 * b z := by
  let u : E → E × ℂ := fun y => (y,0)
  have hu : PolyMap u := PolyMap.identity.pair (.const 0)
  have he : ∀ y : E × ℂ, y-u y.1 = y.2 • ((0,1) : E × ℂ) := by
    rintro ⟨v,w⟩; simp [u]
  obtain ⟨b,hb,hh⟩ := hf.extract ((hu.comp .fst).regular _) rfl he
  exact ⟨fun y => f (u y),b,hf.pre (f := u) hu,hb,hh⟩

theorem Regular.taylor [FiniteDimensional ℂ E] (hf : Regular f (x,0)) (d : ℕ) :
    ∃ (a : ℕ → E → ℂ) (H : E × ℂ → ℂ), (∀ k < d, Regular (a k) x) ∧
      Regular H (x,0) ∧ f =ᶠ[𝓝 (x,0)] expand d a H := by
  induction d with
  | zero => exact ⟨0,f,fun _ h => by omega,hf,.of_forall fun t => by simp [expand,series]⟩
  | succ d ih =>
    obtain ⟨a,H,ha,hH,he⟩ := ih
    obtain ⟨c,b,hc,hb,hh⟩ := hH.vertical_extract
    let a' := Function.update a d c
    have he' k (hk : k < d) : a' k = a k := Function.update_of_ne hk.ne _ _
    have he'' : a' d = c := Function.update_self _ _ _
    refine ⟨a',b,?_,hb,?_⟩
    · intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hl|rfl
      · rw [he' k hl]; exact ha k hl
      · rwa [he'']
    · filter_upwards [he,hh] with z hz hq
      have ht : series (d+1) a' z = series d a z + z.2^d * c z.1 := by
        unfold series
        rw [Finset.sum_range_succ,he'']
        congr 1
        exact Finset.sum_congr rfl fun i hi => by rw [he' i (Finset.mem_range.mp hi)]
      rw [hz,expand,expand,ht,hq,pow_succ]
      ring

theorem deriv_remainder {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hk : k ≤ d) :
    iteratedDeriv k (fun t => t^d * g t) 0 = if k = d then d.factorial * g 0 else 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hg.contDiffAt]
  simp only [iteratedDeriv_fun_pow_zero]
  by_cases he : k = d
  · subst k
    rw [ite_eq_left rfl,Finset.sum_eq_single d]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro i hi
    have hh : i ≠ d := by have := Finset.mem_range.mp hi; omega
    simp [hh]

theorem deriv_series (c : ℕ → ℂ) (d k : ℕ) :
    iteratedDeriv k (fun t => ∑ i ∈ Finset.range d, t^i*c i) 0 =
      if k < d then k.factorial * c k else 0 := by
  have he (i : ℕ) : iteratedDeriv k (fun t : ℂ => t^i * c i) 0 = if k = i then k.factorial * c k else 0 := by
    change iteratedDeriv k (fun t : ℂ => t^i • c i) 0 = _
    rw [iteratedDeriv_smul_const (by fun_prop),iteratedDeriv_fun_pow_zero]
    split_ifs with h <;> simp_all
  rw [iteratedDeriv_fun_sum (by intros; fun_prop)]
  simp [he]

theorem jet_expansion (hH : AnalyticAt ℂ H (x,0)) (hf : AnalyticAt ℂ f (x,0))
    (he : f =ᶠ[𝓝 (x,0)] expand d a H) (hk : k ≤ d) :
    jet k f (x,0) = k.factorial * (if k < d then a k x else H (x,0)) := by
  have hu : AnalyticAt ℂ (fun t : ℂ => (x,t)) 0 := analyticAt_const.prod analyticAt_id
  have hh : AnalyticAt ℂ (fun t => H (x,t)) 0 := hH.comp hu
  have ha : (fun t => f (x,t)) =ᶠ[𝓝 0] fun t =>
      (∑ i ∈ Finset.range d, t^i*a i x) + t^d * H (x,t) := hu.continuousAt.eventually he
  rw [jet_slice hf,ha.iteratedDeriv_eq k,iteratedDeriv_fun_add (by fun_prop)
    (show ContDiffAt ℂ k (fun t : ℂ => t^d * H (x,t)) 0 from ((analyticAt_id.pow d).mul hh).contDiffAt),
    deriv_remainder hh hk,deriv_series (fun i => a i x)]
  rcases hk.lt_or_eq with h|rfl
  · simp [h,h.ne]
  · simp

end Taylor

end
end SharpPeriods.Alteration
