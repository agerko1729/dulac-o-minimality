module

public import PeriodAlteration.Monomial
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing exponents

After removal of the common monomial, incomparable terms have
disjoint nonempty supports. Their difference vanishes at the
origin but cannot vanish identically on any coordinate hyperplane.
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A divisor of a normal-crossings germ
-/

section Factors

variable {n : ℕ} {f g : Space n → ℂ}

theorem Normal.regular (h : Normal f) : Regular f 0 := by
  obtain ⟨a,u,hu,_,he⟩ := h
  exact ((mon_regular a 0).mul hu).congr (he.mono fun _ h => h.symm)

theorem Normal.nonzero (h : Normal f) : ¬ Null f 0 := by
  obtain ⟨a,u,hu,hn,he⟩ := h
  intro h
  exact nonzero_mul (mon_regular a 0) hu (mon_nonzero a) (nonzero_of_value hn)
    ((he.and h).mono fun _ h => h.1.symm.trans h.2)

theorem Normal.axis (i : Fin n) : Normal (axis i) :=
  (Normal.monomial (Pi.single i 1)).congr (.of_forall (mon_single i))

theorem split_exp {a : Exp n} (h : a ≠ 0) : ∃ (i : Fin n) (b : Exp n), a = Pi.single i 1 + b := by
  have hh : ∃ i, a i ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  obtain ⟨i,hi⟩ := hh
  refine ⟨i,Function.update a i (a i-1),?_⟩
  ext j
  by_cases hj : j = i
  · subst j; simp; omega
  · simp [hj]

def degree (a : Exp n) := ∑ i, a i

theorem degree_step (i : Fin n) (a : Exp n) : degree (Pi.single i 1+a) = 1+degree a := by
  simp [degree,Finset.sum_add_distrib,Pi.single_apply]

theorem normal_factors {a : Exp n} {u : Space n → ℂ} (hu : Regular u 0) (hn : u 0 ≠ 0)
    (hf : Regular f 0) (hg : Regular g 0)
    (he : ∀ᶠ x in 𝓝 0, f x*g x = mon a x*u x) : Normal f ∧ Normal g := by
  generalize ha : degree a = d
  induction d using Nat.strong_induction_on generalizing a f g with
  | h d ih =>
    by_cases h : a = 0
    · subst a
      have hval : f 0*g 0 = u 0 := by simpa using he.self_of_nhds
      have hne : f 0*g 0 ≠ 0 := hval.symm ▸ hn
      exact ⟨.unit hf (left_ne_zero_of_mul hne),.unit hg (right_ne_zero_of_mul hne)⟩
    obtain ⟨i,b,rfl⟩ := split_exp h
    rw [degree_step] at ha
    have hl : degree b < d := by omega
    simp_rw [mon_add,mon_single,mul_assoc] at he
    have hw : Null (fun x => f (wipe i x)*g (wipe i x)) 0 := by
      filter_upwards [(wipe_cont i).eventually he] with x hx
      simpa only [show wipe i x i = 0 from axis_wipe i x,zero_mul] using hx
    have reduce {p q : Space n → ℂ} (hp : Regular p 0) (hq : Regular q 0)
        (hpq : ∀ᶠ x in 𝓝 0, p x*q x = x i*(mon b x*u x))
        (hw : Null (fun x => p (wipe i x)) 0) : Normal p ∧ Normal q := by
      obtain ⟨p',hp',hd⟩ := hp.divide_axis i hw
      have hmul : ∀ᶠ x in 𝓝 0, p' x*q x = mon b x*u x := by
        refine cancel_germ (hp'.mul hq) ((mon_regular b 0).mul hu) ((axis_poly i).regular 0)
          (axis_nonzero i) ?_
        filter_upwards [hpq,hd] with x hq' hd'
        simpa only [hd',axis,mul_assoc] using hq'
      obtain ⟨h₁,h₂⟩ := ih (degree b) hl hp' hq hmul rfl
      exact ⟨((Normal.axis i).mul h₁).congr (hd.mono fun _ h => h.symm),h₂⟩
    rcases null_mul (hf.wiped i).analytic (hg.wiped i).analytic hw with hp|hq
    · exact reduce hf hg he hp
    · exact (reduce hg hf (he.mono fun _ h => (mul_comm _ _).trans h) hq).symm

theorem Normal.factors (h : Normal (fun x => f x*g x)) (hf : Regular f 0) (hg : Regular g 0) :
    Normal f ∧ Normal g := by
  obtain ⟨a,u,hu,hn,he⟩ := h
  exact normal_factors hu hn hf hg he

theorem Normal.each {ι : Type*} {s : Finset ι} {u : ι → Space n → ℂ}
    (h : Normal (fun x => ∏ i ∈ s, u i x)) (hu : ∀ i ∈ s, Regular (u i) 0) :
    ∀ i ∈ s, Normal (u i) := by
  classical
  intro i hi
  have hr := Regular.prod (s.erase i) (fun j hj => hu j (Finset.mem_of_mem_erase hj))
  have hh := h.congr (.of_forall fun x => (Finset.mul_prod_erase s (fun j => u j x) hi).symm)
  exact (hh.factors (hu i hi) hr).1

end Factors

/-!
## Comparing exponents
-/

section Comparison

variable {n : ℕ} {a b : Exp n} {u v : Space n → ℂ}

def binomial (a b : Exp n) (u v : Space n → ℂ) (x : Space n) :=
  mon a x * u x - mon b x * v x

theorem binomial_regular (a b : Exp n) (hu : Regular u 0) (hv : Regular v 0) :
    Regular (binomial a b u v) 0 :=
  ((mon_regular a 0).mul hu).sub ((mon_regular b 0).mul hv)

theorem untouched (hu : Regular u 0) (hu' : u 0 ≠ 0) {i j : Fin n}
    (hi : a i = 0) (hj : a j = 0) (hk : b j ≠ 0) :
    ¬ Null (fun x => binomial a b u v (wipe i x)) 0 := by
  intro he
  apply mon_nonzero a
  have h := (wipe_cont j).eventually he
  have ha := ((wipe_cont i).comp (wipe_cont j)).eventually (hu.analytic.continuousAt.eventually_ne hu')
  filter_upwards [h,ha] with x hx hu
  have hz : wipe i (wipe j x) j = 0 := by
    by_cases h : j = i <;> simp [wipe,h]
  change binomial a b u v (wipe i (wipe j x)) = 0 at hx
  rw [binomial,mon_wipe hi,mon_wipe hj,mon_vanish hk hz,zero_mul,sub_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_right hu

theorem incompatible (hu : Regular u 0) (hv : Regular v 0) (hu' : u 0 ≠ 0) (hv' : v 0 ≠ 0)
    (ha : ∃ i, a i ≠ 0) (hb : ∃ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ b i = 0) :
    ¬ Null (binomial a b u v) 0 ∧ ¬ Normal (binomial a b u v) := by
  obtain ⟨j,hj⟩ := ha
  obtain ⟨k,hk⟩ := hb
  have hi (i : Fin n) : ¬ Null (fun x => binomial a b u v (wipe i x)) 0 := by
    rcases hd i with h | h
    · exact untouched hu hu' h ((hd k).resolve_right hk) hk
    intro hh
    apply untouched (v := u) hv hv' h ((hd j).resolve_left hj) hj
    filter_upwards [hh] with t ht
    exact sub_eq_zero.mpr (sub_eq_zero.mp ht).symm
  have hz : binomial a b u v 0 = 0 := by
    rw [binomial,mon_vanish hj (x := 0) rfl,mon_vanish hk (x := 0) rfl]
    simp
  refine ⟨fun h => hi j ((wipe_cont j).eventually h),?_⟩
  rintro ⟨c,w,_,hwn,he⟩
  by_cases hc : c = 0
  · subst c
    have h : w 0 = 0 := by simpa [hz] using he.self_of_nhds.symm
    exact hwn h
  obtain ⟨i,d,rfl⟩ := split_exp hc
  apply hi i
  filter_upwards [(wipe_cont i).eventually he] with x hx
  rw [hx,mon_add,mon_single,show wipe i x i = 0 from axis_wipe i x,zero_mul,zero_mul]

theorem compare_exp (hu : Regular u 0) (hv : Regular v 0) (hu' : u 0 ≠ 0) (hv' : v 0 ≠ 0)
    (h : Null (binomial a b u v) 0 ∨ Normal (binomial a b u v)) :
    (∀ i, a i ≤ b i) ∨ (∀ i, b i ≤ a i) := by
  by_contra! he
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := he
  let c i := min (a i) (b i)
  let p i := a i - b i
  let q i := b i - a i
  have hc : a = c+p := by ext i; dsimp [c,p]; omega
  have hd : b = c+q := by ext i; dsimp [c,q]; omega
  have eq : binomial a b u v = fun x => mon c x * binomial p q u v x := by
    funext x
    rw [hc,hd,binomial,binomial,mon_add,mon_add]
    ring
  have hp : p j ≠ 0 := by unfold p; omega
  have hq : q k ≠ 0 := by unfold q; omega
  have hf : ∀ i, p i = 0 ∨ q i = 0 := by intro i; unfold p q; omega
  have h₁ := incompatible hu hv hu' hv' ⟨j,hp⟩ ⟨k,hq⟩ hf
  rw [eq] at h
  rcases h with h|h
  · exact nonzero_mul (mon_regular c 0) (binomial_regular p q hu hv) (mon_nonzero c) h₁.1 h
  · exact h₁.2 (h.factors (mon_regular c 0) (binomial_regular p q hu hv)).2

end Comparison

end
end SharpPeriods.Alteration
