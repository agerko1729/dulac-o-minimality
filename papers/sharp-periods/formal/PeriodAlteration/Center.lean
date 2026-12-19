module

public import PeriodAlteration.Taylor

@[expose] public section

/-!
# Order decrease after scaling

A centered polynomial with a nonzero lower coefficient cannot
have a root of maximal multiplicity anywhere.
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Centering the last coordinate by a nonsingular equation

The center kills the next-to-leading Taylor coefficient as a germ.
At the base point every lower coefficient vanishes.
-/

section Center

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : E × ℂ → ℂ} {x : E} {b : ℂ}

def shift (a : E → ℂ) (z : E × ℂ) := (z.1,z.2 + a z.1)

theorem Regular.shiftMap {a : E → ℂ} (ha : Regular a x) (t : ℂ) :
    Regular (shift a) (x,t) :=
  (PolyMap.fst.regular _).pair ((PolyMap.snd.regular _).add (ha.pre (f := Prod.fst) .fst))

structure Centered (f : E × ℂ → ℂ) (x : E) (b : ℂ) (d : ℕ) where
  mid : E → ℂ
  coeff : ℕ → E → ℂ
  tail : E × ℂ → ℂ
  mid_reg : Regular mid x
  mid_value : mid x = b
  coeff_reg : ∀ k < d, Regular (coeff k) x
  tail_reg : Regular tail (x,0)
  expansion : (fun z => f (shift mid z)) =ᶠ[𝓝 (x,0)] expand d coeff tail
  centered : Null (coeff (d-1)) x
  lower : ∀ k < d, coeff k x = 0
  leading : tail (x,0) ≠ 0

theorem Regular.center [FiniteDimensional ℂ E] (hf : Regular f (x,b))
    {d : ℕ} (hd : 0 < d) (hl : ∀ k < d, Alteration.jet k f (x,b) = 0)
    (hn : Alteration.jet d f (x,b) ≠ 0) : Nonempty (Centered f x b d) := by
  let k := d-1
  have hk : k < d := by unfold k; omega
  have he : k+1 = d := by unfold k; omega
  have hq : Nonsingular (Alteration.jet k f) (x,b) := by
    intro t ht
    have hh : ((0 : E),t) = t • ((0 : E), (1 : ℂ)) := by simp
    rw [hh,D,map_smul,smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_right (show Alteration.jet (k+1) f (x,b) ≠ 0 by rwa [he])
  obtain ⟨m,hm,hb,hz⟩ := (hf.jet k).solve (hl _ hk) hq
  let g := fun z => f (shift m z)
  have hy : shift m (x,0) = (x,b) := by simp [shift,hb]
  have hg : Regular g (x,0) := (hy.symm ▸ hf).comp (hm.shiftMap 0)
  obtain ⟨a,H,ha,hH,hex⟩ := hg.taylor d
  have hj (i : ℕ) : Alteration.jet i g (x,0) = Alteration.jet i f (x,b) := by
    simpa [g,shift,hb] using jet_shift hf.analytic hm.analytic i
  refine ⟨⟨m,a,H,hm,hb,ha,hH,hex,?_,?_,?_⟩⟩
  · have hx : Tendsto (fun y : E => (y,(0 : ℂ))) (𝓝 x) (𝓝 (x,0)) :=
      continuousAt_id.prodMk continuousAt_const
    have hy' : Tendsto (fun y : E => (y,m y)) (𝓝 x) (𝓝 (x,b)) := by
      rw [← hb]; exact continuousAt_id.prodMk hm.analytic.continuousAt
    filter_upwards [hm.analytic.eventually_analyticAt,hy'.eventually hf.analytic.eventually_analyticAt,
      hx.eventually hg.analytic.eventually_analyticAt,hx.eventually hH.analytic.eventually_analyticAt,
      hx.eventually hex.eventually_nhds,hz] with y h₁ h₂ h₃ h₄ h₅ h₆
    have hj' : Alteration.jet k g (y,0) = 0 := by
      simpa [g,shift,h₆] using jet_shift h₂ h₁ k
    have hh := jet_expansion h₄ h₃ h₅ hk.le
    rw [hj',ite_eq_left hk] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · intro i hi
    have hh := jet_expansion hH.analytic hg.analytic hex hi.le
    rw [hj,hl _ hi,ite_eq_left hi] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · intro h
    have hh := jet_expansion hH.analytic hg.analytic hex (le_refl d)
    rw [hj,ite_eq_right (Nat.lt_irrefl d),h,mul_zero] at hh
    exact hn hh

end Center

/-!
## Order decrease after scaling
-/

section Decrease

def polynomial (d : ℕ) (a : ℕ → ℂ) (u : ℂ) (t : ℂ) :=
  (∑ i ∈ Finset.range d, t^i*a i) + t^d*u

theorem deriv_term (k i : ℕ) (c b : ℂ) :
    iteratedDeriv k (fun t => t^i*c) b = (i.descFactorial k : ℂ) * b^(i-k) * c := by
  change iteratedDeriv k (fun t : ℂ => t^i • c) b = _
  rw [iteratedDeriv_smul_const (by fun_prop),iteratedDeriv_pow,smul_eq_mul]

theorem order_decreases {d : ℕ} (hd : 0 < d) {a : ℕ → ℂ} {u : ℂ}
    (hu : u ≠ 0) (hc : a (d-1) = 0) (ha : ∃ i < d, a i ≠ 0) (b : ℂ) :
    ∃ i < d, iteratedDeriv i (polynomial d a u) b ≠ 0 := by
  by_cases hb : b = 0
  · subst b
    obtain ⟨i,hi,hj⟩ := ha
    refine ⟨i,hi,?_⟩
    unfold polynomial
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),deriv_series,ite_eq_left hi,
      deriv_remainder analyticAt_const hi.le,ite_eq_right hi.ne,add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hj
  let k := d-1
  have hk : k < d := by unfold k; omega
  refine ⟨k,hk,?_⟩
  have he : iteratedDeriv k (fun t => ∑ i ∈ Finset.range d, t^i*a i) b = 0 := by
    rw [iteratedDeriv_fun_sum (by intros; fun_prop)]
    apply Finset.sum_eq_zero
    intro i hi
    have hil : i ≤ k := by have := Finset.mem_range.mp hi; unfold k; omega
    rw [deriv_term]
    rcases hil.lt_or_eq with hh|rfl
    · simp [Nat.descFactorial_of_lt hh]
    · simp [k,hc]
  unfold polynomial
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),he,zero_add,deriv_term]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk.le).ne')
    (pow_ne_zero _ hb)) hu

end Decrease

end
end SharpPeriods.Alteration
