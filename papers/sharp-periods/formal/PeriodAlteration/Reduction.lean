module

public import PeriodAlteration.Blowup
public import PeriodAlteration.Factors
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Resolving a centered expansion with a common scale

At each continuing blowup the degree of the scale falls by one.
When the scale is exhausted, the new vertical order is smaller.
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Algebra in the two blowup charts

A common monomial scale occurs to the power d−k in the
coefficient of the k-th term. One chart removes one factor
from the scale. The other gives a unit after extracting the
vertical power.
-/

section Weighted

variable {n d : ℕ} {a : ℕ → Space n → ℂ} {H : Cyl n → ℂ}
  {b : ℂ} {e : Exp n} {i : Fin n}

def weighted (d : ℕ) (e : Exp n) (a : ℕ → Space n → ℂ) (H : Cyl n → ℂ) :=
  expand d (fun k z => mon e z ^ (d-k)*a k z) H

theorem weighted_regular (ha : ∀ k < d, Regular (a k) 0) (hH : Regular H (0,b)) :
    Regular (weighted d e a H) (0,b) :=
  Regular.expanded (fun k hk => ((mon_regular e 0).pow _).mul (ha k hk)) hH

theorem mon_at_zero (h : e ≠ 0) : mon e 0 = 0 := by
  obtain ⟨i,j,rfl⟩ := split_exp h
  simp [mon_add,mon_single]

theorem weighted_origin (he : e ≠ 0) (t : ℂ) : weighted d e a H (0,t) = t^d * H (0,t) := by
  unfold weighted expand series
  rw [Finset.sum_eq_zero,zero_add]
  intro j hj
  have hl : d-j ≠ 0 := by have := Finset.mem_range.mp hj; omega
  simp [mon_at_zero he,hl]

theorem weighted_scale (z : Cyl n) :
    weighted d (Pi.single i 1 + e) a H (scaling (axis i) z) =
      z.1 i^d * weighted d e a (fun t => H (scaling (axis i) t)) z := by
  unfold weighted expand series scaling axis
  simp only [mon_add,mon_single,mul_pow,mul_add,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro j hj
    have he : z.1 i ^ d = z.1 i ^ j * z.1 i ^ (d-j) := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hj).le]
    rw [he]
    ring
  · ring

def residue (i : Fin n) (d : ℕ) (e : Exp n) (a : ℕ → Space n → ℂ) (H : Cyl n → ℂ) (z : Cyl n) :=
  (∑ j ∈ Finset.range d, (mon e z.1 * z.2^(e i-1))^(d-j) * a j (mix i z).1) + H (mix i z)

theorem weighted_mix (hi : e i ≠ 0) (z : Cyl n) :
    weighted d e a H (mix i z) = z.2^d * residue i d e a H z := by
  have he : mon e (mix i z).1 = z.2 * (mon e z.1 * z.2^(e i-1)) := by
    rw [mon_mix,show z.2 ^ e i = z.2 ^ (e i-1) * z.2 by rw [← pow_succ]; congr 1; omega]
    ring
  unfold weighted expand series residue
  simp only [show (mix i z).2 = z.2 from rfl,he,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have ht : z.2^d = z.2^j * z.2^(d-j) := by
    rw [← pow_add,Nat.add_sub_of_le (Finset.mem_range.mp hj).le]
  rw [ht,mul_pow]
  ring

theorem residue_origin (he : e ≠ 0) : residue i d e a H (0,0) = H (0,0) := by
  unfold residue
  rw [mix_zero,Finset.sum_eq_zero,zero_add]
  intro j hj
  have hl : d-j ≠ 0 := by have := Finset.mem_range.mp hj; omega
  simp [mon_at_zero he,hl]

theorem residue_regular (ha : ∀ k < d, Regular (a k) 0) (hH : Regular H (0,0)) :
    Regular (residue i d e a H) (0,0) := by
  have hh := mix_regular i (0,0)
  have hr : Regular (fun z : Cyl n => mon e z.1 * z.2 ^ (e i-1)) (0,0) :=
    ((mon_regular _ _).pre (f := Prod.fst) .fst).mul ((PolyMap.snd.regular _).pow _)
  refine (Regular.sum _ fun j hj => (hr.pow _).mul ?_).add
    ((show Regular H (mix i (0,0)) from by rwa [mix_zero]).comp hh)
  have h : Regular (a j) (mix i (0,0)).1 := by rw [mix_zero]; exact ha j (Finset.mem_range.mp hj)
  exact h.comp (f := fun y => (mix i y).1) (x := (0,0)) (hh.post .fst)

theorem Normal.pow {g : Space n → ℂ} (h : Normal g) (k : ℕ) :
    Normal (fun t => g t^k) := by
  obtain ⟨a,u,hu,hn,he⟩ := h
  refine ⟨fun i => a i*k,_,hu.pow k,pow_ne_zero k hn,?_⟩
  filter_upwards [he] with t ht
  rw [ht,mul_pow,mon_pow]

end Weighted

/-!
## Resolving a centered expansion with a common scale
-/

section Reduction

variable {n d : ℕ} {a : ℕ → Space n → ℂ} {H : Cyl n → ℂ} {g : Space n → ℂ}
  {b : ℂ} {e : Exp n} {i : Fin n} {I : Type} {U : Ultrafilter I} {v : I → Cyl n}

theorem second_terminal (hv : Tendsto v U (𝓝 (0,0))) (hg : Normal g)
    (ha : ∀ k < d, Regular (a k) 0) (hH : Regular H (0,0)) (hn : H (0,0) ≠ 0) (hi : e i ≠ 0) :
    Resolved (n+1) U v (0,0) (fun z => g (mix i z).1 * weighted d e a H (mix i z)) := by
  obtain ⟨p,u,hu,hun,he⟩ := hg
  have he' : e ≠ 0 := fun h => hi (by simp [h])
  let M (z : Cyl n) := (mix i z).1
  have hM : Regular M (0,0) := (mix_regular i (0,0)).post .fst
  have hz : M (0,0) = 0 := by simp [M,mix_zero]
  have hc : Tendsto M (𝓝 (0,0)) (𝓝 0) := by simpa [hz] using hM.analytic.continuousAt.tendsto
  let R z := u (M z) * residue i d e a H z
  have hr : Regular R (0,0) :=
    ((show Regular u (M (0,0)) from by rwa [hz]).comp hM).mul (residue_regular ha hH)
  have hrn : R (0,0) ≠ 0 := by unfold R; rw [hz,residue_origin he']; exact mul_ne_zero hun hn
  apply (resolved_product hv (Normal.monomial p) hr hrn (p i+d)).congr
  filter_upwards [hc.eventually he] with z hh
  change g (mix i z).1 = mon p (mix i z).1 * u (mix i z).1 at hh
  rw [hh,weighted_mix hi,mon_mix,pow_add]
  unfold R M
  ring

theorem weighted_resolves (hd : 0 < d) (hvert : ∀ k < d, Vertical n k)
    (ha : ∀ k < d, Regular (a k) 0) (hc : a (d-1) 0 = 0) (hl : ∃ k < d, a k 0 ≠ 0)
    (hv : Tendsto v U (𝓝 (0,b))) (hg : Normal g) (hH : Regular H (0,b))
    (hn : H (0,b) ≠ 0) (hflat : e = 0 → ∀ t, H (0,t) = H (0,b)) :
    Resolved (n+1) U v (0,b) (fun z => g z.1 * weighted d e a H z) := by
  generalize hr : degree e = r
  induction r using Nat.strong_induction_on generalizing v b g H e with
  | h r ih =>
    have hF := weighted_regular (e := e) ha hH
    by_cases he : e = 0
    · have hh : (fun t => weighted d e a H (0,t)) = polynomial d (fun k => a k 0) (H (0,b)) := by
        funext t
        simp only [weighted,expand,series,polynomial,he,mon_zero,one_pow,one_mul,hflat he t]
      obtain ⟨k,hk,hj⟩ := order_decreases hd hn hc hl b
      have hz : jet k (weighted d e a H) (0,b) ≠ 0 := by
        rw [jet_slice hF.analytic,hh]
        exact hj
      exact hvert k hk I U v 0 b hv g _ hg.regular hg.nonzero hF hz
    by_cases hb : b = 0
    swap
    · have hz : weighted d e a H (0,b) ≠ 0 := by
        rw [weighted_origin he]
        exact mul_ne_zero (pow_ne_zero _ hb) hn
      simpa only [pow_zero,mul_one] using resolved_product hv hg hF hz 0
    subst b
    obtain ⟨i,e',he'⟩ := split_exp he
    have hi : e i ≠ 0 := by simp [he']
    have hlt : degree e' < r := by rw [he',degree_step] at hr; omega
    rcases blowup_lifts i hv with ⟨t,A,hA⟩ | ⟨A,hA⟩
    · let G := fun z => g z * axis i z ^ d
      let H' := fun z => H (scaling (axis i) z)
      have hG : Normal G := hg.mul ((Normal.axis i).pow d)
      have hh : Regular H' (0,t) := by
        have h := A.pull hH
        rwa [hA] at h
      have ht (w : ℂ) : H' (0,w) = H (0,0) := by simp [H',scaling,axis]
      have hr' : Resolved (n+1) U A.seq (0,t) (fun z => G z.1 * weighted d e' a H' z) :=
        ih (degree e') hlt A.tends hG hh (by rwa [ht]) (fun _ w => (ht w).trans (ht t).symm) rfl
      apply A.resolve
      apply hr'.congr
      refine .of_forall fun z => ?_
      simp only [hA,he',weighted_scale]
      unfold G H' scaling axis
      ring
    · apply A.resolve
      rw [hA]
      exact second_terminal A.tends hg ha hH hn hi

end Reduction

end
end SharpPeriods.Alteration
