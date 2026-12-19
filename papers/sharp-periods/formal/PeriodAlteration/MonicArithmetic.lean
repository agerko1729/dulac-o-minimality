module

public import PeriodAlteration.Masked

@[expose] public section

/-!
# An arithmetic bound for recentering
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Arithmetic costs for multiplication of monic polynomials
-/

section MonicArithmetic

namespace Circuit

open Layout Clusters Polynomial

variable {r s n N : ℕ} {C : Palette}

def Rich (C : Palette) (N : ℕ) := ∀ i : ℕ, i ≤ N → -(i:ℂ)⁻¹ ∈ C.values

theorem Rich.more {A : Palette} (h : Rich C N) (he : C.values ⊆ A.values) : Rich A N :=
  fun i hi => he (h i hi)

theorem Map.coeff (k : ℕ) : Map C 0 (fun t : Space r => (form t).coeff k) := by
  simp only [form_coeff]
  by_cases he : k < r
  · simp only [dite_eq_left he]
    exact Map.var (E := Space r) (⟨k,he⟩ : Fin r)
  simp only [dite_eq_right he]
  split
  · exact .const C.one
  exact .const C.zero

theorem Map.mid (h : Rich C N) (hr : r ≤ N) : Map C 1 (Clusters.mid (r := r)) :=
  (Map.const (h _ hr)).mul (Map.coeff _)

theorem Map.split : Map C 0 (splitSpace r s) := Map.unpack (E := Space r × Space s)

theorem Map.join : Map C 0 (splitSpace r s).symm := Map.vec (E := Space r × Space s)

theorem card_anti (i : ℕ) : (Finset.antidiagonal i).card = i+1 := by simp

theorem Map.make : Map C (r+s+1) (splitProduct r s) := by
  refine Map.pi fun i => ?_
  unfold splitProduct Clusters.coeffs
  simp only [coeff_mul]
  have he (j : ℕ × ℕ) : Map C 1 (fun z =>
      (form (splitSpace r s z).1).coeff j.1 * (form (splitSpace r s z).2).coeff j.2) :=
    ((Map.coeff _).pre (Map.fst.pre Map.split)).mul ((Map.coeff _).pre (Map.snd.pre Map.split))
  exact (Map.sum (Finset.antidiagonal i.val) (fun j _ => he j)).mono (by rw [card_anti]; omega)

def splitCost (N : ℕ) := 2*N+3

theorem split_tag {c : Space (r+s)} (hle : r+s ≤ N)
    (hc : IsCoprime (form (splitSpace r s c).1) (form (splitSpace r s c).2)) :
    ∃ v : Space (r+s) → Space (r+s), Tag C (splitCost N) v (splitProduct r s c) ∧
      v (splitProduct r s c) = c ∧ ∀ᶠ p in 𝓝 (splitProduct r s c), splitProduct r s (v p) = p := by
  let E := Space (r+s)
  let G (w : E × E) := splitProduct r s w.2 - w.1
  have hg : Map C (r+s+1+2) G := (Map.make.pre .snd).sub (Map.fst.mono (Nat.zero_le _))
  obtain ⟨u,hu,he,h⟩ := split_local hc
  refine ⟨u,?_,he,h⟩
  have hz : ∀ᶠ t in 𝓝 (splitProduct r s c), G (t,u t) = 0 := h.mono fun _ h => sub_eq_zero.mpr h
  have hn : Nonsingular G (splitProduct r s c,u (splitProduct r s c)) := by
    rw [he]
    intro v hv
    apply split_inj hc
    rw [D_slice (hg.poly.analytic _)] at hv
    have h' := (((split_poly r s).analytic c).differentiableAt.hasFDerivAt.sub_const (splitProduct r s c)).fderiv
    exact (congrArg (fun L : E →L[ℂ] E => L v) h').symm.trans hv
  exact (hg.implicit hu.analytic hz hn).mono (by simp [splitCost]; omega)

theorem split_point {b : Space n} {q : Space n → Space (r+s)} {k : ℕ}
    (hle : r+s ≤ N) (hq : Point C k b q) {c : Space r} {u : Space s}
    (he : form (q 0) = form c * form u) (hc : IsCoprime (form c) (form u)) :
    ∃ (f : Space n → Space r) (g : Space n → Space s),
      Point C (k+splitCost N) b f ∧ Point C (k+splitCost N) b g ∧
        ∀ᶠ t in 𝓝 0, form (q t) = form (f t) * form (g t) := by
  let p := (splitSpace r s).symm (c,u)
  have hp : splitSpace r s p = (c,u) := (splitSpace r s).apply_symm_apply _
  obtain ⟨v,hv,_,hh⟩ := split_tag (C := C) (c := p) hle (by simpa [hp] using hc)
  have hval : splitProduct r s p = q 0 := by simp [splitProduct,hp,← he]
  rw [hval] at hv hh
  have hw := (hq.tag_post hv).post Map.split
  refine ⟨_,_,hw.post Map.fst,hw.post Map.snd,?_⟩
  filter_upwards [hq.regular.analytic.continuousAt.eventually hh] with t ht
  exact (congrArg form ht.symm).trans (split_form _)

end Circuit

end MonicArithmetic

/-!
## An arithmetic bound for recentering
-/

section MidCost

namespace Circuit

open Clusters Polynomial

variable {r N : ℕ} {C : Palette} (h : Rich C N) (hr : r ≤ N)

include h hr

private theorem shifted (k : ℕ) : Map C 2 (fun c : Space r => (X+Polynomial.C (mid c)).coeff k) := by
  simp only [coeff_add,coeff_X,coeff_C]
  by_cases hk : k = 0
  · subst k; simpa using (Map.mid h hr).mono (Nat.le_succ _)
  by_cases he : k = 1
  · subst k; simpa using (Map.const (E := Space r) C.one).mono (Nat.zero_le 2)
  simpa [hk,Ne.symm he] using (Map.const (E := Space r) C.zero).mono (Nat.zero_le 2)

theorem shifted_power (j k : ℕ) (hk : k ≤ N) :
    Map C (2+j*(N+2)) (fun c : Space r => ((X+Polynomial.C (mid c))^j).coeff k) := by
  induction j generalizing k with
  | zero =>
    simp only [pow_zero,coeff_one,zero_mul,add_zero]
    split
    · exact (Map.const C.one).mono (by decide)
    exact (Map.const C.zero).mono (by decide)
  | succ j ih =>
    simp only [pow_succ,coeff_mul]
    have ht (u : ℕ × ℕ) (hu : u ∈ Finset.antidiagonal k) :
        Map C (2+j*(N+2)+1) (fun c : Space r =>
          ((X+Polynomial.C (mid c))^j).coeff u.1 * (X+Polynomial.C (mid c)).coeff u.2) := by
      have he := Finset.mem_antidiagonal.mp hu
      exact (ih _ (by omega)).mul ((shifted h hr _).mono (by omega))
    exact (Map.sum _ ht).mono (by rw [card_anti,Nat.succ_mul]; omega)

def midCost (N : ℕ) := 2+N*(N+2)+1+N+1

theorem Map.move : Map C (midCost N) (Clusters.move (r := r)) := by
  apply Map.pi
  intro i
  unfold Clusters.move Clusters.coeffs form Clusters.lower
  simp only [add_comp,pow_comp,X_comp,sum_comp,mul_comp,C_comp,coeff_add,finsetSum_coeff,coeff_C_mul]
  let k := 2+N*(N+2)
  have ha (j : ℕ) (hj : j ≤ N) : Map C k (fun c : Space r =>
      ((X+Polynomial.C (Clusters.mid c))^j).coeff i.val) :=
    (shifted_power h hr _ _ (i.isLt.le.trans hr)).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
  have hb := Map.sum Finset.univ fun (j : Fin r) _ =>
    ((Map.var (E := Space r) j).mono (Nat.zero_le k)).mul (ha j.val (j.isLt.le.trans hr))
  rw [Finset.card_fin] at hb
  exact ((ha r hr).mono (by omega : k ≤ k+1+N)).add (hb.mono (by omega : k+1+r ≤ k+1+N))

end Circuit

end MidCost

end
end SharpPeriods.Alteration
