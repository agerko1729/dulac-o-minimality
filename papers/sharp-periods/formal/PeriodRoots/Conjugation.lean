module

public import PeriodRoots.Separation

@[expose] public section

/-!
# Conjugation on a labeled configuration of roots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpPeriods.Horizontal

variable {d q r : ℕ} {s : Connection.Coeffs 1 d q}
  {L : Fin r → Fin q} {z : Space r} {c : Space q}

def conjugate := MvPolynomial.map (σ := Fin 1) (starRingEnd ℂ)

theorem conjugate_real (p : RP 1) : conjugate (up 1 p) = up 1 p := by
  ext e
  simp [conjugate,up,coeff_map]

theorem conjugate_recover (p : CP 1) (h : conjugate p = p) : up 1 (rp 1 p) = p := by
  ext e
  have he := congrArg (fun f : CP 1 => f.coeff e) h
  simp only [conjugate,coeff_map] at he
  have hi := congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  simp only [up,coeff_map,rp,project_apply]
  apply Complex.ext
  · rfl
  · change 0 = (p.coeff e).im
    linarith

theorem real_vanish (p : RP 1) (w : ℂ) (h : atPoint w (up 1 p) = 0) :
    atPoint (star w) (up 1 p) = 0 := by
  have he := map_eval (starRingEnd ℂ) (fun _ => w) (up 1 p)
  change (starRingEnd ℂ) (atPoint w (up 1 p)) = atPoint (star w) (conjugate (up 1 p)) at he
  rw [h,map_zero,conjugate_real] at he
  exact he.symm

def Involution (L : Fin r → Fin q) (τ : Fin r → Fin r) : Prop :=
  Function.Involutive τ ∧ ∀ i, L (τ i) = L i

def Conjugates (τ : Fin r → Fin r) (z : Space r) : Prop := ∀ i, z (τ i) = star (z i)

theorem Represents.matching (h : Represents L s z c) (hz : Function.Injective z)
    (hc : ∀ a, c a ≠ 0) : ∃ τ, Involution L τ ∧ Conjugates τ z := by
  have he (i : Fin r) : ∃ j, L j = L i ∧ z j = star (z i) := by
    have ha := real_vanish _ _ (h.vanish i)
    rw [h,labels,map_mul,at_const,at_factors] at ha
    obtain ⟨j,hj,he⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp ha).resolve_left (hc _))
    exact ⟨j,(mem_filter.mp hj).2,(sub_eq_zero.mp he).symm⟩
  choose τ ht hg using he
  refine ⟨τ,⟨fun i => hz ?_,ht⟩,hg⟩
  rw [hg,hg,star_star]

theorem Involution.real {τ : Fin r → Fin r} (h : Involution L τ) (hz : Conjugates τ z)
    (c : Fin q → ℝ) (a : Fin q) :
    conjugate (labels L z (fun i => c i) a) = labels L z (fun i => c i) a := by
  have hr (i) : conjugate (root (z i)) = root (z (τ i)) := by
    rw [hz]
    simp [conjugate,root]
  have hm (i) : i ∈ block L a → τ i ∈ block L a := by simp [block,h.2]
  have he : (∏ j ∈ block L a, root (z (τ j))) = ∏ j ∈ block L a, root (z j) :=
    prod_bij (fun j _ => τ j) (fun j hj => hm j hj)
      (fun _ _ _ _ he => h.1.injective he) (fun j hj => ⟨τ j,hm j hj,h.1 j⟩) (fun _ _ => rfl)
  have hc : conjugate (C (c a : ℂ)) = C (c a : ℂ) := by simp [conjugate]
  simp only [labels,factors,map_mul,map_prod,hr,hc,he]

end SharpPeriods.Roots
