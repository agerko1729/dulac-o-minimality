module

public import PeriodRoots.One
public import PeriodRoots.Labels
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Ordered factorizations of a list of real polynomials
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpPeriods.Horizontal

variable {d q : ℕ}

theorem numbered (s : Multiset ℂ) (h : s.card = d) :
    ∃ z : Space d, (s.map fun a => Polynomial.X - Polynomial.C a).prod =
      ∏ j, (Polynomial.X - Polynomial.C (z j)) := by
  induction s using Multiset.induction_on generalizing d with
  | empty =>
    change 0 = d at h
    subst d
    exact ⟨0,by simp⟩
  | @cons a s ih =>
    obtain ⟨z,hz⟩ := ih rfl
    rw [Multiset.card_cons] at h
    subst d
    refine ⟨Fin.cons a z,?_⟩
    rw [Fin.prod_univ_succ,Multiset.map_cons,Multiset.prod_cons,hz]
    simp only [Fin.cons_zero,Fin.cons_succ]

theorem split_one (s : Connection.Coeffs 1 d q) (a : Fin q) (h : lead s a ≠ 0) :
    ∃ z : Space d, up 1 (Connection.poly s a) = C (lead s a : ℂ) * factors z univ := by
  let p := line (up 1 (Connection.poly s a))
  have hd : p.natDegree = d := line_size s a h
  have hl : p.leadingCoeff = (lead s a : ℂ) := by rw [Polynomial.leadingCoeff,hd,line_lead]
  have hs := IsAlgClosed.splits p
  obtain ⟨z,hz⟩ := numbered p.roots (hs.natDegree_eq_card_roots.symm.trans hd)
  refine ⟨z,line.injective ?_⟩
  simp only [factors,map_mul,map_prod,line_C,line_root,← hz,← hl]
  exact hs.eq_prod_roots

abbrev serial (q d : ℕ) : Fin q × Fin d ≃ Fin (q*d) := finProdFinEquiv

def side (q d : ℕ) (i : Fin (q*d)) := ((serial q d).symm i).1

theorem fiber_eq (a : Fin q) :
    block (side q d) a = univ.image (fun i : Fin d => serial q d (a,i)) := by
  ext j
  obtain ⟨⟨b,k⟩,rfl⟩ := (serial q d).surjective j
  rw [block,mem_filter,side,(serial q d).symm_apply_apply]
  simp [eq_comm]

theorem index_inj (a : Fin q) : Function.Injective (fun i : Fin d => serial q d (a,i)) :=
  fun _ _ h => congrArg Prod.snd ((serial q d).injective h)

theorem block_count (a : Fin q) : (block (side q d) a).card = d := by
  rw [fiber_eq,card_image_of_injective _ (index_inj a)]
  simp

theorem split_labels (s : Connection.Coeffs 1 d q) (h : ∀ a, lead s a ≠ 0) :
    ∃ z : Space (q*d), Represents (side q d) s z (fun a => lead s a) := by
  choose z hz using fun a => split_one s a (h a)
  let f (i : Fin (q*d)) := Function.uncurry z ((serial q d).symm i)
  refine ⟨f,fun a => ?_⟩
  rw [hz,labels,fiber_eq]
  unfold factors
  rw [prod_image (index_inj a).injOn]
  simp only [f,Equiv.symm_apply_apply,Function.uncurry_apply_pair]

end SharpPeriods.Roots
