module

public import PeriodRoots.Charts
public import PeriodRoots.Product

@[expose] public section

/-!
# Degree controls in the real root parameters
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpPeriods.Horizontal SharpPeriods.AlgebraicChart

variable {r k a b q d : ℕ}

def InParameters (P : RealSpace k → CP 1) (a : ℕ) : Prop :=
  ∀ e, PolyOnReal (fun x => (P x).coeff e) a

namespace InParameters

variable {P Q : RealSpace k → CP 1} {Z : RealSpace k → Space r}

theorem constant (p : CP 1) : InParameters (fun _ : RealSpace k => p) a :=
  fun _ => poly_const _

theorem sub (h : InParameters P a) (g : InParameters Q a) :
    InParameters (fun x => P x-Q x) a := by
  intro e
  simp only [coeff_sub]
  exact (h e).difference (g e)

theorem mul (h : InParameters P a) (g : InParameters Q b) :
    InParameters (fun x => P x*Q x) (a+b) := by
  intro e
  simp only [coeff_mul]
  exact poly_sum _ (fun i _ => (h i.1).mul (g i.2))

theorem scalar {f : RealSpace k → ℂ} (h : PolyOnReal f a) :
    InParameters (fun x => C (f x)) a := by
  intro e
  simp only [coeff_C]
  split
  · exact h
  · exact poly_const _

theorem factors (h : ∀ i, PolyOnReal (fun x => Z x i) 1) (t : Finset (Fin r)) :
    InParameters (fun x => Roots.factors (Z x) t) t.card := by
  induction t using Finset.induction_on with
  | empty => simpa [Roots.factors] using constant (k := k) (a := 0) 1
  | @insert i t hi ih =>
    have hg : InParameters (fun x => root (Z x i)) 1 := (constant _).sub (scalar (h i))
    simpa only [Roots.factors,prod_insert hi,card_insert_of_notMem hi,Nat.add_comm] using hg.mul ih

end InParameters

namespace Mask

variable (M : Mask q d)

theorem label_poly (i : Fin q) : InParameters (fun x => M.label x i) (d+1) := by
  have h := InParameters.factors (roots_poly (q := q) M.val) (block (side q d) i)
  rw [block_count] at h
  rw [Nat.add_comm]
  exact (InParameters.scalar (gains_poly i)).mul h

theorem values_eq (x : InputSpace q d) (i : Fin q) (e : Connection.Power 1 d) :
    M.values x i e = ((M.label x i).coeff e.val).re := project_apply ..

theorem values_poly (i : Fin q) (e : Connection.Power 1 d) :
    Volumes.Rep (fun x => M.values x i e) (d+1) := by
  simp only [values_eq]
  exact poly_re (M.label_poly i _)

theorem values_diff : Differentiable ℝ M.values := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro e
  simp only [values_eq]
  exact Complex.reCLM.differentiable.comp (poly_diff (M.label_poly i _))

theorem path_poly (i : Fin (q*d+1)) :
    PolyOnReal (fun x => parameter (M.list x) (gains x) i) (q+1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [parameter,Fin.snoc_last]
    exact (poly_prod univ (fun j _ => gains_poly j)).mono (by simp)
  · simp only [parameter,Fin.snoc_castSucc]
    exact (roots_poly M.val j).mono (by omega)

end Mask

end SharpPeriods.Roots
