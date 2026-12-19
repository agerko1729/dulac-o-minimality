module

public import PeriodGeometry.MatrixExp
public import PeriodGeometry.Reflection
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.Matrix

@[expose] public section

/-!
# Commuting exponentials on the logarithmic cover

The exponential of the linear combination is an additive to
multiplicative homomorphism. It equals the ordered product used
to reconstruct a sector. We also differentiate every matrix entry
with respect to each coordinate, including the ordinary variables
where the matrix is constant.
-/

noncomputable section

set_option autoImplicit false

open Matrix SharpLN.LN
open scoped Matrix.Norms.Operator

namespace SharpPeriods.Exponential

variable {n s r : ℕ} (h : s ≤ n) (M : Fin s → Mat r)

def Commuting (M : Fin s → Mat r) := ∀ i j, Commute (M i) (M j)

def weighted (w : Space n) := ∑ i, w (Fin.castLE h i) • M i

def flow (w : Space n) := NormedSpace.exp (weighted h M w)

def extend (M : Fin s → Mat r) (j : Fin n) : Mat r :=
  if h : j.val < s then M ⟨j.val,h⟩ else 0

theorem weighted_commute (hc : Commuting M) (w v : Space n) :
    Commute (weighted h M w) (weighted h M v) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    ((hc i j).smul_left _).smul_right _

@[simp] theorem flow_zero : flow h M 0 = 1 := by simp [flow, weighted]

theorem flow_add (hc : Commuting M) (w v : Space n) :
    flow h M (w+v) = flow h M w * flow h M v := by
  have he : weighted h M (w+v) = weighted h M w + weighted h M v := by
    simp only [weighted, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  exact (congrArg NormedSpace.exp he).trans (Matrix.exp_add_of_commute _ _ (weighted_commute h M hc w v))

theorem flow_neg (w : Space n) : flow h (fun i => -M i) w = flow h M (-w) := by
  simp only [flow, weighted, Pi.neg_apply, neg_smul, smul_neg]

theorem flow_single (j : Fin n) (u : ℂ) :
    flow h M (Pi.single j u) = NormedSpace.exp (u • extend M j) := by
  unfold flow weighted extend
  split
  next hj =>
    let i : Fin s := ⟨j.val,hj⟩
    have hi : Fin.castLE h i = j := rfl
    rw [Finset.sum_eq_single i]
    · simp [hi, i]
    · intro b _ hb
      have he : Fin.castLE h b ≠ j := fun e => hb (Fin.ext (congrArg (fun j : Fin n => j.val) e))
      simp [he]
    · simp
  next hj =>
    have he (i : Fin s) : Fin.castLE h i ≠ j := fun e => hj (e ▸ i.isLt)
    simp [he]

theorem flow_update (hc : Commuting M) (w : Space n) (j : Fin n) (u : ℂ) :
    flow h M (Function.update w j u) = flow h M w * NormedSpace.exp ((u-w j) • extend M j) := by
  have he : Function.update w j u = w + Pi.single j (u-w j) := by
    funext i
    by_cases hi : i = j <;> simp [hi]
  rw [he, flow_add h M hc, flow_single]

theorem flow_analytic (w : Space n) (a b : Fin r) :
    AnalyticAt ℂ (fun z => flow h M z a b) w := by
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ a b)
  have hz : AnalyticAt ℂ (weighted h M) w := by
    unfold weighted
    apply Finset.analyticAt_fun_sum
    intro i _
    have h₁ : AnalyticAt ℂ (fun u : Space n => u (Fin.castLE h i)) w :=
      (ContinuousLinearMap.proj (R := ℂ) (Fin.castLE h i)).analyticAt w
    have h₂ : AnalyticAt ℂ (fun _ : Space n => M i) w := analyticAt_const
    exact h₁.smul h₂
  exact (L.analyticAt _).comp ((NormedSpace.exp_analytic _).comp hz)

theorem flow_deriv (hc : Commuting M) (w : Space n) (j : Fin n) (a b : Fin r) :
    HasDerivAt (fun t => flow h M (Function.update w j t) a b)
      ((flow h M w * extend M j) a b) (w j) := by
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ a b)
  have hx := hasDerivAt_exp_smul_const (extend M j) (w j - w j)
  have hd := hx.scomp (h := fun u => u-w j) (w j) ((hasDerivAt_id' (w j)).sub_const (w j))
  simp only [Function.comp_def, one_smul, sub_self, zero_smul, NormedSpace.exp_zero, one_mul] at hd
  have he := L.hasFDerivAt.comp_hasDerivAt (w j) (hd.const_mul (flow h M w))
  simp only [flow_update h M hc]
  exact he

private theorem exp_list (l : List (Mat r)) (h : ∀ a ∈ l, ∀ b ∈ l, Commute a b) :
    NormedSpace.exp l.sum = (l.map NormedSpace.exp).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : Commute a l.sum := Commute.list_sum_right a l fun b hb => h a (by simp) b (by simp [hb])
    have hr := ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
    rw [List.sum_cons, Matrix.exp_add_of_commute _ _ ha, hr, List.map_cons, List.prod_cons]

theorem flow_factors (hc : Commuting M) (w : Space n) :
    flow h M w = (List.ofFn (fun i => NormedSpace.exp (w (Fin.castLE h i) • M i))).prod := by
  let f := fun i => w (Fin.castLE h i) • M i
  have he : ∀ a ∈ List.ofFn f, ∀ b ∈ List.ofFn f, Commute a b := by
    simp only [List.mem_ofFn]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ((hc i j).smul_left _).smul_right _
  simpa [flow, weighted, f, Function.comp_def, List.sum_ofFn] using exp_list (List.ofFn f) he

end SharpPeriods.Exponential
