module

public import PeriodDlog.Affine
public import PeriodDlog.Rate

@[expose] public section

/-!
# Constant residues along an affine hyperplane arrangement

Each scalar logarithmic differential acts by a constant matrix.
The connection will be assumed flat where an ordinary system
is required.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset Matrix Set MvPolynomial SharpPeriods.AlgebraicChart SharpPeriods.Horizontal SharpPeriods.Exponential

namespace Forms

variable {n p r : ℕ} (A : Forms n p) (R : Fin p → Mat r)

def speed (v : Space n) (i : Fin p) := ∑ j : Fin n, A.linear i j.castSucc * v j

theorem vector_eq (z : Space n) (i : Fin p) :
    A.vector z i = A.speed z i + A.linear i (Fin.last n) := by
  unfold vector speed mulVec dotProduct
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,mul_one]

theorem vector_analytic (z : Space n) (i : Fin p) : AnalyticAt ℂ (fun y => A.vector y i) z := by
  simp only [vector_eq,speed]
  exact (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (proj_analytic j z)).add analyticAt_const

theorem base_open : IsOpen A.base := by
  rw [base,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x => (A.vector_analytic x i).continuousAt) continuous_const

def left (j : Fin n) (z : Space n) : Mat r :=
  ∑ i, (A.linear i j.castSucc / A.vector z i) • R i

theorem left_hol (j : Fin n) : HolMat (A.left R j) A.base := by
  intro a b z hz
  simp only [left,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_const.div (A.vector_analytic z i) (hz i)).mul analyticAt_const

theorem combine_eq (z v : Space n) :
    combine (fun j => A.left R j z) v = ∑ i, (A.speed v i / A.vector z i) • R i := by
  unfold combine left
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [speed, Finset.sum_div, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

def ordinary (h : Horizontal.Flat (A.left R) A.base) : Ordinary n r :=
  ⟨A.base, A.base_open, A.left R, A.left_hol R, h⟩

namespace Frame

variable {A} (F : A.Frame) (v : Space p) (k : Fin p)

def velocity (j : Fin n) := F.chart.logDeriv k (F.map j).value v

theorem speed_eq (h : v ∈ F.good) (i : Fin p) : A.speed (F.velocity v k) i = delta v k (F.image i) := by
  let g (t : Fin (n+1)) (x : Space p) := A.linear i t * (Fin.snoc (point F.map x) 1 : Space (n+1)) t
  have ha (j : Fin n) := ((F.map j).analytic (F.map_regular h j)).differentiableAt
  have hc (j : Fin n) : g j.castSucc = fun x => A.linear i j.castSucc * (F.map j).value x := by
    ext x; simp only [g,Fin.snoc_castSucc,point]
  have hl : g (Fin.last n) = fun _ => A.linear i (Fin.last n) := by ext x; simp [g]
  have hd (j : Fin (n+1)) : DifferentiableAt ℂ (g j) v := by
    refine Fin.lastCases ?_ (fun t => ?_) j
    · rw [hl]; exact differentiableAt_const _
    · rw [hc]; exact (differentiableAt_const _).mul (ha _)
  change _ = delta v k (fun x => ∑ j, g j x)
  rw [delta_sum _ _ _ hd,Fin.sum_univ_castSucc,hl,delta_const,add_zero,speed]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc,delta_mul _ _ (differentiableAt_const _) (ha j),delta_const,zero_mul,zero_add,velocity,logDeriv]

def extended : Mat r := ∑ i, (F.rate k i v - F.rate k A.reference v) • R i

theorem action (h : Horizontal.Flat (A.left R) A.base) (hv : v ∈ F.good) :
    F.chart.action (A.ordinary R h) F.map k v = F.extended R v k := by
  change combine (fun j => A.left R j (point F.map v)) (F.velocity v k) = _
  rw [combine_eq, extended]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [speed_eq _ _ _ hv, image_delta _ hv, image, mul_div_cancel_right₀ _ (F.into hv i)]

end Frame
end Forms

end SharpPeriods.Dlog
