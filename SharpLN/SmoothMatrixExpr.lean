module

public import SharpLN.SmoothBoundedExpr
public import SharpLN.OrdinaryBundle

@[expose] public section

/-!
# Matrix variables and Euclidean norms

After adjoining matrix entries and a vector, applying
the represented matrix has degree two. The squared
Euclidean norm has degree four.
-/

namespace SharpLN.SmoothSA

open Set FiberDescent Ordinary MvPolynomial

noncomputable section

set_option autoImplicit false

variable {m q k d : ℕ} {σ : Type}

abbrev Entries (m q : ℕ) := Fin q × Fin m

abbrev Vars (m q : ℕ) := Fin m ⊕ (Entries m q ⊕ Fin m)

abbrev point : Space m → E m := (EuclideanSpace.equiv (Fin m) ℝ).symm

def array (U : Entries m q → ℝ) : E m →L[ℝ] E q := evaluate (fun i j => C (U (i,j))) 0

def entries (B : E m →L[ℝ] E q) : Entries m q → ℝ := fun ij => B (EuclideanSpace.single ij.2 1) ij.1

theorem entries_array (U : Entries m q → ℝ) : entries (array U) = U := by
  funext ij
  simp [array,entries,evaluate_entry]

theorem array_entries (B : E m →L[ℝ] E q) : array (entries B) = B :=
  (equal_entries _ _).mpr fun i j => congrFun (entries_array (entries B)) (i,j)

def baseVar (u : Vars m q → ℝ) := u ∘ Sum.inl

def matrixVar (u : Vars m q → ℝ) := array (u ∘ Sum.inr ∘ Sum.inl)

def directionVar (u : Vars m q → ℝ) := u ∘ Sum.inr ∘ Sum.inr

theorem baseExpr : BExprs 1 (baseVar (m := m) (q := q)) := fun i => BExpr.var (.inl i : Vars m q)

theorem directionExpr : BExprs 1 (directionVar (m := m) (q := q)) :=
  fun i => BExpr.var (.inr (.inr i) : Vars m q)

theorem graph_cost {K : Set (E m)} {B : E m → E m →L[ℝ] E q}
    (h : SignBudget matrixCoords {u | u.1 ∈ K ∧ u.2 = B u.1} d) :
    SignBudget id {u | point (baseVar u) ∈ K ∧ matrixVar u = B (point (baseVar u))} d := by
  let f (u : Vars m q → ℝ) := (point (baseVar u),matrixVar u)
  let j : Fin m ⊕ Entries m q → Vars m q := Sum.map id Sum.inl
  refine budget_affine (f := f) h (fun i => X (j i)) (by simp) fun u i => ?_
  rw [eval_X]
  cases i with
  | inl i => rfl
  | inr i => exact (congrFun (entries_array (u ∘ Sum.inr ∘ Sum.inl)) i).symm

theorem matrixExpr : BExprs 2 (fun u : Vars m q → ℝ => coords (matrixVar u (point (directionVar u)))) := by
  intro i
  have he (u : Vars m q → ℝ) : coords (matrixVar u (point (directionVar u))) i =
      ∑ j, u (.inr (.inl (i,j))) * directionVar u j := by
    simp [matrixVar,array,coords,evaluate_apply,point]
  simp only [he]
  exact BExpr.sum fun j => (BExpr.var (.inr (.inl (i,j)) : Vars m q)).mul (directionExpr j)

theorem BExprs.project {F : (σ → ℝ) → E q} (h : BExprs d (fun u => coords (F u))) (L : E q →L[ℝ] E k) :
    BExprs d (fun u => coords (L (F u))) := by
  intro i
  have he (u : σ → ℝ) : coords (L (F u)) i = ∑ j, entries L (i,j) * coords (F u) j := by
    conv_lhs => rw [← array_entries L]
    simp [array,evaluate_apply,coords]
  simp only [he]
  exact BExpr.sum fun j => (h j).scale _

theorem BExprs.normSq {F : (σ → ℝ) → E k} (h : BExprs d (fun u => coords (F u))) :
    BExpr (d+d) (fun u => ‖F u‖^2) := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  exact BExpr.sum fun j => (h j).sq

theorem clearance_cost (L : E q →L[ℝ] E k) (v : E k) {c : ℝ} (hc : 0 ≤ c) :
    SignBudget id {u : Vars m q → ℝ | c ≤ ‖v - L (matrixVar u (point (directionVar u)))‖} 5 := by
  have h : BExprs 2 (fun u : Vars m q → ℝ => coords (v - L (matrixVar u (point (directionVar u))))) :=
    fun i => (BExpr.const (v i)).sub (matrixExpr.project L i)
  have hh := (BExpr.const (c^2)).le h.normSq
  simpa only [sq_le_sq₀ hc (norm_nonneg _)] using hh

end
end SharpLN.SmoothSA
