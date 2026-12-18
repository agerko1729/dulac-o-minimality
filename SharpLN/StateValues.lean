module

public import SharpLN.ChartBlocks
public import SharpLN.OrdinaryRealification
public import SharpLN.SmoothBoundedExpr

@[expose] public section

/-!
# Real polynomial expressions in normalized chain states

Imaginary parts of parameter coordinates are set to zero.
Real and imaginary parts of chain entries are separate
ambient coordinates.
-/

namespace SharpLN.Presentation

open LN Set Annular SmoothSA

set_option autoImplicit false

noncomputable section

variable {a B d : ℕ} (U : Rectangle B)

def chainIndex (a : ℕ) (t : Bool) : Fin U.length ↪ Fin (a+hidden U) :=
  ((if t then right U.length U.length else left U.length U.length).trans
    (right U.dim (U.length+U.length))).trans (right a (hidden U))

theorem chartPoint_entry (s : Bool) (y : U.states → RealSpace a) (x : U.states) :
    project (chainIndex U a s) (chartPoint U y x) = fun i => Ordinary.component s (U.entry x i) := by
  change project (if s then right U.length U.length else left U.length U.length)
    (project (right _ _) (project (right _ _) (chartPoint U y x))) = _
  rw [chartPoint,right_join,right_join]
  cases s
  · exact left_join _ _
  · exact right_join _ _

abbrev ChartSpace (a : ℕ) := RealSpace (a+hidden U)

def stateValues (z : ChartSpace U a) : Ordinary.Coord (Fin U.dim) U.length → ℝ
  | .inl (i,s) => if s then 0 else z (paramIndex U a i)
  | .inr (i,s) => z (chainIndex U a s i)

theorem stateValues_cost : BExprs 1 (stateValues (a := a) U) := by
  rintro (⟨i,s⟩ | ⟨i,s⟩)
  · cases s
    · exact BExpr.var _
    · exact BExpr.const _
  · exact BExpr.var _

theorem stateValues_point (y : U.states → RealSpace a) (x : U.states) :
    stateValues U (chartPoint U y x) =
      Ordinary.graph (Ordinary.realify U.chain.val) (Ordinary.unpack (complexify x)) := by
  funext k
  rcases k with ⟨i,s⟩ | ⟨i,s⟩
  · cases s
    · exact congrFun (chartPoint_param U y x) i
    · rfl
  · change chartPoint U y x (chainIndex U a s i) =
      Ordinary.component s (U.chain.val (Ordinary.pack (Ordinary.unpack (complexify x))) i)
    rw [Ordinary.pack_unpack]
    exact congrFun (chartPoint_entry U s y x) i

def stateEval (s : Bool) (p : Annular.Poly (Fin U.dim) U.length) (z : ChartSpace U a) :=
  MvPolynomial.eval (stateValues U z) (Ordinary.split Ordinary.key (Ordinary.component s) p)

theorem stateEval_cost (s : Bool) {p : Annular.Poly (Fin U.dim) U.length} (hp : p.totalDegree ≤ d) :
    BExpr d (stateEval (a := a) U s p) :=
  BExpr.subst _ ((Ordinary.split_degree _ _ p).trans hp) (stateValues_cost U)

theorem stateEval_point (s : Bool) (p : Annular.Poly (Fin U.dim) U.length)
    (y : U.states → RealSpace a) (x : U.states) :
    stateEval U s p (chartPoint U y x) = Ordinary.component s (onGraph p U.chain.val (complexify x)) := by
  rw [stateEval,stateValues_point,Ordinary.split_onGraph,Ordinary.pack_unpack]

def resetState (z : ChartSpace U a) :=
  chartPoint U (fun _ => project (left a (hidden U)) z) (project (paramIndex U a) z)

theorem covered_coordinates (z : Fin (a+hidden U)) :
    (∃ i, left a (hidden U) i = z) ∨ (∃ i, paramIndex U a i = z) ∨
      ∃ s i, chainIndex U a s i = z := by
  refine Fin.addCases (fun i => .inl ⟨i,rfl⟩) (fun j => ?_) z
  refine Fin.addCases (fun i => .inr (.inl ⟨i,rfl⟩)) (fun j => ?_) j
  exact Fin.addCases (fun i => .inr (.inr ⟨false,i,rfl⟩)) (fun i => .inr (.inr ⟨true,i,rfl⟩)) j

theorem resetState_entries (z : ChartSpace U a) (s : Bool) (i : Fin U.length) :
    resetState U z (chainIndex U a s i) = Ordinary.component s (U.entry (project (paramIndex U a) z) i) :=
  congrFun (chartPoint_entry U _ _ _) i

theorem resetState_param (z : ChartSpace U a) (i : Fin U.dim) :
    resetState U z (paramIndex U a i) = z (paramIndex U a i) :=
  congrFun (chartPoint_param U _ _) i

theorem resetState_out (z : ChartSpace U a) (i : Fin a) :
    resetState U z (left a (hidden U) i) = z (left a (hidden U) i) :=
  congrFun (chartPoint_out U _ _) i

end

end SharpLN.Presentation
