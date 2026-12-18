module

public import SharpLN.ExpressionCriterion
public import SharpLN.OriginalChains

@[expose] public section

/-!
# Sign predicates on original LN presentations

The first arguments are domain coordinates and any extra
variables. Then come the real and imaginary parts of
all the chain entries, with the domain imposed exactly.
-/

namespace SharpLN.Formula

open LN Filtration Presentation Set

set_option autoImplicit false

noncomputable section

variable {a n r k F K : ℕ} {C : Cell n} {δ : ℝ} {A : Assignment}

def originalValues (T : OriginalCost.Chains C δ r k) (x : RealSpace n) :
    RealSpace (T.total+T.total) :=
  Fin.append (fun i => (T.entry i (liftReal x)).re) (fun i => (T.entry i (liftReal x)).im)

def originalSign (T : OriginalCost.Chains C δ r k) (e : Fin n ↪ Fin a) (op : Comparison)
    (p : MvPolynomial (Fin (a+(T.total+T.total))) ℝ) : Set (RealSpace a) :=
  {x | project e x ∈ C.realDomain ∧ join (x,originalValues T (project e x)) ∈ signLiteral op p}

theorem originalSign_bounded (T : OriginalCost.Chains C δ r k) (e : Fin n ↪ Fin a)
    (op : Comparison) (p : MvPolynomial (Fin (a+(T.total+T.total))) ℝ) :
    originalSign T e op p = chainSign T.bounded e op p := by
  ext x
  simp only [originalSign,chainSign,mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  have he : chainValues T.bounded (project e x) = originalValues T (project e x) := by
    unfold chainValues originalValues
    have hv : (fun i => T.bounded.entry i (liftReal (project e x))) =
        (fun i => T.entry i (liftReal (project e x))) := funext fun i => T.bounded_entry i hx
    exact congrArg (fun (v : Space T.total) =>
      Fin.append (fun i => (v i).re) (fun i => (v i).im)) hv
  rw [he]
  rfl

theorem EntryBounds.original (h : EntryBounds A) (T : OriginalCost.Chains C δ r k)
    (hk : k ≤ F) (ha : a ≤ F) (e : Fin n ↪ Fin a) (op : Comparison)
    (p : MvPolynomial (Fin (a+(T.total+T.total))) ℝ) :
    shifted (individual A) a (originalSign T e op p) F (1+p.totalDegree) := by
  have hn : n ≤ a := by simpa using Fintype.card_le_of_injective e e.injective
  have ht : OriginalCost.Chains.price n k ≤ Individual.bound (F+1) :=
    Individual.bound_mono (by omega)
  rw [originalSign_bounded]
  exact ⟨ha,by omega,h.chains T.bounded (F := F+1+Individual.bound (F+1))
    (by omega) (by omega) e op p⟩

/-- Generators are priced before any conversion to integer
presentation bounds. -/
inductive OriginalTests : Assignment where
  | integer {n X F D} (h : TestAtoms n X F D) : OriginalTests n X F D
  | graph {n k : ℕ} {C : Cell n} {δ : ℝ} {f : Space n → ℂ} (h : OriginalCost.AtMost C δ f k) :
      OriginalTests (n+1) (LN.graph C f) (max 2 (max k (n+1))) 1
  | chains {n r k a : ℕ} {C : Cell n} {δ : ℝ} (T : OriginalCost.Chains C δ r k) (e : Fin n ↪ Fin a)
      (op : Comparison) (p : MvPolynomial (Fin (a+(T.total+T.total))) ℝ) :
      OriginalTests a (originalSign T e op p) (max 2 (max k a)) (1+p.totalDegree)

theorem Expr.admits_original {X : Set (RealSpace a)} {d : ℕ} (ha : a ≤ K)
    (h : OriginalTests a X F (1+d)) (hk : F ≤ K) (σ : Fin a → Arg n) :
    Expr.Admitted OriginalTests K (.pred X σ d) := ⟨ha,(Cost.atom h).enlarge hk le_rfl⟩

theorem Expr.admits_exponential (h : 2 ≤ K) (σ : Fin 2 → Arg n) :
    Expr.Admitted OriginalTests K (.pred expGraph σ 0) :=
  Expr.admits_original h (OriginalTests.integer (.graph .exp)) h σ

theorem Expr.admits_original_graph {f : Space n → ℂ} (h : OriginalCost.AtMost C δ f k)
    (hK : 2 ≤ K) (hk : k ≤ K) (hn : n+1 ≤ K) (σ : Fin (n+1) → Arg a) :
    Expr.Admitted OriginalTests K (.pred (LN.graph C f) σ 0) :=
  Expr.admits_original hn (.graph h) (by omega) σ

theorem Expr.admits_original_chains {m : ℕ} (T : OriginalCost.Chains C δ r k)
    (hK : 2 ≤ K) (hk : k ≤ K) (ha : a ≤ K) (e : Fin n ↪ Fin a) (op : Comparison)
    (p : MvPolynomial (Fin (a+(T.total+T.total))) ℝ) (σ : Fin a → Arg m) :
    Expr.Admitted OriginalTests K (.pred (originalSign T e op p) σ p.totalDegree) :=
  Expr.admits_original ha (.chains T e op p) (by omega) σ

end

end SharpLN.Formula
