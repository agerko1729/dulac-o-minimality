module

public import SharpLN.Formula
public import SharpLN.CompactProducts

@[expose] public section

/-!
# Syntactic cost of tests on simultaneous LN graph values

The free coordinates may include variables outside the graph
domain. A constant graph enforces membership in the exact
domain even when the list of entries is empty.
-/

namespace SharpLN.Formula

open LN Filtration Set Presentation

set_option autoImplicit false

noncomputable section

variable {n a m F D : ℕ} {A : Assignment}

inductive Comparison
  | zero | positive | negative | nonzero | nonpositive | nonnegative

def signLiteral (op : Comparison) (p : MvPolynomial (Fin n) ℝ) : Set (RealSpace n) :=
  match op with
  | .zero => zeros p
  | .positive => {x | 0 < MvPolynomial.eval x p}
  | .negative => {x | MvPolynomial.eval x p < 0}
  | .nonzero => (zeros p)ᶜ
  | .nonpositive => {x | 0 < MvPolynomial.eval x p}ᶜ
  | .nonnegative => {x | MvPolynomial.eval x p < 0}ᶜ

theorem literal_cost (op : Comparison) (p : MvPolynomial (Fin n) ℝ) :
    Cost A n (signLiteral op p) (n+1) (p.totalDegree+2) := by
  have hz : Cost A n (zeros p) (n+1) (p.totalDegree+2) :=
    (Cost.poly p).enlarge (by omega) (by omega)
  cases op with
  | zero => exact hz
  | positive => exact positive_cost p
  | negative => exact negative_cost p
  | nonzero => exact hz.compl
  | nonpositive => exact (positive_cost p).compl
  | nonnegative => exact (negative_cost p).compl

private theorem intersect_cost {ι : Type} (s : Finset ι) (X : ι → Set (RealSpace n)) (hn : n ≤ F)
    (h : ∀ i ∈ s, Cost A n (X i) F D) :
    Cost A n (⋂ i ∈ s, X i) F (s.card*D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : zeros (0 : MvPolynomial (Fin n) ℝ) = univ := by ext; simp [zeros]
    simpa [he] using (Cost.poly (A := A) (0 : MvPolynomial (Fin n) ℝ)).enlarge hn le_rfl
  | @insert i s hi ih =>
    have ha := (h i (Finset.mem_insert_self _ _)).inter (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    rw [Finset.set_biInter_insert,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    exact ha.enlarge (by omega) (by omega)

variable (C : Cell n) (e : Fin n ↪ Fin a) (g : Fin m → Space n → ℂ)

def entrySign (op : Comparison) (p : MvPolynomial (Fin (a+m)) ℝ) : Set (RealSpace a) :=
  {x | project e x ∈ C.realDomain ∧
    join (x,fun i => (g i (liftReal (project e x))).re) ∈ signLiteral op p}

private def tupleArgs (v : Arg (a+m)) : Fin (n+1) → Arg (a+m) :=
  Fin.snoc (fun i => .inl ((left a m) (e i))) v

private theorem args_tuple (v : Arg (a+m)) (x : RealSpace (a+m)) :
    args (tupleArgs e v) x = Fin.snoc (project e (project (left a m) x)) (Sum.elim x id v) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [args,tupleArgs,project]

theorem entrySign_cost {δ : ℝ}
    (hz : GraphBudget C δ (fun _ => 0) F) (hg : ∀ i, GraphBudget C δ (g i) F)
    (hF : 2 ≤ F) (op : Comparison) (p : MvPolynomial (Fin (a+m)) ℝ) :
    Cost (Atoms 0) a (entrySign C e g op p) (F+(a+m)+1) (3*m+p.totalDegree+5) := by
  have hn : n+1 ≤ F := arity_le_graph_budget hz
  let Z : Set (RealSpace (a+m)) := args (tupleArgs e (.inr 0)) ⁻¹' graph C (fun _ => 0)
  let T (i : Fin m) := args (tupleArgs e (.inl (right a m i))) ⁻¹' graph C (g i)
  have hZ (z : RealSpace (a+m)) : z ∈ Z ↔ project e (project (left a m) z) ∈ C.realDomain := by
    simp [Z,args_tuple,graph]
  have hT (z : RealSpace (a+m)) (i : Fin m) : z ∈ T i ↔ project e (project (left a m) z) ∈ C.realDomain ∧
      g i (liftReal (project e (project (left a m) z))) = (project (right a m) z i : ℂ) := by
    simp only [T,mem_preimage,args_tuple,graph,mem_ofPred_eq,Fin.init_snoc,Fin.snoc_last,Sum.elim_inl]
    rfl
  let Y := (Z ∩ ⋂ i ∈ Finset.univ, T i) ∩ signLiteral op p
  have he : entrySign C e g op p = front (Nat.le_add_right a m) '' Y := by
    ext x
    constructor
    · rintro ⟨hx,hs⟩
      let t := fun i => (g i (liftReal (project e x))).re
      have hr (i) : g i (liftReal (project e x)) = (t i : ℂ) :=
        Complex.ext rfl ((hg i).2.2.2.2.1 _ (C.realDomain_subset_extend hz.1 hz.2.1.le hx))
      refine ⟨join (x,t),⟨⟨?_,mem_iInter₂.mpr (fun i _ => ?_)⟩,hs⟩,left_join x t⟩
      · rwa [hZ,left_join]
      · rw [hT,left_join,right_join]
        exact ⟨hx,hr i⟩
    · rintro ⟨z,⟨⟨hz,hz'⟩,hs⟩,rfl⟩
      change project e (project (left a m) z) ∈ C.realDomain ∧ _
      have hg : (fun i => (g i (liftReal (project e (project (left a m) z)))).re) = project (right a m) z := by
        funext i
        have ht := ((hT z i).mp (mem_iInter₂.mp hz' i (Finset.mem_univ _))).2
        simp only [ht,Complex.ofReal_re]
      refine ⟨(hZ z).mp hz,?_⟩
      change join (project (left a m) z,fun i => (g i (liftReal (project e (project (left a m) z)))).re) ∈ _
      rwa [hg,join_split]
  have hp (f) (h : GraphBudget C δ f F) (v : Arg (a+m)) :
      Cost (Atoms 0) (a+m) (args (tupleArgs e v) ⁻¹' graph C f) (F+(a+m)) 3 :=
    pullback ((Cost.atom (Atoms.ln h)).enlarge (by omega) le_rfl) hn _
  have hG := intersect_cost Finset.univ T (show a+m ≤ F+(a+m) by omega)
    (fun i _ => hp _ (hg i) (.inl (right a m i)))
  have hc := ((hp _ hz (.inr 0)).inter hG).inter (literal_cost op p)
  rw [he]
  refine (project_many _ Y hc).enlarge (by omega) ?_
  simp only [Finset.card_univ,Fintype.card_fin]
  omega

end

end SharpLN.Formula
