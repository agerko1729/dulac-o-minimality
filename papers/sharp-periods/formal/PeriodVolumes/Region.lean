module

public import PeriodVolumes.Generic
public import PeriodVolumes.Signs

@[expose] public section

/-!
# Semialgebraic admissibility on the generic coefficient locus

One polynomial excludes the exceptional parameters. All
inequalities on the closed ball and its sphere are imposed
with a single block of universal quantifiers.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes MvPolynomial SharpLN.Formula SharpLN.Delineation

variable {k m d l n F D N : ℕ}

theorem formula_all (q : SignFormula N (k+m)) (hk : k+m ≤ N) :
    ∃ r : SignFormula N k, r.tests = q.tests ∧
      r.realize = {z | ∀ y : RealSpace m, Fin.append z y ∈ q.realize} := by
  induction m with
  | zero =>
    refine ⟨q,rfl,?_⟩
    have he (z : RealSpace k) (y : RealSpace 0) : Fin.append z y = z := by
      ext i
      exact Fin.append_left z y i
    ext z
    simp only [mem_ofPred_eq,he,forall_const]
  | succ m ih =>
    let r : SignFormula N (k+m) := .all (by omega) q
    obtain ⟨u,hu,he⟩ := ih r (by omega)
    refine ⟨u,hu,?_⟩
    rw [he]
    ext z
    change (∀ y : RealSpace m, ∀ v : ℝ, Fin.snoc (Fin.append z y) v ∈ q.realize) ↔ _
    constructor
    · intro h y
      rw [← Fin.snoc_init_self y,Fin.append_snoc]
      exact h _ _
    · intro h y v
      rw [← Fin.append_snoc]
      exact h _

def regionDegree (d l H : ℕ) := max 4 (max H ((l+1)*(1+d)))

theorem region_formula (p : RPoly (arity m d l)) :
    ∃ q : SignFormula (arity m d l+m) (arity m d l), q.realize = region p ∧
      ListBound q.tests (regionDegree d l p.totalDegree) := by
  let n := arity m d l
  let a := front (Nat.le_add_right n m)
  let x := back (Nat.le_add_left m n)
  have ha : Copy a := Copy.left _ _
  have hx : Copy x := Copy.right _ _
  let b := (l+1)*(1+d)
  have hb : 1+d ≤ b := Nat.le_mul_of_pos_left _ (Nat.succ_pos l)
  have hL (i : Fin (l+1)) : Rep (fun z => labels (decode (a z)) i (x z)) (1+d) :=
    eval_rep (decode_rep ha) hx _
  have hP : Rep (fun z => product (labels (decode (a z))) (x z)) b := by
    simpa only [b,product,Fintype.card_fin] using Rep.prod hL
  have hQ : Rep (fun z => roof (decode (a z)) (x z)) b :=
    (eval_rep (decode_rep ha) hx _).mono hb
  obtain ⟨r,hr,er⟩ := (square_rep hx).sub (Rep.const 4 2)
  obtain ⟨v,hv,ev⟩ := hQ.sub hP
  obtain ⟨w,hw,ew⟩ := hL 0
  obtain ⟨u,hu,eu⟩ := Rep.evaluate ha p le_rfl
  let atom : Comparison → RPoly (n+m) → SignFormula (n+m) (n+m) := .atom le_rfl
  let f := (atom .nonzero u).conj
    (((atom .positive r).disj (atom .positive v)).conj ((atom .nonzero r).disj (atom .negative w)))
  have hm (t : RealSpace n) (y : RealSpace m) :
      Fin.append t y ∈ f.realize ↔ eval t p ≠ 0 ∧
        (y ∈ closedTwo m → product (labels (decode t)) y < roof (decode t) y) ∧
        (y ∈ sphereTwo m → labels (decode t) 0 y < 0) := by
    simp only [f,atom,SignFormula.realize,signLiteral,SharpLN.Filtration.zeros,mem_compl_iff,
      mem_ofPred_eq,mem_inter_iff,mem_union,er,ev,ew,eu,a,x,front_app,back_app,closedTwo,
      sphereTwo,sub_pos,sub_eq_zero,imp_iff_not_or,not_le]
  obtain ⟨q,hq,eq⟩ := formula_all f le_rfl
  refine ⟨q,?_,?_⟩
  · rw [eq]
    ext t
    simp only [mem_ofPred_eq,hm,forall_and,forall_const,region,mem_preimage,mem_inter_iff,
      genericSet,encode_decode,admissible]
  · have hf : f.tests = {u,r,v,w} := by
      have hi : Fin.castLE (le_refl (n+m)) = id := rfl
      ext j
      simp only [f,atom,SignFormula.tests,hi,rename_id,Finset.mem_union,Finset.mem_singleton,
        Finset.mem_insert]
      tauto
    rw [hq,hf]
    constructor
    · have h₁ := Finset.card_insert_le u {r,v,w}
      have h₂ := Finset.card_insert_le r {v,w}
      have h₃ := Finset.card_insert_le v {w}
      simp only [Finset.card_singleton] at h₃
      unfold regionDegree
      omega
    · intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> unfold regionDegree <;> omega

theorem region_budget (p : RPoly (arity m d l)) :
    SharpLN.FiberDescent.SignBudget id (region p)
      (price (arity m d l+m) (regionDegree d l p.totalDegree)) := by
  obtain ⟨q,hq,hb⟩ := region_formula p
  obtain ⟨T,ht,hd⟩ := SignTower.build q.tests hb
  have hc := hd (arity m d l) (Nat.le_add_right _ _)
  exact ⟨_,hc.card,hc.degree,hq ▸ T.invariant q ht⟩


end SharpPeriods.Volumes
