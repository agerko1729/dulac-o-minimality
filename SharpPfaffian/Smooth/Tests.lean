module

public import SharpPfaffian.Extension.Sharp
public import SharpLN.SmoothBoundedExpr

@[expose] public section

/-!
# Polynomials and quantified tests of controlled cost

A predicate has weight `w` if it can be used, after any renaming
or identification of variables, at format `F+n+w` and degree
`(D+1)w`. Vector quantification costs the width of the bound vector.
This keeps the estimates independent of the real coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set SmoothSA

/-- A bound uniform in the variable names. -/
def Test (A : Assignment) (F D w : ℕ) {σ : Type} (P : (σ → ℝ) → Prop) : Prop :=
  ∀ n (s : σ → Fin n), Cost A n {x | P (x ∘ s)} (F+n+w) ((D+1)*w)

namespace Test

variable {A : Assignment} {F D u v d m : ℕ} {σ τ : Type}
variable {P Q : (σ → ℝ) → Prop}

theorem cost {P : RealSpace m → Prop} (hp : Test A F D u P) :
    Cost A m {x | P x} (F+m+u) ((D+1)*u) := hp m id

theorem mono (hp : Test A F D u P) (h : u ≤ v) : Test A F D v P :=
  fun n s => (hp n s).enlarge (Nat.add_le_add_left h _) (Nat.mul_le_mul_left _ h)

theorem congr (hp : Test A F D u P) (he : ∀ x, P x ↔ Q x) : Test A F D u Q := by
  have h : P = Q := funext fun x => propext (he x)
  rwa [← h]

theorem rename (hp : Test A F D u P) (s : σ → τ) :
    Test A F D u (fun x => P (x ∘ s)) := fun n t => hp n (t ∘ s)

theorem atom {X : Set (RealSpace m)} (hx : Cost A m X F D) (hm : m ≤ F)
    (t : Fin m → σ) : Test A F D 2 (fun x => x ∘ t ∈ X) := by
  intro n s
  exact (Formula.pullback hx hm (fun i => .inl (s (t i)))).enlarge (by omega) (by omega)

theorem neg (hp : Test A F D u P) : Test A F D u (fun x => ¬ P x) :=
  fun n s => (hp n s).compl

theorem both (hp : Test A F D u P) (hq : Test A F D v Q) :
    Test A F D (u+v) (fun x => P x ∧ Q x) := by
  intro n s
  exact ((hp n s).inter (hq n s)).enlarge (by omega) (by rw [Nat.mul_add])

theorem implies (hp : Test A F D u P) (hq : Test A F D v Q) :
    Test A F D (u+v) (fun x => P x → Q x) :=
  (hp.both hq.neg).neg.congr (by tauto)

theorem const (p : Prop) : Test A F D 0 (fun _ : σ → ℝ => p) := by
  intro n s
  have he : zeros (0 : MvPolynomial (Fin n) ℝ) = univ := by ext; simp [zeros]
  have ht : Cost A n univ (F+n) 0 := by
    simpa [he] using (Cost.poly (A := A) (0 : MvPolynomial (Fin n) ℝ)).enlarge
      (show n ≤ F+n by omega) le_rfl
  by_cases h : p
  · simpa [h] using ht
  · simpa [h] using ht.compl

theorem all {ι : Type} [Fintype ι] {P : ι → (σ → ℝ) → Prop}
    (hp : ∀ i, Test A F D u (P i)) :
    Test A F D (Fintype.card ι * u) (fun x => ∀ i, P i x) := by
  classical
  have aux (s : Finset ι) : Test A F D (s.card*u) (fun x => ∀ i ∈ s, P i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using const (A := A) (F := F) (D := D) (σ := σ) True
    | @insert i s hi ih =>
      simpa only [Finset.card_insert_of_notMem hi, Nat.succ_mul, Finset.forall_mem_insert, add_comm]
        using (hp i).both ih
  simpa using aux Finset.univ

variable {f g : (σ → ℝ) → ℝ}

private theorem expr_rename (h : BExpr d f) (s : σ → τ) :
    BExpr d (fun x => f (x ∘ s)) := by
  obtain ⟨p, hd, he⟩ := h
  simpa only [he] using BExpr.subst (X := fun (x : τ → ℝ) => x ∘ s) p hd
    (fun i => BExpr.var (s i))

theorem equal (hf : BExpr d f) (hg : BExpr d g) :
    Test A F D d (fun x => f x = g x) := by
  intro n s
  obtain ⟨p, hd, he⟩ := expr_rename (hf.sub hg) s
  have hset : {x | f (x ∘ s) = g (x ∘ s)} = zeros p := by ext; simp [zeros, he, sub_eq_zero]
  change Cost A n {x | f (x ∘ s) = g (x ∘ s)} _ _
  rw [hset]
  exact (Cost.poly p).enlarge (by omega) (hd.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem lt (hf : BExpr d f) (hg : BExpr d g) :
    Test A F D (d+2) (fun x => f x < g x) := by
  intro n s
  obtain ⟨p, hd, he⟩ := expr_rename (hf.sub hg) s
  have hset : {x | f (x ∘ s) < g (x ∘ s)} = {x | MvPolynomial.eval x p < 0} := by
    ext; simp [he]
  change Cost A n {x | f (x ∘ s) < g (x ∘ s)} _ _
  rw [hset]
  exact (Formula.negative_cost p).enlarge (by omega)
    ((Nat.add_le_add_right hd 2).trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem le (hf : BExpr d f) (hg : BExpr d g) :
    Test A F D (d+2) (fun x => f x ≤ g x) :=
  (lt hg hf).neg.congr (by simp)

theorem existsVec {P : (σ → ℝ) → RealSpace m → Prop}
    (h : Test A F D u (fun x : σ ⊕ Fin m → ℝ => P (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Test A F D (u+m) (fun x => ∃ v, P x v) := by
  intro n s
  let i : σ ⊕ Fin m → Fin (n+m) := Sum.elim (Fin.castAdd m ∘ s) (Fin.natAdd n)
  let U : Set (RealSpace (n+m)) :=
    {x | P (fun j => x (Fin.castAdd m (s j))) (fun j => x (Fin.natAdd n j))}
  have hu : Cost A (n+m) U (F+(n+m)+u) ((D+1)*u) := h (n+m) i
  have he : {x | ∃ v, P (x ∘ s) v} = Formula.front (Nat.le_add_right n m) '' U := by
    ext x
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨Fin.append x v, ?_, ?_⟩
      · simpa [U, Function.comp_def] using hv
      · ext j
        exact Fin.append_left x v j
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz⟩
  change Cost A n {x | ∃ v, P (x ∘ s) v} _ _
  rw [he]
  exact (Formula.project_many _ U hu).enlarge (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem forallVec {P : (σ → ℝ) → RealSpace m → Prop}
    (h : Test A F D u (fun x : σ ⊕ Fin m → ℝ => P (x ∘ Sum.inl) (x ∘ Sum.inr))) :
    Test A F D (u+m) (fun x => ∀ v, P x v) :=
  (existsVec (P := fun x v => ¬ P x v) h.neg).neg.congr (by simp)

theorem existsReal {P : (σ → ℝ) → ℝ → Prop}
    (h : Test A F D u (fun x : σ ⊕ Fin 1 → ℝ => P (x ∘ Sum.inl) (x (.inr 0)))) :
    Test A F D (u+1) (fun x => ∃ t, P x t) := by
  apply (existsVec (P := fun x v => P x (v 0)) h).congr
  intro x
  exact ⟨fun ⟨v, hv⟩ => ⟨v 0, hv⟩, fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩⟩

theorem forallReal {P : (σ → ℝ) → ℝ → Prop}
    (h : Test A F D u (fun x : σ ⊕ Fin 1 → ℝ => P (x ∘ Sum.inl) (x (.inr 0)))) :
    Test A F D (u+1) (fun x => ∀ t, P x t) :=
  (existsReal (P := fun x v => ¬ P x v) h.neg).neg.congr (by simp)

end Test

end SharpLN.Extension
