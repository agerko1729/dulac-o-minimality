module

public import SharpLN.WindowCosts
public import SharpLN.NeighborhoodCosts

@[expose] public section

/-!
# Costs of endpoint and neighborhood quantifiers (§9.3)

In a window predicate the two endpoints can be free
variables, bound variables, or fixed real constants.
Neighborhood quantification keeps the endpoints fixed.
-/

namespace SharpLN.Presentation.HeightTest

open LN Filtration Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n v F D : ℕ} {A : Assignment} {s : RealSpace n → Finset ℝ}

abbrev Window (n : ℕ) := ℝ → ℝ → Set (RealSpace n)

def Window.test (T : Window n) (e : Fin n → Fin v) (i j : Fin v) : Set (RealSpace v) :=
  {z | z ∘ e ∈ T (z i) (z j)}

def Window.nearby (T : Window n) : Window n :=
  fun a b => {x | ∀ᶠ y in 𝓝 x, y ∈ T a b}

def Window.neg (T : Window n) : Window n := fun a b => (T a b)ᶜ

def Window.someAt (T : Window n) : Set (RealSpace (n+1)) :=
  {z | ∃ a b, z (Fin.last n) ∈ Ioo a b ∧ Fin.init z ∈ T a b}

def Window.Budget (T : Window n) (A : Assignment) (c F D : ℕ) : Prop :=
  ∀ v (e : Fin n → Fin v) i j, Cost A v (T.test e i j) (F+c*v) D

def hitWindow (s : RealSpace n → Finset ℝ) : Window n := fun a b => windowHit s (Ioo a b)
def doubleWindow (s : RealSpace n → Finset ℝ) : Window n := fun a b => windowDouble s (Ioo a b)
def boundWindow (s : RealSpace n → Finset ℝ) : Window n := containedWindow s

theorem hitBudget (hn : n+1 ≤ F) (h : Cost A (n+1) (heights s) F D) :
    (hitWindow s).Budget A 1 (F+3) (2*D+19) :=
  fun _ e i j => (hit_cost hn h e i j).enlarge (by omega) (by omega)

theorem doubleBudget (hn : n+1 ≤ F) (h : Cost A (n+1) (heights s) F D) :
    (doubleWindow s).Budget A 1 (F+3) (2*D+19) :=
  fun _ e i j => (double_cost hn h e i j).enlarge (by omega) (by omega)

theorem boundBudget (hn : n+1 ≤ F) (h : Cost A (n+1) (heights s) F D) :
    (boundWindow s).Budget A 1 (F+3) (2*D+19) :=
  fun _ e i j => (within_cost hn h e i j).enlarge (by omega) (by omega)

namespace Window.Budget

variable {T : Window n}

theorem neg {c : ℕ} (h : T.Budget A c F D) : T.neg.Budget A c F D :=
  fun v e i j => (h v e i j).compl

theorem nearby (h : T.Budget A 1 F D) : T.nearby.Budget A 2 (F+2*n+3) (D+6*n+3) := by
  intro v e i j
  let k : Fin n → Fin (v+1+n) := Fin.natAdd (v+1)
  let P := T.test k (i.castSucc.castAdd n) (j.castSucc.castAdd n)
  have ht (x : RealSpace v) (r : ℝ) (y : RealSpace n) :
      Fin.append (Fin.snoc x r) y ∈ P ↔ y ∈ T (x i) (x j) := by
    have he : Fin.append (Fin.snoc x r) y ∘ k = y := funext fun l => Fin.append_right _ _ l
    simp only [P,test,mem_ofPred_eq,he,Fin.append_left,Fin.snoc_castSucc]
  have he : T.nearby.test e i j = localTest e P := by
    ext x; simp only [test,Window.nearby,mem_ofPred_eq,localTest,ht]
  rw [he]
  exact (localTest_cost e (h _ _ _ _) (fun x r y => (ht x r y).trans (ht x 0 y).symm)).enlarge
    (by omega) le_rfl

theorem someAt (h : T.Budget A 2 F D) :
    Cost A (n+1) T.someAt (F+2*n+6) (D+6) := by
  let e := rise (rise (Fin.castSucc : Fin n → Fin (n+1)))
  let i := (Fin.last (n+1)).castSucc
  let j := Fin.last (n+1+1)
  let t := (Fin.last n).castSucc.castSucc
  have he : T.someAt = Formula.existsLast (Formula.existsLast (inside i j t ∩ T.test e i j)) := by
    ext z
    simp only [Window.someAt,mem_ofPred_eq,Formula.existsLast,mem_inter_iff,inside,less,
      test,i,j,t,e,Fin.snoc_last,Fin.snoc_castSucc,snoc_rise,mem_Ioo]
    rfl
  rw [he]
  exact (Formula.existsLast_cost (Formula.existsLast_cost
    ((inside_cost _ _ _).inter (h _ _ _ _)))).enlarge (by omega) (by omega)

theorem some (h : T.Budget A 2 F D) : Cost A n {x | ∃ a b, x ∈ T a b} (F+2*n+4) D := by
  let e := rise (rise (id : Fin n → Fin n))
  let i := (Fin.last n).castSucc
  let j := Fin.last (n+1)
  have he : {x | ∃ a b, x ∈ T a b} = Formula.existsLast (Formula.existsLast (T.test e i j)) := by
    ext x; simp [Formula.existsLast,test,i,j,e]
  rw [he]
  exact (Formula.existsLast_cost (Formula.existsLast_cost (h _ _ _ _))).enlarge (by omega) le_rfl

theorem fixed (h : T.Budget A 1 F D) (a b : ℝ) : Cost A n (T a b) (F+2*n+2) (D+2) := by
  let e := rise (rise (id : Fin n → Fin n))
  let i := (Fin.last n).castSucc
  let j := Fin.last (n+1)
  let p : Fin (n+1+1) → Formula.Arg n := Fin.snoc (Fin.snoc Sum.inl (.inr a)) (.inr b)
  have hp (x : RealSpace n) : Formula.args p x = Fin.snoc (Fin.snoc x a) b := by
    refine funext (Fin.lastCases ?_ (Fin.lastCases ?_ (fun l => ?_))) <;> simp [Formula.args,p]
  have he : T a b = Formula.args p ⁻¹' T.test e i j := by ext x; simp [test,hp,i,j,e]
  rw [he]
  exact (Formula.pullback (h _ e i j) (by omega) p).enlarge (by omega) le_rfl

end Window.Budget

end

end SharpLN.Presentation.HeightTest
