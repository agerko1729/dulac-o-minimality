module

public import SharpLN.SharpWalls

@[expose] public section

/-!
# Selecting components inside a reduct

Intersect ambient charges with qualitative definability in the reduct.
For any union of components of a charged set, an ambient decomposition
of that one set bounds the cost of the union. Definability of the
selection in the reduct will be proved separately.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reduct

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

variable {A L : Assignment} {E U : ℕ → ℕ} {n F D : ℕ} {X Y : Set (RealSpace n)}

/-- Degree zero is reserved for the two constant truth values. -/
def TrivialAtZero (L : Assignment) : Prop :=
  ∀ n X F, L n X F 0 → X = ∅ ∨ X = univ

theorem trivial_cost (hL : TrivialAtZero L) : TrivialAtZero (Cost L) := by
  have aux {n F D : ℕ} {X : Set (RealSpace n)} (h : Cost L n X F D) :
      D = 0 → X = ∅ ∨ X = univ := by
    induction h with
    | atom h => rintro rfl; exact hL _ _ _ h
    | poly p =>
      intro hd
      rcases (zeros p).eq_empty_or_nonempty with he | ⟨x, hx⟩
      · exact .inl he
      right
      apply eq_univ_of_forall
      intro y
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd] at hx ⊢
      simpa only [zeros, mem_ofPred_eq, MvPolynomial.eval_C] using hx
    | enlarge _ _ _ ih => intro h; exact ih (by omega)
    | compl _ ih => intro h; rcases ih h with he | he <;> simp [he]
    | project _ ih =>
      intro h
      rcases ih h with he | he
      · left; simp [he]
      · right
        rw [he]
        exact eq_univ_of_forall fun y => ⟨Fin.snoc y 0, mem_univ _, Fin.init_snoc _ _⟩
    | first _ ih => intro h; rcases ih h with he | he <;> simp [he]
    | last _ ih => intro h; rcases ih h with he | he <;> simp [he]
    | union _ _ ih ih' =>
      intro h
      rcases ih (by omega) with he | he <;> rcases ih' (by omega) with hf | hf <;> simp [he, hf]
    | inter _ _ ih ih' =>
      intro h
      rcases ih (by omega) with he | he <;> rcases ih' (by omega) with hf | hf <;> simp [he, hf]
  exact fun _ _ _ h => aux h rfl

/-- Ambient cost and expressibility in the smaller language, with the
degree-zero convention of §2. -/
def restrict (A L : Assignment) : Assignment :=
  fun n X F D => A n X F D ∧ (∃ f d, Cost L n X f d) ∧ (D = 0 → X = ∅ ∨ X = univ)

theorem closed (ha : Rules A 0) (h : Cost (restrict A L) n X F D) :
    restrict A L n X F D := by
  have hg : ∀ n X F D, restrict A L n X F D → Cost A n X (F + 0) (1 * D) := by
    intro n X F D hx
    simpa only [add_zero, one_mul] using Cost.atom hx.1
  refine ⟨ha.closed _ _ _ _ ?_, ?_, ?_⟩
  · simpa only [add_zero, one_mul] using change_generators (fun _ => 0) (fun _ => 1)
      monotone_const monotone_const (fun _ => le_rfl) hg h
  · induction h with
    | atom h => exact h.2.1
    | poly p => exact ⟨_, _, Cost.poly p⟩
    | enlarge _ _ _ ih => exact ih
    | compl _ ih => obtain ⟨_, _, h⟩ := ih; exact ⟨_, _, h.compl⟩
    | project _ ih => obtain ⟨_, _, h⟩ := ih; exact ⟨_, _, h.project⟩
    | first _ ih => obtain ⟨_, _, h⟩ := ih; exact ⟨_, _, h.first⟩
    | last _ ih => obtain ⟨_, _, h⟩ := ih; exact ⟨_, _, h.last⟩
    | union _ _ ih ih' =>
      obtain ⟨_, _, hx⟩ := ih
      obtain ⟨_, _, hy⟩ := ih'
      exact ⟨_, _, hx.union hy⟩
    | inter _ _ ih ih' =>
      obtain ⟨_, _, hx⟩ := ih
      obtain ⟨_, _, hy⟩ := ih'
      exact ⟨_, _, hx.inter hy⟩
  · rintro rfl
    exact trivial_cost (L := restrict A L) (fun _ _ _ hx => hx.2.2 rfl) _ _ _ h

theorem finite_union {ι : Type*} (s : Finset ι) (Z : ι → Set (RealSpace n))
    (hn : n ≤ F) (hz : ∀ i ∈ s, Cost A n (Z i) F D) :
    Cost A n (⋃ i ∈ s, Z i) F (s.card * D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : zeros (0 : MvPolynomial (Fin n) ℝ) = univ := by ext; simp [zeros]
    simpa [he] using ((Cost.poly (A := A) (0 : MvPolynomial (Fin n) ℝ)).compl.enlarge hn le_rfl)
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    simpa only [max_self] using (hz i (Finset.mem_insert_self i s)).union
      (ih (fun j hj => hz j (Finset.mem_insert_of_mem hj)))

/-- The cost does not depend on the rule by which components are selected. -/
theorem select_cost (ha : Rules A 0) (hc : CellBounds A E U)
    (hx : A n X F D) (hs : ComponentSelection X Y) :
    A n Y (U F) ((D + 2) ^ (3 * E F)) := by
  classical
  obtain ⟨m, hm, P, hp⟩ := hc n 1 F D (fun _ => X) (by omega) (fun _ => hx)
  let s := Finset.univ.filter (fun i => P.part i ⊆ Y)
  have he : Y = ⋃ i ∈ s, P.part i := by
    ext y
    simp only [mem_iUnion, s, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := P.covers y
      have hsub := (P.compatible i 0).resolve_right
        (fun h => Set.disjoint_left.mp h hi (hs.1 hy))
      exact ⟨i, ((P.connected i).2.subset_connectedComponentIn hi hsub).trans (hs.2 y hy), hi⟩
    · rintro ⟨i, hi, hy⟩
      exact hi hy
  obtain ⟨i, _⟩ := P.covers 0
  have hcost := finite_union s P.part (ha.arity _ _ _ _ (hp i)) (fun i _ => Cost.atom (hp i))
  have hsize : s.card ≤ m := by simpa using s.card_le_univ
  have hcount : m ≤ (D + 2) ^ (2 * E F) := by
    rw [pow_mul]
    exact hm.trans (Nat.pow_le_pow_left (by nlinarith) _)
  rw [he]
  apply ha.closed _ _ _ _ (hcost.enlarge le_rfl ?_)
  rw [show 3 * E F = 2 * E F + E F by omega, pow_add]
  exact Nat.mul_le_mul_right _ (hsize.trans hcount)

/-- The induction needs a bound for selections already known to be
expressible. It never charges their qualitative expressions. -/
structure Selection (A : Assignment) (H : ℕ → ℕ) : Prop where
  mono : Monotone H
  arity : ∀ n X F D, Cost A n X F D → n ≤ F
  definable : ∀ n X F D, Cost A n X F D → Definable X
  unary : ∀ X (F D : ℕ), Cost A 1 X F D → b₀ X ≤ (↑((D + 2) ^ H F) : ℕ∞)
  select : ∀ n X Y F D, Cost A n X F D → ComponentSelection X Y →
    (∃ f d, Cost A n Y f d) → Cost A n Y (H F) ((D + 2) ^ H F)

def budget (E U : ℕ → ℕ) (f : ℕ) := U f + 3 * E f

theorem budget_primrec (he : Primrec E) (hu : Primrec U) : Primrec (budget E U) :=
  Primrec.nat_add.comp hu (Primrec.nat_mul.comp (.const 3) he)

theorem selection (ha : Rules A 0) (hc : CellBounds A E U) (he : Monotone E) (hu : Monotone U) :
    Selection (restrict A L) (budget E U) := by
  refine ⟨fun _ _ h => Nat.add_le_add (hu h) (Nat.mul_le_mul_left _ (he h)),
    fun _ _ _ _ hx => ha.arity _ _ _ _ (closed ha hx).1,
    fun _ _ _ _ hx => ha.definable _ _ _ _ (closed ha hx).1, ?_, ?_⟩
  · intro X F D h
    apply (hc.components (closed ha h).1).trans
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (by unfold budget; omega))
  · rintro n X Y F D hx hs ⟨_, _, hy⟩
    have h := select_cost ha hc (closed ha hx).1 hs
    have hy' : Cost (restrict A L) n Y (U F) ((D + 2) ^ (3 * E F)) :=
      Cost.atom ⟨h, (closed ha hy).2.1, fun he => ((pow_ne_zero _ (by omega)) he).elim⟩
    exact hy'.enlarge (by unfold budget; omega)
      (Nat.pow_le_pow_right (by omega) (by unfold budget; omega))

end SharpPeriods.Reduct
