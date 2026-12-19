module

public import PeriodLogic.Express

@[expose] public section

/-!
# Accounting for simultaneous coordinates in formulas

One unit of depth reserves space for a tuple of at most b complex
numbers. Universal and existential quantification use the same space.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset SharpPeriods.Elimination

variable {n b d e : ℕ} {p q : RealSpace n → Prop}

def Says (b d : ℕ) (p : RealSpace n → Prop) : Prop :=
  ∀ N, n + (2*b)*d ≤ N → Express b N p

namespace Says

theorem up (h : Says b d p) (hd : d ≤ e) : Says b e p :=
  fun _ hN => h _ ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) n).trans hN)

theorem iff (h : Says b d p) (he : ∀ x, p x ↔ q x) : Says b d q :=
  fun _ hN => (h _ hN).iff he

theorem truth : Says b d (fun _ : RealSpace n => True) := fun _ _ => .truth

theorem neg (h : Says b d p) : Says b d (fun x => ¬ p x) :=
  fun _ hN => (h _ hN).neg

theorem fixed (P : Prop) : Says b d (fun _ : RealSpace n => P) := by
  by_cases h : P
  · exact truth.iff fun _ => iff_of_true trivial h
  · exact truth.neg.iff fun _ => iff_of_false (by simp) h

theorem conj (h : Says b d p) (g : Says b d q) : Says b d (fun x => p x ∧ q x) :=
  fun _ hN => (h _ hN).conj (g _ hN)

theorem disj (h : Says b d p) (g : Says b d q) : Says b d (fun x => p x ∨ q x) :=
  fun _ hN => (h _ hN).disj (g _ hN)

theorem imp (h : Says b d p) (g : Says b d q) : Says b d (fun x => p x → q x) :=
  (h.neg.disj g).iff fun _ => by tauto

theorem equiv (h : Says b d p) (g : Says b d q) : Says b d (fun x => p x ↔ q x) :=
  ((h.imp g).conj (g.imp h)).iff fun _ => by tauto

theorem every {ι : Type*} [Finite ι] {P : ι → RealSpace n → Prop}
    (h : ∀ i, Says b d (P i)) : Says b d (fun x => ∀ i, P i x) :=
  fun _ hN => .finite fun i => h i _ hN

theorem some {ι : Type*} [Finite ι] {P : ι → RealSpace n → Prop}
    (h : ∀ i, Says b d (P i)) : Says b d (fun x => ∃ i, P i x) :=
  (every fun i => (h i).neg).neg.iff fun _ => by simp

theorem vector {k : ℕ} (hk : k ≤ 2*b) {p : RealSpace (n+k) → Prop}
    (hp : Says b d p) : Says b (d+1) (fun x => ∃ y : RealSpace k, p (Fin.append x y)) := by
  intro N hN
  rw [Nat.mul_succ] at hN
  exact Express.vector (by omega) (hp N (by omega))

end Says

def bound (b d : ℕ) := levelZero^[10] (16+b+1+2*b*d)

theorem Says.eventually {p : RealSpace 1 → Prop} (h : Says b d p)
    (he : ∀ᶠ t : ℝ in Filter.atTop, p (fun _ => t)) : p (fun _ => (bound b d : ℝ)) := by
  obtain ⟨f,hf,hp⟩ := h _ le_rfl
  apply (hp _).mp
  refine (hf.mono (show b ≤ 16+b+1+2*b*d by omega)).eventually (by omega) (by omega) (by omega) ?_
  exact he.mono fun t ht => (hp _).mpr ht

end SharpPeriods.Logic
