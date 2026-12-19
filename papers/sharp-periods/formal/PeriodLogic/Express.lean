module

public import PeriodElimination.Uncounted

@[expose] public section

/-!
# Integer sign formulas for predicates with real parameters

Real quantification occupies a coordinate. Boolean operations and
quantification over fixed finite sets reuse coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset SharpPeriods.Elimination Set

variable {n N b : ℕ}

def Express (b N : ℕ) (p : RealSpace n → Prop) : Prop :=
  ∃ f : SignFormula N n, Small f b ∧ ∀ x, x ∈ f.realize ↔ p x

namespace Express

variable {p q : RealSpace n → Prop}

theorem iff (h : Express b N p) (e : ∀ x, p x ↔ q x) : Express b N q := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,fun x => (h x).trans (e x)⟩

theorem truth : Express b N (fun _ : RealSpace n => True) :=
  ⟨.truth,by simp [Elimination.Small,SignFormula.tests],fun _ => Iff.rfl⟩

theorem neg (h : Express b N p) : Express b N (fun x => ¬ p x) :=
  let ⟨f,hf,h⟩ := h
  ⟨.neg f,hf,fun x => (h x).not⟩

theorem conj (h : Express b N p) (g : Express b N q) : Express b N (fun x => p x ∧ q x) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  refine ⟨.conj f v,fun a ha => ?_,fun x => and_congr (h x) (g x)⟩
  exact (mem_union.mp ha).elim (hf a) (hv a)

theorem disj (h : Express b N p) (g : Express b N q) : Express b N (fun x => p x ∨ q x) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  refine ⟨.disj f v,fun a ha => ?_,fun x => or_congr (h x) (g x)⟩
  exact (mem_union.mp ha).elim (hf a) (hv a)

theorem finite {ι : Type*} [Finite ι] {P : ι → RealSpace n → Prop} (h : ∀ i, Express b N (P i)) :
    Express b N (fun x => ∀ i, P i x) := by
  classical
  let _ := Fintype.ofFinite ι
  have go (s : Finset ι) : Express b N (fun x => ∀ i ∈ s, P i x) := by
    induction s using Finset.induction_on with
    | empty => exact truth.iff (by simp)
    | insert a s _ ih => exact ((h a).conj ih).iff (by simp)
  exact (go Finset.univ).iff (by simp)

theorem ex (h : n < N) {p : RealSpace (n+1) → Prop} (hp : Express b N p) :
    Express b N (fun x => ∃ z : ℝ, p (Fin.snoc x z)) :=
  let ⟨f,hf,he⟩ := hp
  ⟨.ex h f,hf,fun _ => exists_congr fun _ => he _⟩

theorem vector {k : ℕ} (h : n+k ≤ N) {p : RealSpace (n+k) → Prop}
    (hp : Express b N p) : Express b N (fun x => ∃ y : RealSpace k, p (Fin.append x y)) := by
  induction k with
  | zero =>
    have hr (x : RealSpace n) (y : RealSpace 0) : Fin.append x y = x := by
      ext i
      exact Fin.append_left x y i
    exact hp.iff fun x => by simp [hr]
  | succ k ih =>
    have hq := ih (by omega) (ex (by omega : n+k < N) hp)
    refine hq.iff fun x => ?_
    constructor
    · rintro ⟨y,t,hy⟩
      exact ⟨Fin.snoc y t,by rwa [Fin.append_snoc]⟩
    · rintro ⟨y,hy⟩
      refine ⟨Fin.init y,y (Fin.last k),?_⟩
      rwa [← Fin.append_snoc,Fin.snoc_init_self]

end Express

end SharpPeriods.Logic
