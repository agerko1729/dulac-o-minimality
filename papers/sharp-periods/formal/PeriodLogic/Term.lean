module

public import PeriodLogic.Names

@[expose] public section

/-!
# Graphs of arithmetic expressions and simultaneous substitution
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset

variable {n m b d e : ℕ} {f g : RealSpace n → ℂ}

/-- The graph remains available after adding or reusing coordinates. -/
structure Term (b d : ℕ) (f : RealSpace n → ℂ) : Prop where
  graph : ∀ {m} (r : Fin n → Fin m) {y : RealSpace m → ℂ}, Name y →
    Says b d (fun x => f (x ∘ r) = y x)

theorem Name.term (h : Name f) (hb : 2 ≤ b) : Term b d f :=
  ⟨fun r _ hy => (h.reindex r).eq hy hb⟩

theorem Term.up (h : Term b d f) (hd : d ≤ e) : Term b e f :=
  ⟨fun r _ hy => (h.graph r hy).up hd⟩

theorem Term.reindex (h : Term b d f) (r : Fin n → Fin m) : Term b d (fun x => f (x ∘ r)) :=
  ⟨fun s _ hy => h.graph (s ∘ r) hy⟩

theorem Term.congr (h : Term b d f) (he : ∀ x, f x = g x) : Term b d g :=
  funext he ▸ h

variable {ι : Type*} [Fintype ι] {v : RealSpace n → ι → ℂ}

theorem Says.bind (hc : Fintype.card ι ≤ b) (hv : ∀ i, Term b d (fun x => v x i))
    {P : RealSpace n → (ι → ℂ) → Prop}
    (h : ∀ {m} (r : Fin n → Fin m) (y : RealSpace m → ι → ℂ),
      (∀ i, Name (fun x => y x i)) → Says b d (fun x => P (x ∘ r) (y x))) :
    Says b (d+1) (fun x => P x (v x)) := by
  let Q x y := (∀ i, v x i = y i) ∧ P x y
  have hh : Says b (d+1) (fun x => ∃ y, Q x y) := by
    apply Says.complexes hc
    intro m r y hy
    exact (Says.every fun i => (hv i).graph r (hy i)).conj (h r y hy)
  refine hh.iff fun x => ?_
  constructor
  · rintro ⟨y,hv,hy⟩
    rwa [funext hv]
  · exact fun hp => ⟨_,fun _ => rfl,hp⟩

theorem Term.bind (hc : Fintype.card ι ≤ b) (hv : ∀ i, Term b d (fun x => v x i))
    {G : RealSpace n → (ι → ℂ) → ℂ}
    (h : ∀ {m} (r : Fin n → Fin m) (y : RealSpace m → ι → ℂ),
      (∀ i, Name (fun x => y x i)) → Term b d (fun x => G (x ∘ r) (y x))) :
    Term b (d+1) (fun x => G x (v x)) := by
  constructor
  intro m r z hz
  refine Says.bind (v := fun x => v (x ∘ r)) (P := fun x y => G (x ∘ r) y = z x)
    hc (fun i => (hv i).reindex r) ?_
  intro k s y hy
  exact (h (s ∘ r) y hy).graph id (hz.reindex s)

end SharpPeriods.Logic
