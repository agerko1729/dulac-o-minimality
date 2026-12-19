module

public import SharpLN.Regrading
public import SharpLN.FirstOrder

@[expose] public section

/-!
# The sharp operations and first-order exhaustion

Spell out the costs of individual operations. For any
nonempty finite family the format is the maximum and
the degree is the sum of the individual input degrees.
Exhaustion is equality with first-order definability in
the ordered real field expanded by LN and exp graphs.
-/

namespace SharpLN.Filtration.Rules

open LN Set

set_option autoImplicit false

noncomputable section

variable {A : Assignment} (h : Rules A 0) {n F F' D D' : ℕ} {X : Set (RealSpace n)}

include h

theorem first_order (S : Set (RealSpace n)) :
    (∃ F D, A n S F D) ↔ (univ : Set ℝ).Definable Model.language S :=
  (h.exhaustive S).trans (Model.definable_iff S).symm

theorem mono (hx : A n X F D) (hf : F ≤ F') (hd : D ≤ D') : A n X F' D' :=
  h.closed _ _ _ _ ((Cost.atom hx).enlarge hf hd)

theorem polynomial (p : MvPolynomial (Fin n) ℝ) : A n (zeros p) n p.totalDegree :=
  h.closed _ _ _ _ (Cost.poly p)

theorem exponential : A 2 expGraph 2 1 := h.generators _ _ _ _ .exp

theorem complement (hx : A n X F D) : A n Xᶜ F D :=
  h.closed _ _ _ _ (Cost.atom hx).compl

theorem projection {S : Set (RealSpace (n+1))} (hs : A (n+1) S F D) :
    A n (Fin.init '' S) F D :=
  h.closed _ _ _ _ (Cost.atom hs).project

theorem cylinders (hx : A n X F D) :
    A (n+1) (Fin.tail ⁻¹' X) (F+1) D ∧ A (n+1) (Fin.init ⁻¹' X) (F+1) D :=
  ⟨h.closed _ _ _ _ (Cost.atom hx).first,h.closed _ _ _ _ (Cost.atom hx).last⟩

theorem finite_operations {ι : Type*} (s : Finset ι) (S : ι → Set (RealSpace n))
    (f d : ι → ℕ) (hn : n ≤ F) (hf : ∀ i ∈ s, f i ≤ F)
    (hx : ∀ i ∈ s, A n (S i) (f i) (d i)) :
    A n (⋃ i ∈ s, S i) F (∑ i ∈ s, d i) ∧ A n (⋂ i ∈ s, S i) F (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : zeros (0 : MvPolynomial (Fin n) ℝ) = univ := by ext; simp [zeros]
    have hu : A n univ F 0 := by simpa [he] using h.mono (h.polynomial 0) hn le_rfl
    simpa using And.intro (h.complement hu) hu
  | @insert i s hi ih =>
    obtain ⟨hu,hv⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    have ha := Finset.mem_insert_self i s
    have hc := Cost.atom (hx i ha)
    have hm := max_le (hf i ha) (le_refl F)
    rw [Finset.set_biUnion_insert,Finset.set_biInter_insert,Finset.sum_insert hi]
    exact ⟨h.closed _ _ _ _ ((hc.union (Cost.atom hu)).enlarge hm le_rfl),
      h.closed _ _ _ _ ((hc.inter (Cost.atom hv)).enlarge hm le_rfl)⟩

theorem finite_max_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (S : ι → Set (RealSpace n)) (f d : ι → ℕ) (hx : ∀ i ∈ s, A n (S i) (f i) (d i)) :
    A n (⋃ i ∈ s, S i) (s.sup f) (∑ i ∈ s, d i) ∧
      A n (⋂ i ∈ s, S i) (s.sup f) (∑ i ∈ s, d i) := by
  obtain ⟨i,hi⟩ := hs
  exact h.finite_operations s S f d ((h.arity _ _ _ _ (hx i hi)).trans (Finset.le_sup hi))
    (fun _ hj => Finset.le_sup hj) hx

end

end SharpLN.Filtration.Rules
