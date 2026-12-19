module

public import SharpPfaffian.Geometry.AnalyticGraphs
public import SharpPfaffian.Geometry.Omitted
public import SharpPfaffian.Chain.Conversion

@[expose] public section

/-!
# A common tower for both kinds of presentations

The output language can name an arbitrary mixture of
ordinary partial chains and locally triangular analytic
branches. Each predicate keeps its assigned charge.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Tower Set

set_option autoImplicit false

noncomputable section

variable {A : Assignment}

/-- The third alternative absorbs the fixed cost of pulling
back omitted arguments, as in `supplied_row`. -/
def Presented (A : Assignment) : Assignment := fun n X F D =>
  Chain.Graphs A n X F D ∨ AnalyticGraphs A n X F D ∨
    (n ≤ F ∧ 0 < D ∧ AnalyticGraphs A n X (widened F) (liftedDegree D))

def familyRate (T : System A) (F : ℕ) := Chain.total F + outputRate T F + 3*outputRate T (widened F)

theorem familyRate_primrec (T : System A) : Primrec (familyRate T) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp Chain.total_primrec (outputRate_primrec T))
    (Primrec.nat_mul.comp (.const 3) ((outputRate_primrec T).comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 2))))

theorem familyRate_mono (T : System A) : Monotone (familyRate T) :=
  fun _ _ h => Nat.add_le_add (Nat.add_le_add (Chain.total_mono h) (outputRate_mono T h))
    (Nat.mul_le_mul_left _ (outputRate_mono T (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)))

private theorem grow_conversion {T : System A} {n F D K : ℕ} {X : Set (RealSpace n)}
    (h : Cost (T.atom F) n X F ((D+2)^F)) (hk : F ≤ K) : Cost (T.atom K) n X K ((D+2)^K) :=
  (T.retain hk h).enlarge hk (Nat.pow_le_pow_right (by omega) hk)

theorem family_conversion {L : Assignment} (T : System A)
    (h : ∀ n X F D, L n X F D → Presented A n X F D) : Conversion T (adjoin A L) (familyRate T) := by
  have a := Chain.conversion T
  have b := analytic_conversion (L := AnalyticGraphs A) T (fun _ _ _ _ hx => hx)
  constructor
  · rintro n X F D (hx | hx)
    · exact a.arity _ _ _ _ (.inl hx)
    rcases h _ _ _ _ hx with ha | hb | hc
    · exact a.arity _ _ _ _ (.inr ha)
    · exact b.arity _ _ _ _ (.inr hb)
    · exact hc.1
  · rintro n X F (hx | hx)
    · exact a.zero _ _ _ (.inl hx)
    rcases h _ _ _ _ hx with ha | hb | hc
    · exact a.zero _ _ _ (.inr ha)
    · exact b.zero _ _ _ (.inr hb)
    · exact hc.2.1.false.elim
  intro n X F D hx hd
  have ha : Chain.total F ≤ familyRate T F := by unfold familyRate; omega
  have hb : outputRate T F ≤ familyRate T F := by unfold familyRate; omega
  rcases hx with hx | hx
  · exact grow_conversion (a.atom _ _ _ _ (.inl hx) hd) ha
  rcases h _ _ _ _ hx with hx | hx | ⟨_,_,hx⟩
  · exact grow_conversion (a.atom _ _ _ _ (.inr hx) hd) ha
  · exact grow_conversion (b.atom _ _ _ _ (.inr hx) hd) hb
  have hc : outputRate T (widened F) ≤ familyRate T F := by unfold familyRate; omega
  have hh := b.atom _ _ _ _ (.inr hx) (show 0 < liftedDegree D by unfold liftedDegree; omega)
  have hp : liftedDegree D+2 ≤ (D+2)^3 := by
    have he : liftedDegree D+2 ≤ 2*(D+2)^2 := by unfold liftedDegree; nlinarith
    rw [pow_succ']
    exact he.trans (Nat.mul_le_mul_right _ (by omega))
  refine (T.retain hc hh).enlarge hc ?_
  have ht := Nat.pow_le_pow_left hp (outputRate T (widened F))
  rw [← pow_mul] at ht
  exact ht.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))

def FamilyClaims : Prop :=
  ∀ (L A : Assignment) (H : ℕ → ℕ), Sharp L A H → Primrec H →
    ∃ (T : System A) (u : ℕ → ℕ), Primrec u ∧ Monotone u ∧
      ∀ M : Assignment, (∀ n X F D, M n X F D → Presented A n X F D) →
        Conversion T (adjoin A M) u ∧ Effective (adjoin A M)

theorem families_verified : FamilyClaims := by
  intro L A H h hp
  obtain ⟨C,hc⟩ := scalar_step
  obtain ⟨T⟩ := exists_system (C := C) hc h hp
  refine ⟨T,familyRate T,familyRate_primrec T,familyRate_mono T,fun M hm => ?_⟩
  have ht := family_conversion T hm
  exact ⟨ht,ht.effective (familyRate_primrec T) (familyRate_mono T)⟩

end
end SharpLN.Triangular
