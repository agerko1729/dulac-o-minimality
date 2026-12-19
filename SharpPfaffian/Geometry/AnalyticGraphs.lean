module

public import SharpPfaffian.Geometry.AnalyticSystem
public import SharpPfaffian.Geometry.Step
public import SharpPfaffian.Tower.Union

@[expose] public section

/-!
# Costed joint graphs and outputs of analytic branch systems

The tower contains each graph and output test at a stage
bounded by the number of states. A reduct may name any
chosen family with their original charges.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Tower Set

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {p n F D a b w : ℕ}

def outputRate (T : System A) (F : ℕ) := analyticRate T F+2+rowFormat (analyticRate T F)

theorem outputRate_primrec (T : System A) : Primrec (outputRate T) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (analyticRate_primrec T) (.const 2))
    (rowFormat_primrec.comp (analyticRate_primrec T))

theorem outputRate_mono (T : System A) : Monotone (outputRate T) :=
  fun _ _ h => Nat.add_le_add (Nat.add_le_add_right (analyticRate_mono T h) _)
    (rowFormat_mono (analyticRate_mono T h))

theorem outputRate_large (T : System A) (F : ℕ) : F+1 ≤ outputRate T F := by
  have := analyticRate_large T F
  unfold outputRate
  omega

private theorem pay_output (T : System A) {X : Set (RealSpace a)} (ha : a ≤ F) (hw : w ≤ 3*F+5)
    (h : Test (T.atom n) (analyticRate T F) ((D+2)^analyticRate T F) w (fun x => x ∈ X)) :
    Cost (T.atom n) a X (outputRate T F) ((D+2)^outputRate T F) := by
  let K := analyticRate T F
  have hf := analyticRate_large T F
  have hu : K+a+w ≤ outputRate T F := by unfold K outputRate rowFormat; omega
  have hv : w ≤ rowFormat K := by unfold K rowFormat; omega
  have he := prepare_degree D K (rowFormat K)
  exact h.cost.enlarge hu ((Nat.mul_le_mul (by unfold K; omega) hv).trans he)

namespace AnalyticSystem

variable {G : Set (RealSpace p)} {g : RealSpace p → RealSpace n} (h : AnalyticSystem A G g F D)
  (T : System A)

private theorem cost_base {X : Set (RealSpace a)} (hx : Cost A a X F D) :
    Cost (T.atom n) a X (analyticRate T F) ((D+2)^analyticRate T F) := by
  have := analyticRate_large T F
  exact (T.base n hx).enlarge (by omega) ((show D ≤ (D+2)^1 by simp).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

theorem budget : h.data.budget (T.atom n) n (analyticRate T F) ((D+2)^analyticRate T F) :=
  ⟨cost_base T h.domain,fun i _ => h.scalar_costs T i⟩

theorem joint_cost : Cost (T.atom n) (p+n) h.data.graph (outputRate T F) ((D+2)^outputRate T F) := by
  have hf := analyticRate_large T F
  have hn := h.arity
  exact pay_output T hn (by omega) (h.data.graph_test (h.budget T) (by omega))

theorem output_cost (s : Fin a → Fin (p+b) ⊕ Fin n) (B : Set (RealSpace a))
    (hn : p+b ≤ F) (hB : Cost A a B F D) :
    Cost (T.atom n) (p+b) (h.data.test s B) (outputRate T F) ((D+2)^outputRate T F) := by
  have hf := analyticRate_large T F
  have hk := h.arity
  have hb := cost_base (n := n) T hB
  have ht := h.data.output_test s B (h.budget T) (by omega) hb ((T.sharp n).arity _ _ _ _ hb)
  exact pay_output T hn (by omega) ht

end AnalyticSystem

/-- The named graphs and tests. No derivative or auxiliary
branch labels are added to the language. -/
inductive AnalyticGraphs (A : Assignment) : Assignment where
  | graph {p n F D : ℕ} {G : Set (RealSpace p)} {g : RealSpace p → RealSpace n}
      (h : AnalyticSystem A G g F D) : AnalyticGraphs A (p+n) h.data.graph F D
  | test {p n F D a b : ℕ} {G : Set (RealSpace p)} {g : RealSpace p → RealSpace n}
      (h : AnalyticSystem A G g F D) (s : Fin a → Fin (p+b) ⊕ Fin n) (B : Set (RealSpace a)) :
      p+b ≤ F → Cost A a B F D → AnalyticGraphs A (p+b) (h.data.test s B) F D

theorem analytic_conversion {L : Assignment} (T : System A)
    (h : ∀ n X F D, L n X F D → AnalyticGraphs A n X F D) : Conversion T (adjoin A L) (outputRate T) := by
  constructor
  · rintro n X F D (hx | hx)
    · exact (T.sharp 0).arity _ _ _ _ (T.base 0 hx)
    · cases h _ _ _ _ hx with
      | graph h => exact h.arity
      | test _ _ _ ha _ => exact ha
  · rintro n X F (hx | hx)
    · exact (T.sharp 0).zero _ _ _ (T.base 0 hx)
    · cases h _ _ _ _ hx with
      | graph h => exact h.positive.false.elim
      | test h _ _ _ _ => exact h.positive.false.elim
  · intro m X F D hx _
    have hf := outputRate_large T F
    rcases hx with hx | hx
    · exact (T.base _ hx).enlarge (by omega)
        ((show D ≤ (D+2)^1 by simp).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    cases h _ _ _ _ hx with
    | graph h =>
      have := h.arity
      exact T.retain (by omega) (h.joint_cost T)
    | test h s B ha hb =>
      have := h.arity
      exact T.retain (by omega) (h.output_cost T s B ha hb)

theorem analytic_extension {L A M : Assignment} {H : ℕ → ℕ} (h : Sharp L A H) (hp : Primrec H)
    (hm : ∀ n X F D, M n X F D → AnalyticGraphs A n X F D) : Effective (adjoin A M) := by
  obtain ⟨C,hc⟩ := scalar_step
  obtain ⟨T⟩ := exists_system (C := C) hc h hp
  exact (analytic_conversion T hm).effective (outputRate_primrec T) (outputRate_mono T)

end
end SharpLN.Triangular
