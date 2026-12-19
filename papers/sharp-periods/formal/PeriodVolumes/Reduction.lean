module

public import PeriodVolumes.Parts

@[expose] public section

/-!
# Reduction of arbitrary semialgebraic integrals to strict regions

This theorem uses an estimate only for strict polynomial
inequalities inside the unit ball. It allows arbitrarily many
Boolean operations and arbitrary alternation of quantifiers
in the description of the integrand.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes SharpLN.Delineation SharpLN.Formula

variable {k m N D F E H : ℕ}

def StrictEstimate (k m E F D : ℕ) : Prop :=
  ∀ L : Finset (RPoly (k+m)), ListBound L E →
    Psi (k+1) (graph univ (realVolume (strictRegion L))) F D

theorem StrictEstimate.boolean (h : StrictEstimate k m E F D)
    {Q : Set (RealSpace (k+m))} (hq : Signs Q E) :
    Psi (k+1) (graph univ (realVolume (boundedFamily Q)))
      (F+E*(2*(k+3))) (4^E*(D+10)) := by
  obtain ⟨s,hs,hc,hd⟩ := hq
  have hb : strictBound s F D := fun L hl => h L
    ⟨(Finset.card_le_card hl).trans hc,fun p hp => hd p (hl hp)⟩
  exact (boolean_cost hb hs).enlarge
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hc))

theorem restrict_radius {f : RealSpace (k+1) → ℝ} (h : Psi (k+2) (graph univ f) F D) :
    Psi (k+2) (graph (radii k) f) (F+1) (D+3) := by
  have he : graph (radii k) f = graph univ f ∩ {x | 0 < x (Fin.last k).castSucc} := by
    ext x; simp [graph,radii,Fin.init,and_comm]
  rw [he]
  have hm := psi_arity h
  exact (h.inter (pos_var _)).enlarge (by omega) le_rfl

theorem StrictEstimate.scaled (h : StrictEstimate (k+1) m E F D)
    (S : RealSpace k → Set (RealSpace m)) (hs : Signs (scaling S) E) :
    Psi (k+2) (graph (radii k) (boundedVolume S)) (F+E*(2*(k+4))+1) (4^E*(D+10)+3) := by
  rw [bounded_eq]
  exact restrict_radius (h.boolean hs)

def integralFormat (k E F : ℕ) := F+E*(2*(k+4))+3*k+11

def integralDegree (m E D : ℕ) := 4*(4^E*(D+10)+m)+51

variable (A : RealSpace k → Set (RealSpace m)) (w : RealSpace k → RealSpace m → ℝ)

theorem StrictEstimate.integral (h : StrictEstimate (k+1) (m+1) E F D)
    (hg : Signs (familyGraph A w) H) (he : partBudget k m H ≤ E) :
    Psi (k+1) (graph (convergence A w) (value A w)) (integralFormat k E F) (integralDegree m E D) ∧
    Psi k (convergence A w) (integralFormat k E F) (integralDegree m E D) := by
  have hs (c : ℝ) := h.scaled (part A w c) ((part_signs A w c hg).mono he)
  have hp := hs 1
  have hn := hs (-1)
  rw [part_one] at hp
  rw [part_neg_one] at hn
  have hv := (integral_cost A w (family_measurable A w hg.measurable) hp hn).1
  have hc : Psi (k+1) (graph (convergence A w) (value A w))
      (integralFormat k E F) (integralDegree m E D) :=
    hv.enlarge (by unfold integralFormat; omega) (by unfold integralDegree; omega)
  exact ⟨hc, graph_domain hc⟩

/-- The bound charges distinct lifted polynomial tests of the original
graph. The domain is recovered from the partial graph. -/
theorem StrictEstimate.quantified (q : SignFormula N (k+(m+1))) (hn : k+(m+1) ≤ N)
    (hq : ListBound q.tests H) (he : q.realize = familyGraph A w)
    (h : StrictEstimate (k+1) (m+1) (partBudget k m (2*price N H)) F D) :
    let E := partBudget k m (2*price N H)
    Psi (k+1) (graph (convergence A w) (value A w)) (integralFormat k E F) (integralDegree m E D) ∧
    Psi k (convergence A w) (integralFormat k E F) (integralDegree m E D) :=
  h.integral A w (he ▸ Signs.of_formula q hn hq) le_rfl

end SharpPeriods.Volumes
