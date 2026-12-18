module

public import SharpLN.OrdinarySample
public import SharpLN.OrdinaryCutoff
public import SharpLN.ChartBounds

@[expose] public section

/-!
# Reduction of Theorem 3.1 to semialgebraic estimates

The support budget can be supplied by a tangency partition
or a uniform bound on the trajectory tests. Given that budget,
the remaining inputs concern projected semialgebraic pieces
and the factored fibers of Section 2.
-/

namespace SharpLN.Ordinary

open Annular AnnularRecursion FiberDescent

noncomputable section

set_option autoImplicit false

/-- One budget for all graphs of each bounded format. -/
def SupportBound (D : ℕ → ℕ) : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (a : I → ℝ) (B : ℕ) (H : LocalGraph I J a B), ∃ K, H.Supported (tolerance B) K (D B)

theorem uniform_support_of_tangency {U : ℕ → ℕ} (hu : Primrec U) (hU : TangencyBound U) :
    ∃ D, Primrec D ∧ SupportBound D :=
  ⟨_,supportDegree_primrec hu, fun _ _ _ _ _ _ _ _ H => H.supported_of_tangency _ hU⟩

theorem uniform_support_of_jets {U : ℕ → ℕ} (hu : Primrec U) (hU : JetBound U) :
    ∃ D, Primrec D ∧ SupportBound D := by
  refine ⟨fun B => cutoffDegree B (U (6*B+1)), ?_, fun _ _ _ _ _ _ _ _ H => H.supported_of_jets _ hU⟩
  exact cutoffDegree_primrec.comp .id (hu.comp (Primrec.succ.comp (Primrec.nat_mul.comp (.const _) .id)))

theorem local_of_ambient {D e : ℕ → ℕ} (hD : SupportBound D) (he : AmbientBound e) :
    LocalBound (fun B => cost B (D B) * e B) (fun B => inverseScale B (tolerance B)) := by
  intro I J _ _ _ _ a B H d Q S hq hs
  obtain ⟨K,hK⟩ := hD I J a B H
  refine H.sample_bound hK Q he hq S ?_
  intro x hx
  obtain ⟨hb,hz,hr⟩ := hs x hx
  have hpos := boxSize_pos H.size (tolerance B)
  change dist x a ≤ boxSize B (tolerance B) / 40 at hb
  exact ⟨Metric.mem_ball.mpr (by linarith),hz,hr⟩

theorem ordinary_of_ambient {D e : ℕ → ℕ} (hD : Primrec D) (support : SupportBound D)
    (he : Primrec e) (h : AmbientBound e) : ∃ E, Primrec E ∧ OrdinaryEstimate E := by
  let A := fun B => cost B (D B) * e B
  let R := fun B => inverseScale B (tolerance B)
  have ha : Primrec A := Primrec.nat_mul.comp (cost_primrec.comp .id hD) he
  have hr : Primrec R := inverseScale_primrec.comp .id tolerance_primrec
  exact ⟨localExponent A R,localExponent_primrec ha hr,
    fun _ _ _ _ hN => regular_counts_of_local (local_of_ambient support h) hN⟩

theorem ordinary_of_pieces {D p : ℕ → ℕ} (hd : Primrec D) (support : SupportBound D)
    (hp : Primrec p) (pieces : ProjectionBound p) (fibers : FactoredFiberBound) :
    ∃ E, Primrec E ∧ OrdinaryEstimate E := by
  obtain ⟨e,he,h⟩ := ambient_of_pieces hp pieces fibers
  exact ordinary_of_ambient hd support he h

theorem ordinary_of_jets {U p : ℕ → ℕ} (hu : Primrec U) (jets : JetBound U)
    (hp : Primrec p) (pieces : ProjectionBound p) (fibers : FactoredFiberBound) :
    ∃ E, Primrec E ∧ OrdinaryEstimate E := by
  obtain ⟨D,hd,hD⟩ := uniform_support_of_jets hu jets
  exact ordinary_of_pieces hd hD hp pieces fibers

theorem ordinary_of_tangency {U p : ℕ → ℕ} (hu : Primrec U) (cover : TangencyBound U)
    (hp : Primrec p) (pieces : ProjectionBound p) (fibers : FactoredFiberBound) :
    ∃ E, Primrec E ∧ OrdinaryEstimate E := by
  obtain ⟨D,hd,hD⟩ := uniform_support_of_tangency hu cover
  exact ordinary_of_pieces hd hD hp pieces fibers

end
end SharpLN.Ordinary
