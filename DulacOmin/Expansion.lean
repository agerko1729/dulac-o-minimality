module

public import DulacOmin.EndpointsCompact
public import DulacOmin.FamiliesDefinable

@[expose] public section

/-! # Inclusion of the ordered real field, restricted analytic functions and exp -/

noncomputable section
open Set Hilbert16.Interior.Bridge

namespace DulacOmin

variable {T : Set Atom}

def ExpandsRanExp (T : Set Atom) : Prop :=
  Definable T {z : ℝ × ℝ | z.1 < z.2} ∧
  DefMap T univ (fun z : ℝ × ℝ => z.1 + z.2) ∧
  DefMap T univ (fun z : ℝ × ℝ => z.1 * z.2) ∧
  (∀ a : ℝ, Definable T ({a} : Set ℝ)) ∧
  DefMap T univ Real.exp ∧
  ∀ (n : ℕ) (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ),
    AnalyticOnNhd ℝ f (Icc a b) → DefMap T univ ((Icc a b).indicator f)

theorem Definable.box {n : ℕ} (a b : Fin n → ℝ) : Definable T (Icc a b) := by
  have hi (i : Fin n) : Definable T {x : Fin n → ℝ | a i ≤ x i ∧ x i ≤ b i} := by
    have k : DefMap T univ (fun x : Fin n → ℝ => x i) :=
      DefMap.linear (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
    simpa only [compl_ofPred, not_lt, ← ofPred_and] using
      (k.less (DefMap.const (a i))).compl.inter ((DefMap.const (b i)).less k).compl
  have he : Icc a b = ⋂ i, {x : Fin n → ℝ | a i ≤ x i ∧ x i ≤ b i} := by
    ext x
    simp only [mem_Icc, mem_iInter, mem_ofPred_eq, forall_and]
    rfl
  rw [he]
  exact Definable.finite_iInter hi

/-- The total graph includes the prescribed zero value off the compact domain. -/
theorem restricted_analytic {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K : Set X} {f : X → Y} (hK : IsCompact K) (hd : Definable T K)
    (hf : AnalyticOnNhd ℝ f K) : DefMap T univ (K.indicator f) := by
  obtain ⟨U, _, hU, _, hg⟩ := compact_analytic_graph (T := T) hK hf
  have he : graphOn univ (K.indicator f) = graphOn K f ∪ graphOn Kᶜ (fun _ => (0 : Y)) := by
    ext z
    by_cases h : z.1 ∈ K <;> simp [graphOn, h]
  rw [DefMap, he]
  exact (DefMap.restrict hg hd hU).graph.union
    ((DefMap.const (0 : Y)).restrict hd.compl (subset_univ _)).graph

theorem expandsRanExp (T : Set Atom) : ExpandsRanExp T := by
  let v := DefMap.var (T := T) (X := ℝ × ℝ)
  refine ⟨v.fst.less v.snd, v.fst.add v.snd, v.fst.smul v.snd, ?_,
    Definable.graph (fun _ _ => analyticAt_id.rexp') (Code.atom Allowed.exp),
    fun n a b f hf => restricted_analytic isCompact_Icc (Definable.box a b) hf⟩
  intro a
  simpa using (DefMap.const (T := T) (X := ℝ) a).image

end DulacOmin
