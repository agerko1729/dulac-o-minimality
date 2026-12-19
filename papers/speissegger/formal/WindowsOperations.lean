module
public import Speissegger.COne.Slices
public import DulacOmin.Expansion
public import DulacOmin.Source

/-! # Definability of the operations in a restricted analytic expression -/

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.Windows

/-- Total inverse, including its prescribed value at zero. -/
theorem inverse_map : DefMap sourceAtoms univ (fun x : ℝ => x⁻¹) := by
  simpa only [one_div, id_eq] using Recovery.totalQuotient_definable
    (DefMap.const (1 : ℝ)) (DefMap.var (T := sourceAtoms) (X := ℝ))

/-- Exponential coordinates express the power for every nonzero input. -/
theorem power_map (q : ℝ) : DefMap sourceAtoms univ (fun x : ℝ => |x| ^ q) := by
  let p := DefMap.var (T := sourceAtoms) (X := ℝ × ℝ)
  let w := DefMap.var (T := sourceAtoms) (X := (ℝ × ℝ) × ℝ)
  have hexp := (expandsRanExp sourceAtoms).2.2.2.2.1
  have hh : Definable sourceAtoms {z : (ℝ × ℝ) × ℝ |
      (Real.exp z.2 = z.1.1 ∨ Real.exp z.2 = -z.1.1) ∧
      Real.exp (z.2 * q) = z.1.2} := by
    have hn : DefMap sourceAtoms univ (fun z : (ℝ × ℝ) × ℝ => -z.1.1) := by
      simpa only [id_eq, zero_sub] using (DefMap.const (0 : ℝ)).sub w.fst.fst
    exact ((COne.equality (w.snd.map hexp) w.fst.fst).union
      (COne.equality (w.snd.map hexp) hn)).inter
      (COne.equality ((w.snd.smul (DefMap.const q)).map hexp) w.fst.snd)
  have he : graphOn univ (fun x : ℝ => |x| ^ q) =
      {z | z.1 = 0 ∧ (0 : ℝ)^q = z.2} ∪
      {z | ∃ t, (Real.exp t = z.1 ∨ Real.exp t = -z.1) ∧ Real.exp (t*q) = z.2} := by
    ext ⟨x,y⟩
    simp only [DulacOmin.graphOn, mem_ofPred_eq, mem_univ, true_and, mem_union]
    constructor
    · intro h
      by_cases hx : x = 0
      · exact Or.inl ⟨hx,by simpa [hx] using h⟩
      have hp := abs_pos.mpr hx
      refine Or.inr ⟨Real.log |x|,?_,(Real.rpow_def_of_pos hp q).symm.trans h⟩
      rw [Real.exp_log hp]
      exact abs_choice x
    · rintro (⟨rfl,h⟩ | ⟨t,ht,h⟩)
      · simpa using h
      have hx : |x| = Real.exp t := by
        rcases ht with ht | ht
        · rw [← ht,abs_of_pos (Real.exp_pos t)]
        · rw [← abs_neg x,← ht,abs_of_pos (Real.exp_pos t)]
      rwa [hx, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
  rw [DefMap, he]
  exact ((COne.equality p.fst (DefMap.const 0)).inter
    (COne.equality (DefMap.const ((0:ℝ)^q)) p.snd)).union hh.ex

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [Fintype ι]

theorem tuple_map {f : X → ι → ℝ}
    (hf : ∀ i, DefMap sourceAtoms univ (fun x => f x i)) : DefMap sourceAtoms univ f := by
  let L (i : ι) : X × (ι → ℝ) →L[ℝ] X × ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))
  have he : graphOn univ f = ⋂ i, L i ⁻¹' graphOn univ (fun x => f x i) := by
    ext z
    simp only [mem_iInter, mem_preimage, DulacOmin.graphOn, mem_ofPred_eq, mem_univ, true_and]
    exact funext_iff
  rw [DefMap, he]
  exact Definable.finite_iInter fun i => (hf i).graph.pull (L i)

theorem cube (a : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Definable sourceAtoms (Metric.closedBall a r) := by
  have he : Metric.closedBall a r =
      ⋂ i, {x : ι → ℝ | -r ≤ x i - a i ∧ x i - a i ≤ r} := by
    ext x
    simp only [Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq, abs_le,
      mem_iInter, mem_ofPred_eq]
  rw [he]
  apply Definable.finite_iInter
  intro i
  have h : DefMap sourceAtoms univ (fun x : ι → ℝ => x i - a i) :=
    (DefMap.linear (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).sub (DefMap.const (a i))
  simpa only [compl_ofPred, not_lt, ← ofPred_and] using
    (h.less (DefMap.const (-r))).compl.inter ((DefMap.const r).less h).compl

end Speissegger.Windows
