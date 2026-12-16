module

public import DulacOmin.Expansion
public import DulacOmin.Interpretation
public import Wilkie.UnaryNearZeroInterval

@[expose] public section

/-!
# Finite compositions and the fixed-point dichotomy

Use relations so that inverse passages require no choice of a total
inverse function. An analytic holonomy is used on a relatively compact
representative of its germ. The input coordinate points into the
one-sided section, with limiting point 0.
-/

noncomputable section
open Set Hilbert16.Interior.Bridge

namespace DulacOmin

inductive PassageWord (T : Set Atom) : Set (ℝ × ℝ) → Prop
  | basic {R} : Definable T R → PassageWord T R
  | analytic {I f} : Definable T I → IsCompact (closure I) →
      AnalyticOnNhd ℝ f (closure I) → PassageWord T (graphOn I f)
  | inverse {R} : PassageWord T R → PassageWord T {z | (z.2,z.1) ∈ R}
  | restrict {R I} : PassageWord T R → Definable T I →
      PassageWord T {z | z.1 ∈ I ∧ z ∈ R}
  | compose {R S} : PassageWord T R → PassageWord T S →
      PassageWord T {z | ∃ y, (z.1,y) ∈ R ∧ (y,z.2) ∈ S}

variable {T : Set Atom}

theorem PassageWord.definable {R : Set (ℝ × ℝ)} (h : PassageWord T R) : Definable T R := by
  induction h with
  | basic h => exact h
  | analytic hI hK hf =>
    obtain ⟨U, _, hU, _, hg⟩ := compact_analytic_graph (T := T) hK hf
    exact DefMap.restrict hg hI (subset_closure.trans hU)
  | inverse _ ih =>
    let v := DefMap.var (T := T) (X := ℝ × ℝ)
    exact (v.snd.pair v.fst).test ih
  | restrict _ hI ih => exact (hI.pull (ContinuousLinearMap.fst ℝ ℝ ℝ)).inter ih
  | compose _ _ ir is' =>
    let v := DefMap.var (T := T) (X := (ℝ × ℝ) × ℝ)
    exact (((v.fst.fst.pair v.snd).test ir).inter ((v.snd.pair v.fst.snd).test is')).ex

theorem fixed_point_dichotomy (hm : OMinimal T) {R : Set (ℝ × ℝ)} (h : PassageWord T R) :
    ∃ δ : ℝ, 0 < δ ∧
      ((∀ t ∈ Ioo 0 δ, (t,t) ∈ R) ∨ (∀ t ∈ Ioo 0 δ, (t,t) ∉ R)) := by
  let v := DefMap.var (T := T) (X := ℝ)
  let S := Ioi 0 ∩ {t : ℝ | (t,t) ∈ R}
  have hs : Definable T S := Definable.positive.inter ((v.pair v).test h.definable)
  by_cases hc : (0 : ℝ) ∈ closure S
  · obtain ⟨δ,hd,hsub⟩ := (hm S hs).exists_Ioo_zero_subset inter_subset_left hc
    exact ⟨δ, hd, .inl (fun _ ht => (hsub ht).2)⟩
  obtain ⟨δ,hd,hsub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 hc
  refine ⟨δ,hd,.inr (fun t ht hR => hsub ?_ (subset_closure ⟨ht.1,hR⟩))⟩
  simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2

theorem polycycle (hm : OMinimal T) {ε : ℝ} (he : 0 < ε) {f : ℝ → ℝ}
    (h : PassageWord T (graphOn (Ioo 0 ε) f)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ((∀ t ∈ Ioo 0 δ, f t = t) ∨ (∀ t ∈ Ioo 0 δ, f t ≠ t)) := by
  obtain ⟨δ,hd,hfix⟩ := fixed_point_dichotomy hm h
  refine ⟨min δ ε,lt_min hd he,min_le_right _ _,?_⟩
  rcases hfix with hh | hh
  · exact .inl fun t ht => (hh t ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩).2
  · exact .inr fun t ht hf => hh t ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
      ⟨⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩,hf⟩

end DulacOmin
