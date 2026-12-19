module

public import PeriodGeometry.Incidence
public import PeriodGeometry.Mesh

@[expose] public section

/-!
# Common scale on compact parts

A scale controls the dimension, the ambient box, the chart
rules and the inverse Lebesgue number. Finite selection gives
such a scale. Any supplied scale gives the grid bound.
-/

noncomputable section

set_option autoImplicit false

open Set Metric SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal

namespace SharpPeriods.AlgebraicChart

variable {k j r d b t J L K : ℕ} {B : Ordinary j r} {I : Input k j d b}

namespace Part

variable (P : Part B b)

structure Scale (J : ℕ) : Prop where
  positive : 0 < J
  dim : P.n ≤ J
  aux : P.a ≤ J
  rows : P.l ≤ J
  box : ∀ x ∈ P.compact, ∀ i, ‖x i‖ ≤ J
  window : ∀ x ∈ P.compact, ∃ D : P.chart.Disc, P.model.Profile D J ∧
    ball x (1/(J : ℝ)) ∩ P.compact ⊆ D.inner

theorem Scale.mono {P : Part B b} (h : P.Scale J) (he : J ≤ L) : P.Scale L := by
  refine ⟨h.positive.trans_le he,h.dim.trans he,h.aux.trans he,h.rows.trans he,
    fun x hx i => (h.box x hx i).trans (Nat.cast_le.mpr he),fun x hx => ?_⟩
  obtain ⟨D,hD,hd⟩ := h.window x hx
  have hr : 1/(L : ℝ) ≤ 1/(J : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr h.positive) (Nat.cast_le.mpr he)
  exact ⟨D,hD.mono he,fun y hy => hd ⟨ball_subset_ball hr hy.1,hy.2⟩⟩

theorem scale_exists : ∃ J, P.Scale J := by
  obtain ⟨K,⟨S⟩⟩ := P.exists_selection
  let c := fun i : {D // D ∈ S.discs} => i.val.inner
  have hi : P.compact ⊆ ⋃ i, c i := by
    intro x hx
    obtain ⟨D,hD,h⟩ := mem_iUnion₂.mp (S.cover hx)
    exact mem_iUnion.mpr ⟨⟨D,hD⟩,h⟩
  obtain ⟨δ,hδ,hh⟩ := lebesgue_number_lemma_of_metric P.isCompact (fun i => i.val.inner_open) hi
  obtain ⟨N,hn⟩ := exists_nat_gt (1/δ)
  obtain ⟨M,_,hm⟩ := compact_bound P.isCompact (fun i : Fin (P.n+P.a) => (continuous_apply i).continuousOn)
  let J := P.n+P.a+P.l+K+N+⌈M⌉₊+1
  have hj : 0 < J := by unfold J; omega
  have hr : 1/(J : ℝ) ≤ δ := by
    have hnj : (N : ℝ) ≤ J := Nat.cast_le.mpr (by unfold J; omega)
    have he := (div_lt_iff₀ hδ).mp (hn.trans_le hnj)
    rw [div_le_iff₀ (Nat.cast_pos.mpr hj),mul_comm]
    exact he.le
  refine ⟨J,hj,by unfold J; omega,by unfold J; omega,by unfold J; omega,?_,?_⟩
  · exact fun x hx i => (hm _ hx i).trans ((Nat.le_ceil M).trans (Nat.cast_le.mpr (by unfold J; omega)))
  · intro x hx
    obtain ⟨i,hi⟩ := hh _ hx
    exact ⟨i.val,(S.bounds _ i.property).mono (by unfold J; omega),
      fun _ hy => hi (ball_subset_ball hr hy.1)⟩

def countCap (J : ℕ) := Mesh.count (J+J) J J

theorem selection_bound (h : P.Scale J) : ∃ S : P.Selection J, S.discs.card ≤ countCap J := by
  obtain ⟨s,hs,hb,hc⟩ := Mesh.choose_cover (fun D => P.model.Profile D J) Affine.Disc.inner
    P.compact h.box h.positive h.window
  refine ⟨⟨s,hc,hb⟩,hs.trans ?_⟩
  unfold countCap Mesh.count
  exact Nat.pow_le_pow_right (by positivity) (by have := h.dim; have := h.aux; omega)

end Part

namespace Family

variable (A : Family B I t)

structure Scale (J : ℕ) : Prop where
  ambient : k ≤ J
  base : j ≤ J
  rank : r ≤ J
  signs : d ≤ J
  degrees : b ≤ J
  parts : t ≤ J
  scales : ∀ i, (A.part i).Scale J

theorem scale_exists (h : ℕ) : ∃ J, h ≤ J ∧ A.Scale J := by
  choose L hl using fun i => (A.part i).scale_exists
  let J := h+k+j+r+d+b+t+Finset.univ.sup L
  refine ⟨J,by unfold J; omega,by unfold J; omega,by unfold J; omega,
    by unfold J; omega,by unfold J; omega,by unfold J; omega,by unfold J; omega,?_⟩
  exact fun i => (hl i).mono ((Finset.le_sup (f := L) (Finset.mem_univ i)).trans (Nat.le_add_left ..))

def countCap (J : ℕ) := J * Part.countCap J

theorem select_bound (h : A.Scale J) : ∃ S : A.Select J, S.count ≤ countCap J := by
  choose S hs using fun i => (A.part i).selection_bound (h.scales i)
  refine ⟨S,?_⟩
  have hh : ∑ i, (S i).discs.card ≤ t * Part.countCap J := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  simp only [Select.count,Select.Label,Fintype.card_sigma,Fintype.card_coe]
  exact hh.trans (Nat.mul_le_mul_right _ h.parts)

end Family

end SharpPeriods.AlgebraicChart