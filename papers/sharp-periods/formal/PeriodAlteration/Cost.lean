module

public import PeriodAlteration.Effective

@[expose] public section

/-!
# Numerical bounds for affine and projective alterations
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A bounded projective atlas of the whole principal open
-/

section EffectiveAtlas

open AlgebraicChart Bounds

namespace Projective

variable {n D : ℕ} {P : Boxes.CPoly n}

theorem Window.map_size (W : Window P) {H : ℕ} (h : W.B.A.Small H) (j : Fin n) :
    Size (W.map j).num H ∧ Size (W.map j).den H := by
  have ho : Size (1 : Boxes.CPoly (n+W.a)) H := Size.one.mono h.pos
  constructor
  · change Size (if W.i = some j then 1 else _) H
    split <;> first | exact ho | exact h.output _
  change Size W.b H
  unfold Window.b
  split <;> first | exact ho | exact h.output _

structure Atlas.Small (A : Atlas P) (D : ℕ) : Prop where
  count : A.count ≤ atlasRate n D
  window : ∀ j, (A.W j).B.A.Small (atlasRate n D)
  order : ∀ j, degree (A.W j).B.A.e ≤ bound n (D+1)
  power : ∀ j, (A.W j).p.k = P.totalDegree
  maximal : ∀ j, (A.W j).B.A.Maximal

theorem effective_atlas (hP : P ≠ 0) (hd : P.totalDegree ≤ D) : ∃ A : Atlas P, A.Small D := by
  classical
  let S i := standard i hP
  have hh i := effective_compact (S i).mark.nonzero
    ((marked_degree i hP).trans (Nat.succ_le_succ hd)) (isCompact_closedBall (0 : Space n) 1)
  choose r B hr hb hcov using hh
  let J := Σ i : Option (Fin n), Fin (r i)
  let e := Fintype.equivFin J
  let W (j : J) : Window P := ⟨j.1,S j.1,B j.1 j.2⟩
  have hi (j : J) := hb j.1 j.2
  have hn : Fintype.card J ≤ atlasRate n D := by
    simp only [J,Fintype.card_sigma,Fintype.card_fin]
    calc
      _ ≤ ∑ _ : Option (Fin n), chartRate n (D+1) := Finset.sum_le_sum fun i _ => hr i
      _ = (n+1)*chartRate n (D+1) := by simp
      _ ≤ _ := Nat.le_add_right ..
  have hs : chartRate n (D+1) ≤ atlasRate n D :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (Nat.le_add_right ..)
  refine ⟨⟨Fintype.card J,fun i => W (e.symm i),fun x hx => ?_⟩,
    hn,fun j => (hi (e.symm j)).1.mono hs,fun j => (hi (e.symm j)).2.1,
    fun _ => rfl,fun j => (hi (e.symm j)).2.2⟩
  obtain ⟨i,hi,hi'⟩ := choose_chart x
  have hn := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hi)
  obtain ⟨l,p,hp,heval⟩ := hcov i (change i x) (by simpa using hi')
  let j : J := ⟨i,l⟩
  refine ⟨e j,?_⟩
  simp only [Equiv.symm_apply_apply]
  have hy : (W j).y p = change i x := heval
  have ht : (W j).target p = x := by rw [Window.target_eq,hy]; exact change_change i x hn
  refine ⟨p,⟨hp,((W j).good_iff ((B i l).part hp)).mpr ?_⟩,ht⟩
  rw [hy,ht]
  exact ⟨by change den i (change i x) ≠ 0; simp [hn],hx⟩

end Projective

end EffectiveAtlas

/-!
## Primitive recursive upper bounds for chart complexity
-/

section PRcharts

namespace Bounds

open Circuit

variable {α : Type} [Primcodable α] {a b : α → ℕ}

private theorem plus (p : Primrec a) (q : Primrec b) : Primrec (fun x => a x+b x) :=
  Primrec.nat_add.comp p q

private theorem times (p : Primrec a) (q : Primrec b) : Primrec (fun x => a x*b x) :=
  Primrec.nat_mul.comp p q

private theorem power (p : Primrec a) (q : Primrec b) : Primrec (fun x => a x^b x) :=
  pow_pr.comp p q

theorem midCost_pr : Primrec midCost :=
  plus (plus (plus (plus (.const 2) (times .id (plus .id (.const 2)))) (.const 1)) .id) (.const 1)

theorem splitCost_pr : Primrec splitCost :=
  plus (times (.const 2) .id) (.const 3)

theorem lowCost_pr : Primrec₂ lowCost :=
  times (power (.const 3) (times .fst .fst)) (plus (plus (plus .fst (.const 1)) .snd)
    (midCost_pr.comp .fst))

theorem scaleCost_pr : Primrec₂ scaleCost :=
  times .fst (plus (lowCost_pr.comp .fst .snd) (.const 2))

theorem restoreCost_pr : Primrec₂ restoreCost :=
  times .fst (plus (plus (plus (plus (plus (plus .fst (.const 1)) .snd) (.const 1)) (plus (plus (plus
    (plus .fst (.const 1)) (plus .fst .fst)) .snd) (.const 1))) (.const 1)) (.const 2))

theorem paired_pr : Primrec₂ paired :=
  plus (plus (plus .fst (.const 1)) .snd) (plus (plus .fst (.const 1)) .snd)

theorem advance_pr : Primrec₂ advance :=
  plus (plus (plus .snd (plus (scaleCost_pr.comp .fst .snd) (splitCost_pr.comp .fst))) (plus (plus .fst
    (.const 1)) (times .fst (plus .snd (.const 3))))) (plus (plus .fst (.const 1))
    (restoreCost_pr.comp .fst (paired_pr.comp .fst .snd)))

theorem rootCost_pr {N h j : α → ℕ} (hN : Primrec N) (hh : Primrec h) (hj : Primrec j) :
    Primrec (fun x => rootCost (N x) (h x) (j x)) :=
  Primrec.nat_iterate (plus (times (.const 2) hj) (.const 1)) hh
    (advance_pr.comp₂ (hN.comp₂ .left) .right)

theorem blowCost_pr : Primrec₂ blowCost :=
  times (power (.const 16) (plus .fst (.const 1))) (plus .snd (.const 2))

theorem monicCost_pr : Primrec monicCost :=
  plus (plus (plus (plus .id .id) (.const 1)) (power (plus .id (.const 1)) .id)) (.const 1)

theorem fiberCost_pr : Primrec₂ fiberCost :=
  plus (blowCost_pr.comp .fst (rootCost_pr .fst (plus .snd (monicCost_pr.comp .fst)) .fst)) (plus
    (plus .fst (.const 1)) .snd)

theorem newCost_pr : Primrec newCost :=
  plus (plus .id (.const 1)) (times .id (power (plus .id (.const 1)) .id))

theorem capacity_pr : Primrec₂ capacity :=
  plus (plus (plus .fst (depth_pr.comp .fst .snd)) (common_pr.comp (depth_pr.comp .fst .snd))) (times
    (bound_pr.comp .fst .snd) (common_pr.comp (depth_pr.comp .fst .snd)))

theorem paletteCost_pr : Primrec₂ paletteCost :=
  plus (plus (.const 3) (plus .fst (.const 1))) (times .snd (newCost_pr.comp .fst))

theorem liftCost_pr : Primrec₂ liftCost :=
  Primrec.nat_iterate .snd (.const 0)
    (Primrec.nat_add.comp₂ (fiberCost_pr.comp₂ (Primrec.fst.comp₂ .left) .right) (.const 2))

theorem slots_pr : Primrec₂ slots :=
  plus (plus (plus (liftCost_pr.comp (capacity_pr.comp .fst .snd) .fst) (times (power (.const 3)
    (bound_pr.comp .fst .snd)) (plus (liftCost_pr.comp (capacity_pr.comp .fst .snd) .fst) (plus (plus
    (plus .snd .fst) (.const 1)) (power (plus .snd (.const 1)) .fst))))) (.const 3)) (.const 1)

theorem paletteBound_pr : Primrec₂ paletteBound :=
  plus (plus (paletteCost_pr.comp (capacity_pr.comp .fst .snd) .fst) (power (plus .snd
    (.const 1)) .fst)) (.const 4)

theorem update_pr : Primrec update :=
  plus (plus (plus (plus .id .id) (times .id .id)) (times .id .id)) (.const 1)

theorem menuCost_pr : Primrec₂ menuCost :=
  Primrec.nat_iterate .snd .fst (update_pr.comp₂ .right)

theorem nameBound_pr {n k d M : α → ℕ} (hn : Primrec n) (hk : Primrec k) (hd : Primrec d) (hM : Primrec M) :
    Primrec (fun x => nameBound (n x) (k x) (d x) (M x)) :=
  times (times (plus hk (.const 1)) (power (plus hM (.const 1)) (plus (plus (plus hn hk) hn)
    (.const 1)))) (power (plus hd (.const 1)) hn)

theorem size_pr : Primrec₂ size :=
  menuCost_pr.comp (plus (plus (plus (paletteBound_pr.comp .fst .snd) .fst) (slots_pr.comp .fst .snd))
    (.const 1)) (slots_pr.comp .fst .snd)

theorem chartRate_pr : Primrec₂ chartRate :=
  plus (plus (plus (plus (plus (.const 1) .fst) (slots_pr.comp .fst .snd)) (bound_pr.comp .fst .snd))
    (size_pr.comp .fst .snd)) (nameBound_pr .fst (slots_pr.comp .fst .snd) (bound_pr.comp .fst .snd)
    (size_pr.comp .fst .snd))

theorem atlasRate_pr : Primrec₂ atlasRate :=
  plus (times (plus .fst (.const 1)) (chartRate_pr.comp .fst (plus .snd (.const 1)))) .snd

end Bounds

end PRcharts

/-!
## Numerical bounds for affine and projective alterations
-/

section CostClaims

open Bounds

structure CostClaims : Prop where
  affineRate : Primrec₂ chartRate
  projectiveRate : Primrec₂ atlasRate
  orderRate : Primrec₂ bound
  affine : ∀ (n D : ℕ) (P : Boxes.CPoly n), P ≠ 0 → P.totalDegree ≤ D →
    ∃ s : Finset (Chart (pol P)), s.card ≤ chartRate n D ∧
      (∀ A ∈ s, A.Small (chartRate n D) ∧ degree A.e ≤ bound n D ∧ A.Maximal) ∧ CompactLifting s
  projective : ∀ (n D : ℕ) (P : Boxes.CPoly n), P ≠ 0 → P.totalDegree ≤ D →
    ∃ A : Projective.Atlas P, A.Small D

theorem cost_verified : CostClaims :=
  ⟨chartRate_pr,atlasRate_pr,bound_pr,fun _ _ _ hp hd => effective_lifting hp hd,
    fun _ _ _ hp hd => Projective.effective_atlas hp hd⟩

end CostClaims

end
end SharpPeriods.Alteration
