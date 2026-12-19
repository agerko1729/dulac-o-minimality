module

public import PeriodGeometry.UniformCost

@[expose] public section

/-!
# Primitive recursion of the charges

Both charges are primitive recursive as functions of the
common scale. Obtaining a scale from integer polynomial
input requires an additional height estimate.
-/

noncomputable section

set_option autoImplicit false

open SharpLN SharpPeriods.Boxes SharpPeriods.Horizontal

namespace SharpPeriods.AlgebraicChart.Family

open Affine.Model

private theorem factorial_rec : Primrec Nat.factorial := by
  have hs : Primrec₂ (fun i a : ℕ => (i+1)*a) :=
    Primrec.nat_mul.comp₂ (Primrec.succ.comp₂ .left) .right
  apply (Primrec.nat_rec₁ 1 hs).of_eq
  intro x
  induction x with
  | zero => rfl
  | succ i ih => simp only [Nat.factorial_succ,ih]

variable {f g : ℕ → ℕ}

private theorem plus_rec (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x+g x) :=
  Primrec.nat_add.comp hf hg

private theorem times_rec (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x*g x) :=
  Primrec.nat_mul.comp hf hg

private theorem pow_rec (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => f x^g x) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp hf hg

private theorem max_rec (hf : Primrec f) (hg : Primrec g) : Primrec (fun x => max (f x) (g x)) :=
  Primrec.nat_max.comp hf hg

private theorem var_rec : Primrec (fun x : ℕ => x) := Primrec.id

local macro "primitive_cost" : tactic =>
  `(tactic| with_reducible repeat' first
    | assumption
    | exact var_rec
    | exact Primrec.const _
    | apply plus_rec
    | apply times_rec
    | apply pow_rec
    | apply max_rec)

private theorem prod_rec (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => Size.product (f x) (g x)) := by
  unfold Size.product
  primitive_cost

private theorem diff_rec (hf : Primrec f) : Primrec (fun x => Size.diff (f x)) :=
  plus_rec hf (times_rec hf hf)

private theorem rule_rec : Primrec (fun x => ruleCap x x x) := by
  have h : Primrec (fun x : ℕ => x+x) := plus_rec .id .id
  have h' := plus_rec h (Primrec.const 1)
  have he : Primrec (fun x : ℕ => Size.diff x) := diff_rec .id
  have hj : Primrec (fun x : ℕ => Selector.jacCap (x+x) x) := by
    unfold Selector.jacCap Size.minorCap Size.power
    have hf := factorial_rec.comp h
    primitive_cost
  have hb : Primrec (fun x : ℕ => Selector.firstCap (x+x) x) :=
    prod_rec (.const _) (times_rec h' (prod_rec hj he))
  have hd : Primrec (fun x : ℕ => Selector.lastCap (x+x) x) :=
    prod_rec (.const _) (times_rec h' (prod_rec (diff_rec hj) hb))
  have hc : Primrec (fun x : ℕ => Selector.cap (x+x) x) := plus_rec hb hd
  have ha : Primrec (fun x : ℕ => Chain.alongCap (x+x+1) (Selector.cap (x+x) x) x) :=
    times_rec (plus_rec h' (.const _)) (prod_rec hc he)
  exact plus_rec (plus_rec hc (prod_rec (.const _) ha))
    (prod_rec (.const _) (plus_rec ha (prod_rec (.const _) ha)))

private theorem length_rec : Primrec (fun x => length x x x) := by
  unfold length
  primitive_cost

private theorem coeff_rec : Primrec (fun x => Affine.Model.degreeCap x x x) :=
  prod_rec (.const _) rule_rec

private theorem norm_rec : Primrec (fun x => normCap x x x x) :=
  plus_rec .id (times_rec length_rec coeff_rec)

private theorem relation_rec : Primrec (fun x => relationCap x x x x x x x) := by
  unfold relationCap
  apply Delineation.price_primrec.comp
  · unfold Incidence.ambient
    primitive_cost
  · unfold incidenceCap
    primitive_cost

set_option maxHeartbeats 500000 in
private theorem format_rec : Primrec patchFormat := by
  have h₁ := length_rec
  have h₂ := coeff_rec
  have h₃ := norm_rec
  unfold patchFormat Presentation.format SectorTests.horizontalFormat SectorTests.format
    polarLevel polarLength Rectified.weight LogSolution.shift
  dsimp only
  primitive_cost

private theorem degree_rec : Primrec patchDegree := by
  have h₁ := norm_rec
  have h₂ := relation_rec
  unfold patchDegree Presentation.degree SectorTests.branchDegree SectorTests.horizontalDegree
    LogSolution.order LogSolution.shift cadExponent
  primitive_cost

theorem format_primrec : Primrec formatCap := by
  have h := format_rec
  unfold formatCap
  primitive_cost

theorem degree_primrec : Primrec degreeCap := by
  have h := degree_rec
  unfold degreeCap countCap Part.countCap Mesh.count cadExponent
  primitive_cost

end SharpPeriods.AlgebraicChart.Family