module

public import SharpPfaffian.Smooth.Motion
public import SharpPfaffian.Smooth.RegularTests

@[expose] public section

/-!
# Cost of the mobility predicates

One common parameter velocity and one vector per row suffice.
Neither the number of components nor the cost of a base cell is
used to bound the format.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set SmoothSA Contact


namespace Smooth

variable {m k F D : ℕ} {A : Assignment} {S : Set (RealSpace m)} {σ : Type}
variable (e : Fin k ↪ Fin m) (hS : Test A F D 2 (fun z => z ∈ S))

private theorem dot_eq (p u : Fin k → σ) (i : σ) :
    Test A F D 2 (fun z => dot (z ∘ p) (z ∘ u) = z i) := by
  simp only [dot_apply]
  have hp : BExpr 2 (fun z => ∑ j, z (p j) * z (u j)) :=
    BExpr.sum fun j => (BExpr.var (p j)).mul (BExpr.var (u j))
  exact Test.equal hp ((BExpr.var i).mono (by decide))

include hS in
private theorem velocity_row (x : Fin m → σ) (u : Fin k → σ) (y : σ) (i : Fin m) :
    Test A F D (3*weight m + 2 + k) (fun z =>
      ∃ p, coefficient S e i (z ∘ x) p ∧ dot p (z ∘ u) = z y) := by
  apply Test.existsVec
  let X : Fin m → σ ⊕ Fin k := Sum.inl ∘ x
  exact (coefficient_test e hS i X Sum.inr).both (dot_eq Sum.inr (Sum.inl ∘ u) (.inl y))

include hS in
theorem velocity_test (x v : Fin m → σ) :
    Test A F D (sheetWeight m) (fun z => velocity S e (z ∘ x) (z ∘ v)) := by
  have hk := arity_index e
  refine Test.mono (u := Fintype.card (Fin m)*(3*weight m+2+k)+k) ?_ ?_
  · unfold velocity
    apply Test.existsVec
    let X : Fin m → σ ⊕ Fin k := Sum.inl ∘ x
    exact Test.all (fun i => velocity_row e hS X Sum.inr (.inl (v i)) i)
  · rw [Fintype.card_fin]
    unfold sheetWeight weight
    nlinarith [Nat.mul_le_mul_left m hk]

variable {K : Rows m}

private theorem kernel_test (hr : ∀ i, Test A F D 2 (fun z => z ∈ K i))
    (x v : Fin m → σ) (i : Fin m) :
    Test A F D 2 (fun z => join (z ∘ x, z ∘ v) ∈ K i) := by
  apply ((hr i).rename (Fin.append x v)).congr
  intro z
  have he : z ∘ Fin.append x v = join (z ∘ x, z ∘ v) := by
    refine funext (Fin.addCases (fun j => ?_) (fun j => ?_)) <;>
      simp only [join, Function.comp_apply, Fin.append_left, Fin.append_right]
  rw [he]

private theorem gated {u : ℕ} {p : (σ → ℝ) → Prop} (h : Test A F D u p) (q : Prop) :
    Test A F D u (fun z => q → p z) := by
  simpa only [zero_add] using (Test.const q).implies h

include hS in
theorem motion_test (hr : ∀ i, Test A F D 2 (fun z => z ∈ K i))
    (b : Flag m) : Test A F D (2*sheetWeight m) (motion S e K b) := by
  let X : Fin m → Fin m ⊕ Fin m := Sum.inl
  let V : Fin m → Fin m ⊕ Fin m := Sum.inr
  have hz i : Test A F D 1 (fun z => z (V i) = 0) :=
    Test.equal (BExpr.var (V i)) (BExpr.const 0)
  have hp := Test.all fun i : Fin m => gated (kernel_test hr X V i) (i.val < b.1.val)
  have hq := Test.all fun i : Fin m => gated (hz i) (i ∈ b.2.1)
  have ht := (velocity_test e hS X V).both (hp.both (hq.both (hz b.2.2).neg))
  have hh : Test A F D (sheetWeight m + (Fintype.card (Fin m)*2 + (Fintype.card (Fin m)*1+1))+m)
      (motion S e K b) := by
    unfold motion
    apply Test.existsVec
    exact ht
  exact hh.mono (by rw [Fintype.card_fin]; unfold sheetWeight; nlinarith)

def flagCount (m : ℕ) := (m+1)*(2^m*m)
def colorWeight (m : ℕ) := flagCount m * (2*sheetWeight m)

theorem flag_card (m : ℕ) : Fintype.card (Flag m) = flagCount m := by
  simp [Flag, CoordinateRanks.Label, flagCount]

include hS in
theorem color_test (hr : ∀ i, Test A F D 2 (fun z => z ∈ K i))
    (a : Color m) : Test A F D (colorWeight m) (fun x => x ∈ colorSet S e K a) := by
  have hi (b : Flag m) : Test A F D (2*sheetWeight m) (fun x => motion S e K b x ↔ b ∈ a) := by
    by_cases hb : b ∈ a
    · simpa only [hb, iff_true] using motion_test e hS hr b
    · simpa only [hb, iff_false] using (motion_test e hS hr b).neg
  unfold colorWeight
  rw [← flag_card]
  exact Test.all hi

end Smooth

end SharpLN.Extension
