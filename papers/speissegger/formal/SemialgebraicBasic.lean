module

public import SemialgebraicQuestion

@[expose] public section
noncomputable section

namespace Speissegger.Orders
open Set SignType
set_option autoImplicit false

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {f g : X → ℝ}

lemma Poly.neg (hf : Poly f) : Poly (fun x => -f x) := by
  simpa using (Poly.const (-1)).mul hf

lemma Poly.sub (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Poly.pull (hf : Poly f) (l : Y →ₗ[ℝ] X) : Poly (fun y => f (l y)) := by
  induction hf with
  | const a => exact .const a
  | linear k => exact .linear (k.comp l)
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

namespace Semialgebraic

variable {P Q : X → Prop}

lemma congr (h : Semialgebraic P) (e : ∀ x, P x ↔ Q x) : Semialgebraic Q :=
  (funext fun x => propext (e x)) ▸ h

lemma fixed (p : Prop) : Semialgebraic (fun _ : X => p) := by
  have ht : Semialgebraic (fun _ : X => True) :=
    (test (Poly.const 0) 0).congr fun _ => iff_true_intro sign_zero
  by_cases h : p
  · exact ht.congr fun _ => iff_true_intro h |>.symm
  exact ht.neg.congr (by simp [h])

lemma either (hp : Semialgebraic P) (hq : Semialgebraic Q) :
    Semialgebraic (fun x => P x ∨ Q x) :=
  (hp.neg.both hq.neg).neg.congr fun _ => by tauto

lemma exists_finite {ι : Type} [Finite ι] {R : ι → X → Prop} (h : ∀ i, Semialgebraic (R i)) :
    Semialgebraic (fun x => ∃ i, R i x) := by
  classical
  let _ := Fintype.ofFinite ι
  have H (s : Finset ι) : Semialgebraic (fun x => ∃ i ∈ s, R i x) := by
    induction s using Finset.induction with
    | empty => simpa using fixed (X := X) False
    | insert i s _ ih => simpa using (h i).either ih
  simpa using H Finset.univ

lemma forall_finite {ι : Type} [Finite ι] {R : ι → X → Prop} (h : ∀ i, Semialgebraic (R i)) :
    Semialgebraic (fun x => ∀ i, R i x) := by
  simpa using (exists_finite fun i => (h i).neg).neg

lemma pull {S : Set X} (h : Semialgebraic S) (l : Y →ₗ[ℝ] X) :
    Semialgebraic (l ⁻¹' S) := by
  induction h with
  | test hf v => exact test (hf.pull l) v
  | neg _ h => exact h.neg
  | both _ _ h k => exact h.both k

lemma zero (hf : Poly f) : Semialgebraic (fun x => f x = 0) :=
  (test hf 0).congr fun _ => sign_eq_zero_iff

lemma eq (hf : Poly f) (hg : Poly g) : Semialgebraic (fun x => f x = g x) :=
  (zero (hf.sub hg)).congr fun _ => sub_eq_zero

lemma lt (hf : Poly f) (hg : Poly g) : Semialgebraic (fun x => f x < g x) :=
  (test (hg.sub hf) 1).congr fun _ => sign_eq_one_iff.trans sub_pos

end Semialgebraic

namespace Elimination

/-- The coefficient ring for elimination of a single real variable. -/
def coeffRing (X : Type) [AddCommGroup X] [Module ℝ X] : Subring (X → ℝ) where
  carrier := {f | Poly f}
  one_mem' := Poly.const 1
  zero_mem' := Poly.const 0
  mul_mem' := Poly.mul
  add_mem' := Poly.add
  neg_mem' := Poly.neg

def atPoint (x : X) : coeffRing X →+* ℝ where
  toFun a := a.val x
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end Elimination
end Speissegger.Orders
