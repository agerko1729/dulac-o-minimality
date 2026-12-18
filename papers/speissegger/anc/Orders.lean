module
public import OrdersMaps

/-! # Products and comparisons over an ordered real field -/

@[expose] public section
noncomputable section
open Set 
namespace Speissegger.Orders
set_option autoImplicit false

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Field L]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}

private theorem order : Defined L {x : ℝ × ℝ | x.1 < x.2} := by
  intro ι _ e
  have h := column (linearScalar (L := L) ((LinearMap.fst ℝ ℝ ℝ).comp e))
    (linearScalar (L := L) ((LinearMap.snd ℝ ℝ ℝ).comp e))
  exact Set.Definable.preimage_map h (Field.lt (L := L))

theorem Map.lt (hf : Map L f) (hg : Map L g) : Defined L {x | f x < g x} :=
  (hf.pair hg).test order

theorem Map.le (hf : Map L f) (hg : Map L g) : Defined L {x | f x ≤ g x} := by
  simpa only [not_lt] using (hg.lt hf).not

theorem Defined.positive : Defined L (Ioi (0:ℝ)) := (Map.const 0).lt Map.var

private theorem product : Map L (fun x : ℝ × ℝ => x.1 * x.2) := by
  apply Map.of_relation
  intro ι _ e
  let p := (LinearMap.fst ℝ (ℝ × ℝ) ℝ).comp e
  exact (times (linearScalar (L := L) ((LinearMap.fst ℝ ℝ ℝ).comp p))
    (linearScalar (L := L) ((LinearMap.snd ℝ ℝ ℝ).comp p))).ofPred_eq
      (linearScalar (L := L) ((LinearMap.snd ℝ (ℝ × ℝ) ℝ).comp e))

theorem Map.mul (hf : Map L f) (hg : Map L g) : Map L (fun x => f x * g x) :=
  (hf.pair hg).map product

theorem Map.neg (hf : Map L f) : Map L (fun x => -f x) :=
  hf.apply (-ContinuousLinearMap.id ℝ ℝ)

theorem Map.pow (hf : Map L f) (n : ℕ) : Map L (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Map.const (L := L) (X := X) (1:ℝ)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end Speissegger.Orders
