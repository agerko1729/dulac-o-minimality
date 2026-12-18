module

public import SharpLN.OrdinaryFields
public import SharpLN.OrdinaryTail

@[expose] public section

/-!
# An explicit box scale for the endpoint map

The inverse tolerance and the original format determine a
primitive-recursive inverse radius. At this scale the derivative
tail fits within the tolerance in the sup norm.
-/

namespace SharpLN.Ordinary

open AnnularRecursion MvPolynomial

noncomputable section

set_option autoImplicit false

def bound (B : ℕ) := 6 * B * (B+1) * (B+2)^(B+1) + 2 * B * (B * 2^B) + 1

def inverseScale (B T : ℕ) := (T+1) * bound B ^ 3

def boxSize (B T : ℕ) := margin (B + inverseScale B T)

theorem inverseScale_primrec : Primrec₂ inverseScale := by
  have hu : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h : Primrec bound :=
    Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const _) .id) .succ)
        (hu.comp (Primrec.nat_add.comp .id (.const _)) .succ))
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const _) .id)
        (Primrec.nat_mul.comp .id (hu.comp (.const _) .id))))
  exact (Primrec.nat_mul.comp (Primrec.succ.comp .snd) (hu.comp (h.comp .fst) (.const 3))).to₂

theorem boxSize_pos {B : ℕ} (hB : 2 ≤ B) (T : ℕ) : 0 < boxSize B T :=
  margin_pos (hB.trans (Nat.le_add_right _ _))

theorem boxSize_le {B : ℕ} (hB : 2 ≤ B) (T : ℕ) : boxSize B T ≤ margin B := by
  unfold boxSize margin
  have hb : 0 < B := by omega
  gcongr
  omega

private theorem tiny {B : ℕ} (hB : 2 ≤ B) (T : ℕ) :
    4 * (bound B : ℝ)^3 * boxSize B T ≤ 1 / (T+1 : ℝ) := by
  have h : 0 < bound B := by unfold bound; omega
  unfold boxSize inverseScale margin
  push_cast
  field_simp
  nlinarith only [Nat.cast_nonneg (α := ℝ) B, mul_nonneg (by positivity : 0 ≤ (T+1 : ℝ))
    (by positivity : 0 ≤ (bound B : ℝ)^3)]

namespace LocalGraph

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B) (T : ℕ)

def coefficient (B T : ℕ) := boxSize B T * (2 * B * (B * 2^B))

include H in
theorem coefficient_nonneg : 0 ≤ coefficient B T := by
  have := boxSize_pos H.size T
  unfold coefficient
  positivity

include H in
theorem speed_scale :
    scale (Extended I J) (B+1) (coefficient B T) (B+2) ≤ 1/4 ∧
    4 * Fintype.card (Extended I J) * (B+1 : ℕ) * (B+2 : ℝ)^(B+1) *
      scale (Extended I J) (B+1) (coefficient B T) (B+2) ≤ 1 / (T+1 : ℝ) := by
  let D : ℝ := bound B
  let C : ℝ := 2 * B * (B * 2^B)
  let W : ℝ := Fintype.card (Extended I J) * (B+1 : ℕ) * (B+2 : ℝ)^(B+1)
  let κ := scale (Extended I J) (B+1) (coefficient B T) (B+2)
  have hc : 0 ≤ C := by unfold C; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  have hs := boxSize_pos H.size T
  have hd : 1 ≤ D := by
    unfold D
    exact_mod_cast (show 1 ≤ bound B by unfold bound; omega)
  have hcard : Fintype.card (Extended I J) ≤ 6*B := by
    have := H.dim_base
    have := H.dim_fiber
    simp only [Extended, Fintype.card_sum]
    omega
  have hbig : W+C ≤ D := by
    have ha : Fintype.card (Extended I J) * (B+1) * (B+2)^(B+1) + 2*B*(B*2^B) ≤ bound B :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)) _).trans
        (Nat.le_add_right _ _)
    unfold W C D
    exact_mod_cast ha
  have hw' : W ≤ D := by linarith
  have hc' : C ≤ D := by linarith
  have he : κ = W * C * boxSize B T := by unfold κ scale coefficient W C; ring
  have hκ : 0 ≤ κ := by rw [he]; positivity
  have h : 4 * D * κ ≤ 1 / (T+1 : ℝ) := by
    refine le_trans ?_ (tiny H.size T)
    rw [he]
    change _ ≤ 4 * D^3 * boxSize B T
    calc
      _ ≤ 4 * D * (D * D * boxSize B T) := by gcongr
      _ = _ := by ring
  have ht : 1 / (T+1 : ℝ) ≤ 1 := div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) T])
  constructor
  · change κ ≤ 1/4
    nlinarith [mul_le_mul_of_nonneg_right hd hκ]
  · have h' : 4 * W * κ ≤ 1 / (T+1 : ℝ) := le_trans (by gcongr) h
    simpa only [W, κ, mul_assoc] using h'

end LocalGraph
end
end SharpLN.Ordinary
