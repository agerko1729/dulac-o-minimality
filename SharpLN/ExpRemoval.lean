module

public import SharpLN.ExpCurve
public import SharpLN.ExpLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Removing one exponential from a regular square system

Choose the scale of the additional coordinate after fixing
a finite sample. Every sampled zero lifts to the transverse
crossing locus. The resulting uniform bound applies even on
rectangles with punctures.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Rectangle

noncomputable section

open Morse Set Function

variable {B r d N : ℕ}

def next (B d : ℕ) := Curve.cost (B+2) d + 2*(B+2) + 2*(B+2)

theorem remove (hb : RegularBound (B+2) r (next B d) N) : RegularBound B (r+1) d N := by
  classical
  intro T g hg F hF
  apply Set.encard_le_coe_iff_finite_ncard_le.mpr
  apply finite_of_bounded_samples
  intro S hS
  let c := 1 + ∑ x ∈ S, Real.exp (endValue g x)
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hc' (x) (hx : x ∈ S) : Real.exp (endValue g x) < c :=
    (Finset.single_le_sum (fun x _ => (Real.exp_pos (endValue g x)).le) hx).trans_lt
      (lt_add_of_pos_left _ zero_lt_one)
  choose K hK he using fun i => (hF i).lifted c
  let H : T.line.states → T.states := fun z i => K i z
  let v := endValue g ∘ T.base
  let w := fun z => c * T.last z
  have hH (i) : T.line.Algebra (first g) d (fun z => H z i) := hK i
  have heq : EqOn H (F ∘ T.base) (crossing g c) := fun _ h => funext (fun i => he i h)
  have hv : T.line.test (B+2) v := Output.mono (T.base_test (hg (Fin.last _))) (by omega)
  have hw : T.line.test (B+2) w := Output.mono (T.last_test c) (by omega)
  let A := Curve.map H v w
  let U := Curve.nonsingular T.line_size H v w
  have hh := Curve.count T.line_size H v w (first_test g hg) hH hv hw hb
  have hi : Injective (rise c g) := (show LeftInverse T.base (rise c g) from base_rise c g).injective
  have hz : (↑(S.image (rise c g)) : Set T.line.states) ⊆ {z ∈ U | A z = (0, 1)} := by
    intro z h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h₁, h₂, h₃⟩ := hS hx
    have ht := rise_mem c g hc h₁ (hc' x hx)
    have hf : DifferentiableAt ℝ F x := differentiableAt_pi.mpr fun i => (hF i).diff hg h₁
    have hF' : DifferentiableAt ℝ H (rise c g x) :=
      differentiableAt_pi.mpr fun i => (hH i).diff (first_test g hg) ht.1
    have hreg : Injective (fderiv ℝ A (rise c g x)) :=
      augmented_injective c g hg hc heq h₁ (hc' x hx) hf hF' h₃
    refine ⟨(Curve.nonsingular_iff T.line_size H v w (first_test g hg) hH hv hw ht.1).mpr hreg, ?_⟩
    exact Prod.ext ((heq ht).trans ((congrArg F (base_rise c g x)).trans h₂)) (ratio_one c g ht)
  have ht := (encard_mono hz).trans hh
  rw [encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective S hi] at ht
  exact Nat.cast_le.mp ht

def factor (B : ℕ) := 10*(B+3)^2+1

theorem factor_primrec : Primrec factor :=
  Primrec.succ.comp (Primrec.nat_mul.comp (.const _)
    ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.nat_add.comp .id (.const _)) (.const _)))

private theorem absorb (d q : ℕ) : (d+2)*(q+1) ≤ (d+2)^(q+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ]
    calc
      _ ≤ (d+2)*((q+1)*2) := Nat.mul_le_mul_left _ (by omega)
      _ = ((d+2)*(q+1))*2 := by rw [mul_assoc]
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

theorem next_le {b : ℕ} (hh : B ≤ b) : next B d + 2 ≤ (d+2)^factor b := by
  calc
    _ ≤ (d+2)*(10*(B+3)^2+1) := by
      unfold next Curve.cost
      nlinarith [Nat.zero_le (d*B^2), Nat.zero_le (d*B)]
    _ ≤ (d+2)*factor b := by unfold factor; gcongr
    _ ≤ _ := absorb _ _

def power (E : ℕ → ℕ) (B r : ℕ) := (factor (B+2*r))^r * E (B+2*r)

theorem power_primrec {E : ℕ → ℕ} (he : Primrec E) : Primrec₂ (power E) := by
  have ha : Primrec (fun x : ℕ × ℕ => x.1 + 2*x.2) :=
    Primrec.nat_add.comp .fst (Primrec.nat_mul.comp (.const 2) .snd)
  exact (Primrec.nat_mul.comp
    ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (factor_primrec.comp ha) .snd) (he.comp ha)).to₂

theorem RegularBound.increase {M : ℕ} (hb : RegularBound B r d N) (hh : N ≤ M) : RegularBound B r d M :=
  fun T g hg F hF => (hb T g hg F hF).trans (Nat.cast_le.mpr hh)

theorem regular_bound {E : ℕ → ℕ} (h : ∀ n s B d t, RegularCounts n s B d t → t ≤ ((d : ℝ)+2)^E B)
    (r B d : ℕ) : RegularBound B r d ((d+2)^power E B r) := by
  induction r generalizing B d with
  | zero =>
    apply base_bound
    intro n s t ht
    simpa [power] using h n s B d t ht
  | succ r ih =>
    apply remove
    refine (ih (B+2) (next B d)).increase ?_
    have he : power E B (r+1) = factor (B+2+2*r) * power E (B+2) r := by
      unfold power
      rw [show B+2*(r+1) = B+2+2*r by omega, pow_succ', mul_assoc]
    rw [he, pow_mul]
    exact Nat.pow_le_pow_left (next_le (by omega)) _

end

end SharpLN.Annular.Rectangle
