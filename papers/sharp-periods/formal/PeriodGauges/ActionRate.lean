module

public import PeriodGauges.Words
public import PeriodAlteration.Cost

@[expose] public section

/-!
# Polynomial pullbacks on the projective windows

Homogenize in the projective chart before composing
with the polynomial alteration. Multiplication by
the coordinate at infinity to the total degree gives
the same result in the local function field.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice
open SharpPeriods.AlgebraicChart SharpPeriods.Horizontal

namespace SharpPeriods.Alteration.Projective.Window

open Affine.Disc

variable {n r k : ℕ} {P : CPoly n} (W : Window P) (D : W.V.Disc)

def homog (p : CPoly n) := (homogeneous W.i p).eval₂ C W.B.A.π

theorem homog_eval (p : CPoly n) (x : Space (n+W.a)) (hx : x ∈ W.V.good) :
    eval x (W.homog p) = (eval x W.b)^p.totalDegree * eval (W.target x) p := by
  have h : (eval x).comp C = RingHom.id ℂ := RingHom.ext fun z => eval_C ..
  rw [homog,eval_eval₂,h,W.b_value,W.target_eq]
  exact homogeneous_eval _ _ _ ((W.good_iff hx.1).mp hx).1

theorem homog_rule (p : CPoly n) :
    D.fieldPoly (W.homog p) = D.fieldPoly W.b ^ p.totalDegree * W.bar D p := by
  have h₁ := Link.of_eval (c := W.support D) (D.eval_poly (W.homog p))
  have h₂ := ((Link.of_eval (D.eval_poly W.b)).pow p.totalDegree).mul (W.polynomial_link D p)
  exact (h₁.congr_on (W.homog_eval p)).equal h₂ (W.supported D)

theorem homog_support (hp : W.p.k = P.totalDegree) : D.pol (W.b * W.homog P) = W.support D := by
  apply IsFractionRing.injective D.Ring D.Field
  change D.fieldPoly (W.b * W.homog P) = D.mapRing (W.support D)
  rw [map_mul,homog_rule,support,map_mul,transformed,hp]
  rfl

theorem b_ne : D.fieldPoly W.b ≠ 0 := by
  have h := (W.supported D).map_ne
  rw [support,map_mul] at h
  exact left_ne_zero_of_mul h

theorem b_degree (h : W.B.A.Small k) : W.b.totalDegree ≤ k := by
  unfold b
  split
  · simp
  · exact (h.output _).1

theorem degree_homog (h : W.B.A.Small k) (p : CPoly n) (hp : p.totalDegree ≤ k) :
    (W.homog p).totalDegree ≤ k*k :=
  (degree_compose W.B.A.π (fun i => (h.output i).1) _).trans
    (Nat.mul_le_mul_right k ((homogeneous_deg W.i p).trans hp))

end SharpPeriods.Alteration.Projective.Window

end

/-!
## One supported denominator for the entire pullback

Balance the powers of the projective coordinate and
the transformed denominator. This gives a power of
the marked divisor times a Jacobian unit.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice
open SharpPeriods.AlgebraicChart SharpPeriods.Horizontal

namespace SharpPeriods.Alteration.Projective.Window

open Affine.Disc

variable {n r : ℕ} {P : CPoly n} (W : Window P) (D : W.V.Disc) (k : ℕ)

def wide (p : CPoly n) :=
  W.homog p * W.b^(k-p.totalDegree) * W.b^P.totalDegree * W.homog P^(k+1)

def wideDen := W.b^k * W.homog P^(k+2)

def common := W.V.jacDen * (W.b * W.homog P)^(k+2)

theorem common_wide : W.common k = W.V.jacDen * W.b^2 * W.wideDen k := by
  rw [common,wideDen,mul_pow,pow_add]
  ring

theorem common_supported (hp : W.p.k = P.totalDegree) : D.Support (D.pol (W.common k)) := by
  rw [common,map_mul,map_pow,W.homog_support D hp]
  exact (Support.of_unit D.jacDen_unit).mul ((W.supported D).pow _)

theorem wide_rule (p : CPoly n) (hp : p.totalDegree ≤ k) :
    W.bar D p / W.bar D P = D.fieldPoly (W.wide k p) / D.fieldPoly (W.wideDen k) := by
  let f := D.fieldPoly
  have hb : f W.b ≠ 0 := W.b_ne D
  have hP : f (W.homog P) ≠ 0 := by
    rw [W.homog_rule]
    exact mul_ne_zero (pow_ne_zero _ hb) (W.den_ne D)
  have he : f (W.wideDen k) ≠ 0 := by
    rw [wideDen,map_mul,map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hP)
  have h : f (W.homog p) * f W.b^(k-p.totalDegree) = W.bar D p * f W.b^k := by
    rw [W.homog_rule,mul_comm _ (W.bar D p),mul_assoc,← pow_add,Nat.add_sub_of_le hp]
  apply (div_eq_div_iff (W.den_ne D) he).mpr
  simp only [wide,wideDen,map_mul,map_pow]
  rw [h,show k+2 = (k+1)+1 by omega,pow_succ]
  have hu := W.homog_rule D P
  change f (W.homog P) = f W.b ^ P.totalDegree * W.bar D P at hu
  rw [hu]
  ring

variable (C : Ordinary.Numerators n r)

def commonNum (i : Fin n) (t q : Fin r) :=
  ∑ j, W.V.ratNum i (W.map j).num W.b * W.wide k (C j t q)

theorem common_action (hC : ∀ i t q, (C i t q).totalDegree ≤ k) (i t q) :
    W.action D C i t q = D.fieldPoly (W.commonNum k C i t q) / D.fieldPoly (W.common k) := by
  rw [action,commonNum,map_sum,Finset.sum_div,common_wide,map_mul,map_mul,map_pow]
  apply Finset.sum_congr rfl
  intro j _
  change D.calculus.diff i (D.fieldPoly (W.map j).num / D.fieldPoly W.b) * _ = _
  rw [D.rat_rule i _ _ (W.b_ne D),W.wide_rule D k _ (hC ..),map_mul,div_mul_div_comm]

end SharpPeriods.Alteration.Projective.Window

end

/-!
## Degree of the logarithmic equation on projective windows

The cost uses only common bounds for the rank, chart size
and degrees of the polynomial system.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice
open SharpPeriods.AlgebraicChart SharpPeriods.Horizontal

namespace SharpPeriods.Hermann

def actionRate (k : ℕ) := 4*(k*k)+3*k+(k+1)*(k*k)+(k+2)*(k+k*k)

theorem action_pr : Primrec actionRate := by
  have h : Primrec (fun k : ℕ => k*k) := prMul .id .id
  exact prAdd (prAdd (prAdd (prMul (.const 4) h) (prMul (.const 3) .id))
    (prMul (prAdd .id (.const 1)) h)) (prMul (prAdd .id (.const 2)) (prAdd .id h))

theorem action_large (k : ℕ) : k ≤ actionRate k := by unfold actionRate; omega

end SharpPeriods.Hermann

namespace SharpPeriods.Alteration.Projective.Window

open Affine.Disc

variable {n r k : ℕ} {P : CPoly n} (W : Window P)
    (hw : W.B.A.Small k) (hp : P.totalDegree ≤ k)

include hw hp in
theorem degree_common : (W.common k).totalDegree ≤ actionRate k := by
  have hJ := W.V.degree_jacDen hw.ambient (fun i => (hw.equations i).1)
  have hs : (W.b * W.homog P).totalDegree ≤ k+k*k :=
    (totalDegree_mul ..).trans (Nat.add_le_add (W.b_degree hw) (W.degree_homog hw P hp))
  have ht : ((W.b * W.homog P)^(k+2)).totalDegree ≤ (k+2)*(k+k*k) :=
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hs)
  apply (totalDegree_mul ..).trans
  unfold actionRate
  omega

include hw hp in
theorem degree_wide (p : CPoly n) (h : p.totalDegree ≤ k) :
    (W.wide k p).totalDegree ≤ 3*(k*k)+(k+1)*(k*k) := by
  have hb (j : ℕ) (hj : j ≤ k) : (W.b^j).totalDegree ≤ k*k :=
    (totalDegree_pow ..).trans (Nat.mul_le_mul hj (W.b_degree hw))
  have ho : (W.homog P ^ (k+1)).totalDegree ≤ (k+1)*(k*k) :=
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (W.degree_homog hw _ hp))
  have ha := W.degree_homog hw p h
  have hf := hb _ (Nat.sub_le k p.totalDegree)
  have hg := hb _ hp
  have h₁ := totalDegree_mul (W.homog p) (W.b^(k-p.totalDegree))
  have h₂ := totalDegree_mul (W.homog p * W.b^(k-p.totalDegree)) (W.b^P.totalDegree)
  apply (totalDegree_mul ..).trans
  omega

variable (C : Ordinary.Numerators n r) (hC : ∀ i t q, (C i t q).totalDegree ≤ k)

include hw hp hC in
theorem degree_commonNum (i t q) : (W.commonNum k C i t q).totalDegree ≤ actionRate k := by
  apply totalDegree_finsetSum_le
  intro j _
  have hx := W.V.degree_ratNum hw.ambient (fun u => (hw.equations u).1) i (W.map j).num W.b
  have hu := (W.map_size hw j).1.1
  have hb := W.b_degree hw
  have hy := W.degree_wide hw hp _ (hC j t q)
  apply (totalDegree_mul ..).trans
  unfold actionRate
  omega

include hw hp hC in
theorem present (D : W.V.Disc) (he : W.p.k = P.totalDegree) (hr : r ≤ k) :
    Nonempty (D.ActionGen (W.action D C) (actionRate k)) := by
  have hk := action_large k
  exact ⟨⟨W.common k,W.commonNum k C,hw.ambient.trans hk,hr.trans hk,fun i => (hw.equations i).1.trans hk,
    W.degree_common hw hp,W.degree_commonNum hw hp C hC,W.common_supported D k he,
    W.common_action D k C hC⟩⟩

end SharpPeriods.Alteration.Projective.Window