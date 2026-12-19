module

public import PeriodGeometry.LocalDisc
public import PeriodGeometry.Rational
public import PeriodGeometry.Pullback
public import PeriodGeometry.RealResidue

@[expose] public section

/-!
# A rational logarithmic model on a nonsingular affine chart

The input is the rational identity in logarithmic tangent
directions, including a constant recovery of the original
rows. On each local polydisc this gives a rectangular
presentation. Neither local solutions nor differential rules
for chart coordinates are part of the model.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Exponential MvPolynomial

namespace SharpPeriods.AlgebraicChart

variable {n a m k j l r : ℕ}

def point (p : Fin j → Fraction m) (x : Space m) : Space j := fun i => (p i).value x

def values (p : Fin l → Fin r → Fraction m) (x : Space m) : Rect l r :=
  fun i b => (p i b).value x

namespace Affine

variable (A : Affine n a) (B : Ordinary j r)

def rowDerivative (p : Fin l → Fin r → Fraction (n+a)) (i : Fin n) (x : Space (n+a)) : Rect l r :=
  fun t q => A.logDeriv i (p t q).value x

def action (p : Fin j → Fraction (n+a)) (i : Fin n) (x : Space (n+a)) :=
  combine (fun t => B.left t (point p x)) (fun t => A.logDeriv i (p t).value x)

structure Model (l : ℕ) where
  map : Fin j → Fraction (n+a)
  rows : Fin l → Fin r → Fraction (n+a)
  left : Fin n → Fin l → Fin l → Fraction (n+a)
  recover : Rect r l
  map_regular : ∀ x ∈ A.good, ∀ i, (map i).regular x
  into : MapsTo (point map) A.good B.base
  row_regular : ∀ x ∈ A.good, ∀ i t, (rows i t).regular x
  identity : ∀ x ∈ A.good, recover * values rows x = 1
  left_regular : ∀ x ∈ A.part, ∀ i t q, (left i t q).regular x
  compatible : ∀ x ∈ A.good, ∀ i,
    A.rowDerivative rows i x + values rows x * A.action B map i x = values (left i) x * values rows x

namespace Model

variable {A B} (P : A.Model B l) (D : A.Disc)

theorem to_large {R : ℝ} (hR : R ≤ 32) {z : Space n} (hz : z ∈ regularDisc n D.s R) :
    z ∈ regularDisc n D.s 32 := ⟨fun i => (hz.1 i).trans_le hR,hz.2⟩

def chart : B.Chart n D.s 16 where
  axes := D.axes
  radius := by norm_num
  map := fun z => point P.map (D.lift z)
  analytic z hz := by
    have h := to_large D (by norm_num) hz
    exact AnalyticAt.pi fun i =>
      ((P.map i).analytic (P.map_regular _ (D.into_good h) i)).comp (D.selector.analytic _ h.1)
  into _ hz := P.into (D.into_good (to_large D (by norm_num) hz))

def coefficient (i : Fin n) (t q : Fin l) : Fraction (n+a) :=
  let k := D.order.symm i
  let f := P.left k t q
  if i.val < D.s then f else ⟨C (D.ρ : ℂ) * f.num, A.eqs (k.castAdd a) * f.den⟩

theorem coefficient_regular {z : Space n} (hz : z ∈ polydisc n 32) (i : Fin n) (t q : Fin l) :
    (P.coefficient D i t q).regular (D.lift z) := by
  let k := D.order.symm i
  have hf := P.left_regular _ (D.into hz) k t q
  by_cases hi : i.val < D.s
  · simpa only [coefficient,ite_eq_left hi] using hf
  · have hn : A.u D.center k ≠ 0 := mt (D.first k).mpr (by simpa [k] using hi)
    have hu := D.safe _ (D.within hz) k hn
    simp only [coefficient,ite_eq_right hi,Fraction.regular,map_mul]
    exact mul_ne_zero hu hf

theorem coefficient_value (x : Space (n+a)) (i : Fin n) :
    values (P.coefficient D (D.order i)) x = D.factor i x • values (P.left i) x := by
  ext t q
  simp only [values,coefficient,Equiv.symm_apply_apply,Disc.factor,Matrix.smul_apply,smul_eq_mul]
  by_cases h : (D.order i).val < D.s
  · simp only [ite_eq_left h,one_mul]
  · simp only [ite_eq_right h,Fraction.value,map_mul,eval_C,u,evaluate,mul_div_mul_comm]

theorem coeff_order {z : Space n} (hz : z ∈ regularDisc n D.s 32) (i : Fin n) :
    (P.chart D).system.left (D.order i) z = D.factor i (D.lift z) • A.action B P.map i (D.lift z) := by
  have he (k : Fin j) := D.mixed_log hz.1
    ((P.map k).analytic (P.map_regular _ (D.into_good hz) k)).differentiableAt i
  ext t q
  simp only [Ordinary.Chart.system,Ordinary.Chart.coeff,chart,action,combine_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change mixed D.s (fun w => (P.map k).value (D.lift w)) z (D.order i) * _ = _
  rw [he,mul_assoc]

def transformed (z : Space n) := values P.rows (D.lift z)

theorem derivative_order {z : Space n} (hz : z ∈ regularDisc n D.s 32) (i : Fin n) :
    md D.s (D.order i) (P.transformed D) z = D.factor i (D.lift z) • A.rowDerivative P.rows i (D.lift z) := by
  ext t q
  exact D.mixed_log hz.1 ((P.rows t q).analytic (P.row_regular _ (D.into_good hz) t q)).differentiableAt i

def presentation : Presentation (P.chart D).system l where
  rows := P.transformed D
  analytic z hz t q := by
    have h := to_large D (by norm_num) hz
    exact ((P.rows t q).analytic (P.row_regular _ (D.into_good h) t q)).comp (D.selector.analytic _ h.1)
  left i z := values (P.coefficient D i) (D.lift z)
  compatible z hz i := by
    obtain ⟨k,rfl⟩ := D.order.surjective i
    have h := to_large D (by norm_num) hz
    rw [P.coeff_order D h,P.derivative_order D h,P.coefficient_value,
      Matrix.mul_smul,Matrix.smul_mul,← smul_add,transformed,P.compatible _ (D.into_good h)]

theorem recovers : (P.presentation D).Recovers P.recover :=
  fun _ hz => P.identity _ (D.into_good (to_large D (by norm_num) hz))

def RealResidues : Prop := ∀ x ∈ A.part, ∀ i, A.u x i = 0 →
  ∀ b, (endo (values (P.left i) x)).HasEigenvalue b → b.im = 0

theorem residue_value (i : Fin D.s) :
    ∃ x ∈ A.part, ∃ k, A.u x k = 0 ∧ (P.presentation D).residue i = values (P.left k) x := by
  let t := Fin.castLE D.axes i
  let z := Function.update (Cover.proj D.s (0 : Space n)) t 0
  have hz : z ∈ polydisc n 32 := by
    intro h
    by_cases e : h = t
    · simp [z,e]
    · simp only [z,Function.update_of_ne e,Cover.proj,Pi.zero_apply,Complex.exp_zero]
      split <;> norm_num
  let k := D.order.symm t
  have he : D.order k = t := D.order.apply_symm_apply _
  have hi : t.val < D.s := i.isLt
  refine ⟨D.lift z,D.into hz,k,?_,?_⟩
  · rw [D.coord hz,(D.first k).mp (by rwa [he]),he]
    simp [z]
  · change values (P.coefficient D t) (D.lift z) = _
    rw [← he,P.coefficient_value,Disc.factor,he,ite_eq_left hi,one_smul]

theorem circle {m d b : ℕ} {H : ComplexSystem n m D.s d b 16}
    (hc : LeftCoefficients H (P.presentation D).left) (hr : P.RealResidues) :
    ∀ i, CircleSpectrum ((P.chart D).system.monodromy i) := by
  refine (P.presentation D).circle_of_real (P.recovers D) hc fun i b hb => ?_
  obtain ⟨x,hx,k,hk,e⟩ := P.residue_value D i
  rw [e] at hb
  exact hr x hx k hk b hb

end Model

end Affine

end SharpPeriods.AlgebraicChart

end

/-!
## Coefficient chain and costs of an affine logarithmic model

Use the Cramer rules for the ball inverse. Adjoin all
regularized coefficients as rational functions of that
inverse. Compactness on a smaller closed polydisc proves
existence of a common bound for the chain entries.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Exponential MvPolynomial

namespace SharpPeriods.AlgebraicChart

theorem Size.exists_bound {ι : Type*} [Fintype ι] {m : ℕ} (p : ι → CPoly m) :
    ∃ K, ∀ i, Size (p i) K := by
  let k := fun i => max (p i).totalDegree ⌈Polynomial.norm₁ (p i)⌉₊
  refine ⟨Finset.univ.sup k,fun i => ?_⟩
  have hi : Size (p i) (k i) :=
    ⟨le_max_left _ _,(Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))⟩
  exact hi.mono (Finset.le_sup (f := k) (Finset.mem_univ i))

namespace Affine.Model

variable {n a j r l K T : ℕ} {A : Affine n a} {B : Horizontal.Ordinary j r}
  (P : A.Model B l) (D : A.Disc)

def index (i : Fin n) (t q : Fin l) := finProdFinEquiv (i,finProdFinEquiv (t,q))

def listing (h : Fin (n*(l*l))) : Fraction (n+a+1) :=
  let x := finProdFinEquiv.symm h
  let y := finProdFinEquiv.symm x.2
  (P.coefficient D x.1 y.1 y.2).rename Fin.castSucc

theorem listing_index (i : Fin n) (t q : Fin l) :
    P.listing D (index i t q) = (P.coefficient D i t q).rename Fin.castSucc := by
  simp only [listing,index,Equiv.symm_apply_apply]

theorem original (z : Space n) : D.selector.chain.value z ∘ Fin.castSucc = D.lift z := by
  funext i
  simp only [Selector.chain,Selector.entries,Function.comp_apply,Fin.snoc_castSucc,Disc.lift]

theorem listing_regular : D.selector.chain.Regular (P.listing D) := by
  intro z hz h
  simp only [listing,Fraction.regular,Fraction.rename,eval_rename,original]
  exact P.coefficient_regular D hz _ _ _

def length (n a l : ℕ) := (n+a+1) + (n*(l*l)+n*(l*l))

def chain : Chain n (length n a l) (polydisc n 32) :=
  D.selector.chain.extend (P.listing D) (P.listing_regular D)

theorem coefficient_entry (z : Space n) (i : Fin n) (t q : Fin l) :
    (P.chain D).value z (Chain.extIndex (index i t q)) = (P.presentation D).left i z t q := by
  rw [chain,Chain.extend_value,listing_index,Fraction.value_rename,original]
  rfl

/-- The polynomials on the right are the actual scaled
tangential coefficients. All chart entry estimates are taken
on the full polydisc, including the divisor. -/
structure Profile (K : ℕ) : Prop where
  selector : D.selector.small K
  fractions : ∀ i, (P.listing D i).small K
  values : (P.chain D).Bounded 16 K

theorem Profile.mono {P : A.Model B l} {D : A.Disc} (h : P.Profile D K) (ht : K ≤ T) :
    P.Profile D T :=
  ⟨fun i => ⟨(h.selector i).1.mono ht,(h.selector i).2.mono ht⟩,
    fun i => ⟨(h.fractions i).1.mono ht,(h.fractions i).2.mono ht⟩,
    fun x hx i => (h.values x hx i).trans (Nat.cast_le.mpr ht)⟩

theorem profile_exists : ∃ K, P.Profile D K := by
  obtain ⟨K,hk⟩ := Size.exists_bound D.selector.equations
  obtain ⟨T,ht⟩ := Size.exists_bound D.selector.target
  obtain ⟨N,hn⟩ := Size.exists_bound (fun i => (P.listing D i).num)
  obtain ⟨Q,hq⟩ := Size.exists_bound (fun i => (P.listing D i).den)
  have hu : Metric.closedBall (0 : Space n) 16 ⊆ polydisc n 32 := by
    intro z hz i
    rw [Metric.mem_closedBall,dist_pi_le_iff (by norm_num)] at hz
    have hi : ‖z i‖ ≤ 16 := by simpa using hz i
    exact hi.trans_lt (by norm_num)
  obtain ⟨b,H,h⟩ := (P.chain D).exists_system D.axes hu (by norm_num)
  refine ⟨K+T+N+Q+b,fun i => ⟨(hk i).mono (by omega),(ht i).mono (by omega)⟩,
    fun i => ⟨(hn i).mono (by omega),(hq i).mono (by omega)⟩,?_⟩
  intro x hx i
  rw [← h]
  exact (H.bound _ hx i).trans (Nat.cast_le.mpr (by omega))

def ruleCap (n a K : ℕ) := Chain.extendCap (n+a+1) (Selector.cap (n+a) K) K

def degreeCap (n a K : ℕ) := Chain.degreeCap (ruleCap n a K)

def normCap (n a l K : ℕ) := Chain.weightCap (length n a l) (ruleCap n a K) K

theorem chain_small (h : P.Profile D K) : (P.chain D).Small (ruleCap n a K) :=
  D.selector.chain.extend_small (P.listing D) (P.listing_regular D) (D.selector.rule_size h.selector) h.fractions

def system (h : P.Profile D K) : ComplexSystem n (length n a l) D.s (degreeCap n a K) (normCap n a l K) 16 :=
  (P.chain D).controlledSystem D.axes (fun _ hx i => (hx i).trans (by norm_num)) (P.chain_small D h) h.values

def coefficients (h : P.Profile D K) : LeftCoefficients (P.system D h) (P.presentation D).left :=
  ⟨fun i t q => Chain.extIndex (index i t q),fun z _ i t q => (P.coefficient_entry D z i t q).symm⟩

def Circles : Prop := ∀ (D : A.Disc) i, CircleSpectrum ((P.chart D).system.monodromy i)

theorem circles_of_real (hr : P.RealResidues) : P.Circles := by
  intro D
  obtain ⟨K,hK⟩ := P.profile_exists D
  exact P.circle D (P.coefficients D hK) hr

end Affine.Model

end SharpPeriods.AlgebraicChart