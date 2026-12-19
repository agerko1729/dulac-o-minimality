module

public import PeriodGeometry.CommonPower
public import PeriodGeometry.PuncturedRing
public import PeriodGeometry.Model

@[expose] public section

/-!
# Rational pullbacks in the local function field

Polynomial substitutions, quotients and directional
derivatives agree with their analytic evaluations off
the marked axes. The same power of the marked divisor
clears both descriptions.
-/

noncomputable section

set_option autoImplicit false

open Set Filter SharpLN.LN SharpPeriods.Boxes SharpPeriods.Lattice MvPolynomial
open scoped Topology

namespace SharpPeriods.Lattice.Calculus

theorem quotient {K ι : Type*} [Field K] (D : Calculus K ι) (i : ι) (f g : K) (hg : g ≠ 0) :
    D.diff i (f/g) = (D.diff i f * g - f * D.diff i g) / g^2 := by
  have he := D.product i (f/g) g
  rw [div_mul_cancel₀ _ hg] at he
  field_simp at he ⊢
  linear_combination -he

end SharpPeriods.Lattice.Calculus

namespace SharpPeriods.AlgebraicChart.Affine

variable {n a j : ℕ} (A : Affine n a)

theorem log_div {f g : Space (n+a) → ℂ} (i : Fin n) (x : Space (n+a))
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hu : g x ≠ 0) :
    A.logDeriv i (f/g) x = (A.logDeriv i f x * g x - f x * A.logDeriv i g x) / (g x)^2 := by
  have he : (fun y => (f/g) y * g y) =ᶠ[𝓝 x] f :=
    (hg.continuousAt.eventually_ne hu).mono fun _ hy => div_mul_cancel₀ _ hy
  have ht := congrArg (fun p : Space (n+a) →L[ℂ] ℂ => p (A.field i x)) (he.fderiv_eq (𝕜 := ℂ))
  rw [fderiv_fun_mul (hf.div hg hu).differentiableAt hg.differentiableAt,
    _root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul] at ht
  change f x / g x * A.logDeriv i g x + g x * A.logDeriv i (f/g) x = A.logDeriv i f x at ht
  field_simp at ht ⊢
  linear_combination ht

namespace Disc

variable {A} (D : A.Disc)

def embed : ℂ →+* D.Field := D.mapRing.comp D.num

def rat (p : Fraction (n+a)) := D.mapRing (D.pol p.num) / D.mapRing (D.pol p.den)

def Link (c : D.Ring) (t : D.Field) (f : Space (n+a) → ℂ) : Prop :=
  CommonPower D.mapRing D.puncture c t (D.trace f)

namespace Link

variable {D} {c : D.Ring} {t u : D.Field} {f g : Space (n+a) → ℂ}

theorem of_eval {v : D.Ring} (h : D.Eval v f) : D.Link c (D.mapRing v) f := by
  rw [Link,← Eval.puncture D h]
  exact CommonPower.scalar ..

theorem scalar (v : D.Ring) : D.Link c (D.mapRing v) (D.repr v).value := of_eval (D.eval_repr _)

theorem zero : D.Link c 0 (fun _ => 0) := CommonPower.zero ..

theorem one : D.Link c 1 (fun _ => 1) := CommonPower.one ..

theorem add (h : D.Link c t f) (h' : D.Link c u g) : D.Link c (t+u) (fun x => f x + g x) :=
  CommonPower.add h h'

theorem sub (h : D.Link c t f) (h' : D.Link c u g) : D.Link c (t-u) (fun x => f x - g x) :=
  CommonPower.sub h h'

theorem mul (h : D.Link c t f) (h' : D.Link c u g) : D.Link c (t*u) (fun x => f x * g x) :=
  CommonPower.mul h h'

theorem pow (h : D.Link c t f) (k : ℕ) : D.Link c (t^k) (fun x => (f x)^k) := by
  change CommonPower _ _ _ _ (D.trace (f^k))
  rw [map_pow]
  exact CommonPower.pow h k

theorem sum {α : Type*} (s : Finset α) {t : α → D.Field} {f : α → Space (n+a) → ℂ}
    (h : ∀ i ∈ s, D.Link c (t i) (f i)) : D.Link c (∑ i ∈ s, t i) (fun x => ∑ i ∈ s, f i x) := by
  rw [show (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from funext fun _ => (Finset.sum_apply ..).symm]
  rw [Link,map_sum]
  exact CommonPower.sum s h

theorem congr (h : D.Link c t f) (he : f =ᶠ[𝓝[A.good] D.center] g) : D.Link c t g := by
  rwa [Link,← D.trace_eq.mpr he]

theorem congr_on (h : D.Link c t f) (he : EqOn f g A.good) : D.Link c t g :=
  h.congr (eventually_nhdsWithin_of_forall he)

theorem equal (h : D.Link c t f) (h' : D.Link c u f) (hc : D.Support c) : t = u :=
  CommonPower.eq_of_observed hc.map_ne D.puncture_injective h h'

theorem observe (h : D.Link c t f) (h' : D.Link c u g) (hc : D.Support c) (he : t = u) :
    f =ᶠ[𝓝[A.good] D.center] g := by
  subst u
  exact D.trace_eq.mp (CommonPower.observed_of_eq hc.unit (IsFractionRing.injective ..) h h')

theorem of_pow {m : ℕ} (h : D.Link (c^m) t f) : D.Link c t f := by
  obtain ⟨k,a,ha,hb⟩ := h
  exact ⟨m*k,a,by rwa [pow_mul],by rwa [pow_mul]⟩

theorem poly {v : Fin j → D.Field} {y : Space (n+a) → Space j}
    (hy : ∀ i, D.Link c (v i) (fun x => y x i)) (p : CPoly j) :
    D.Link c (eval₂ D.embed v p) (fun x => eval (y x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C,eval_C]; exact of_eval (D.eval_num a)
  | add p q hp hq => simp only [eval₂_add,map_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval₂_mul,eval₂_X,map_mul,eval_X]; exact hp.mul (hy i)

theorem inverse {v : D.Ring} (hc : D.Support c) (he : D.Eval v g) (hv : v ∣ c) :
    D.Link c (D.mapRing v)⁻¹ (fun x => (g x)⁻¹) := by
  have hn : D.mapRing v ≠ 0 := by
    apply IsFractionRing.to_map_eq_zero_iff.not.mpr
    exact ne_zero_of_dvd_ne_zero hc.detected.1 hv
  apply CommonPower.inverse hv (mul_inv_cancel₀ hn)
  have hu : IsUnit (D.puncture v) := isUnit_of_dvd_unit (map_dvd D.puncture hv) hc.unit
  rw [he.puncture D] at hu ⊢
  rw [← map_mul,← map_one D.trace,D.trace_eq]
  exact ((D.trace_unit_iff g).mp hu).mono fun _ hx => mul_inv_cancel₀ hx

theorem quotient {u v : D.Ring} (hc : D.Support c) (hf : D.Eval u f) (hg : D.Eval v g) (hv : v ∣ c) :
    D.Link c (D.mapRing u / D.mapRing v) (f/g) := by
  rw [div_eq_mul_inv]
  exact ((of_eval hf).mul (inverse hc hg hv)).congr (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)

theorem log_quotient {u v : D.Ring} (hc : D.Support c) (hf : D.Eval u f) (hg : D.Eval v g)
    (hf' : AnalyticAt ℂ f D.center) (hg' : AnalyticAt ℂ g D.center) (hv : v ∣ c) (i : Fin n) :
    D.Link c (D.calculus.diff i (D.mapRing u / D.mapRing v)) (A.logDeriv i (f/g)) := by
  have hn : D.mapRing v ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (ne_zero_of_dvd_ne_zero hc.detected.1 hv)
  have he (w : D.Ring) : D.calculus.diff i (D.mapRing w) = D.mapRing (D.δ i w) :=
    (D.calculus.base_eq D.regular_ring _ _).symm
  rw [D.calculus.quotient i _ _ hn,he,he,div_eq_mul_inv,← inv_pow]
  have h₁ := ((of_eval (c := c) (hf.log hf' i)).mul (of_eval hg)).sub
    ((of_eval hf).mul (of_eval (hg.log hg' i)))
  refine (h₁.mul ((inverse hc hg hv).pow 2)).congr ?_
  have h₂ : IsUnit (D.puncture v) := isUnit_of_dvd_unit (map_dvd D.puncture hv) hc.unit
  rw [hg.puncture D,D.trace_unit_iff] at h₂
  filter_upwards [h₂,hf'.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    hg'.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hx h1 h2
  rw [A.log_div i x h1 h2 hx,div_eq_mul_inv,inv_pow]

end Link

end Disc

end SharpPeriods.AlgebraicChart.Affine

end

/-!
## A rectangular gauge from logarithmic extensions at the boundary

A common principal denominator for the pullback is constructed
in the local ring. Finite spanning logarithmic frames are
needed only at the marked height-one places.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Fraction

variable {m : ℕ}

def quotient (p q : Fraction m) : Fraction m := ⟨p.num*q.den,p.den*q.num⟩

theorem value_quotient (p q : Fraction m) : (p.quotient q).value = p.value/q.value := by
  funext x
  simp only [value,quotient,map_mul,Pi.div_apply,div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  ring

theorem regular_quotient {p q : Fraction m} {x : Space m} (hp : p.regular x) (hq : q.value x ≠ 0) :
    (p.quotient q).regular x := by
  change eval x (p.den*q.num) ≠ 0
  rw [map_mul]
  exact mul_ne_zero hp (fun he => hq (by rw [value,he,zero_div]))

theorem regular_near {p : Fraction m} {x : Space m} (hp : p.regular x) : ∀ᶠ y in 𝓝 x, p.regular y :=
  (eval_analytic _ _).continuousAt.eventually_ne hp

end SharpPeriods.AlgebraicChart.Fraction

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a j r : ℕ} {A : Affine n a} (D : A.Disc)

abbrev Actions (r : ℕ) := Fin n → Matrix (Fin r) (Fin r) D.Field

def BoundaryLattices (V : D.Actions r) : Prop :=
  ∀ (p : Ideal D.Ring) [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)],
    p.height = 1 → (∃ i : Fin n, D.marked i ∈ p) →
    Nonempty (LogFrame (R := Localization.AtPrime p) D.calculus V)

def Linked (B : Ordinary j r) (π : Fin j → Fraction (n+a)) (c : D.Ring) (V : D.Actions r) : Prop :=
  ∀ i t q, D.Link c (V i t q) (fun x => A.action B π i x t q)

theorem places_of_boundary {c : D.Ring} (hc : D.Support c)
    (T : Fin n → Matrix (Fin r) (Fin r) D.Ring) (h : D.BoundaryLattices (rationalMatrix c T)) :
    D.calculus.Places (rationalMatrix c T) D.regular_ring := by
  apply D.calculus.places_of_frames D.regular_ring T hc.detected.1 (HolomorphicGerm.nat_unit _)
  intro p _ _ hp he
  obtain ⟨i,hi⟩ := hc.marks p he
  refine ⟨⟨D.marked i,(D.marked_detected i).1,hi,fun k => ?_⟩,h p hp ⟨i,hi⟩⟩
  change D.marked i ∣ D.δ k (D.marked i)
  rw [D.δ_marked]
  split <;> simp

abbrev operators (V : D.Actions r) := D.calculus.rowOps V D.regular_ring

theorem gauge {c : D.Ring} {V : D.Actions r} {B : Ordinary j r} {π : Fin j → Fraction (n+a)}
    (hc : D.Support c) (hl : D.Linked B π c V) (hb : D.BoundaryLattices V) :
    ∃ (G : Gauge (D.operators V) (D.operators V).extended) (m : ℕ),
      ∀ t, G.rows t ∈ cleared D.Ring (D.mapRing (c^m)) := by
  obtain ⟨k,g,hg⟩ := CommonPower.family (fun y : Fin n × Fin r × Fin r => hl y.1 y.2.1 y.2.2)
  let T : Fin n → Matrix (Fin r) (Fin r) D.Ring := fun i a b => g (i,a,b)
  have he : V = rationalMatrix (c^k) T := by
    funext i b q
    exact (eq_div_iff (hc.pow k).map_ne).mpr ((mul_comm ..).trans (hg (i,b,q)).1.symm)
  rw [he] at hb ⊢
  have hp := D.places_of_boundary (hc.pow k) T hb
  obtain ⟨G,hG⟩ := D.calculus.detected_gauge D.regular_ring T (hc.detected.pow k) hp
  exact ⟨G,k*(r-1),by rw [pow_mul]; exact hG⟩

variable {D} {c : D.Ring} {t : D.Field}

/-- Local rational representatives of a gauge row and
all its logarithmic derivatives. -/
structure Realization (c : D.Ring) (t : D.Field) where
  q : Fraction (n+a)
  regular : ∀ᶠ x in 𝓝[A.good] D.center, q.regular x
  value : D.Link c t q.value
  log : ∀ i, D.Link c (D.calculus.diff i t) (A.logDeriv i q.value)

theorem realization (hc : D.Support c) {m : ℕ} (ht : InRing D.Ring (D.mapRing (c^m)*t)) :
    Nonempty (Realization c t) := by
  obtain ⟨u,hu⟩ := ht
  let v := c^m
  have hd := hc.pow m
  have he : t = D.mapRing u / D.mapRing v := (eq_div_iff hd.map_ne).mpr ((mul_comm ..).trans hu.symm)
  let p := D.repr u
  let q := D.repr v
  refine ⟨⟨p.quotient q,?_,?_,fun i => ?_⟩⟩
  · have hq := (D.trace_unit_iff _).mp hd.unit
    filter_upwards [(Fraction.regular_near (D.repr_regular u)).filter_mono nhdsWithin_le_nhds,hq] with x hx hy
    exact Fraction.regular_quotient hx hy
  · rw [he,Fraction.value_quotient]
    exact (Link.quotient hd (D.eval_repr u) (D.eval_repr v) dvd_rfl).of_pow
  · rw [he,Fraction.value_quotient]
    exact (Link.log_quotient hd (D.eval_repr u) (D.eval_repr v) (p.analytic (D.repr_regular u))
      (q.analytic (D.repr_regular v)) dvd_rfl i).of_pow

end SharpPeriods.AlgebraicChart.Affine.Disc