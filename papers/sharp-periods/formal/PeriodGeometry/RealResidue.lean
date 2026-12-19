module

public import PeriodGeometry.Transverse
public import PeriodGeometry.Extension
public import PeriodGeometry.Quasi

@[expose] public section

/-!
# Monodromy eigenvalues from transverse boundary residues

Each eigenvalue of the right monodromy is the exponential
of a boundary eigenvalue of the regularized left action.
The two systems can have different ranks. In particular real
boundary spectra suffice for all the uniform sector estimates.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix Module SharpLN.LN SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Boxes

variable {n s l r m d B : ℕ}

theorem LeftCoefficients.analytic {H : ComplexSystem n m s d B 16}
    {A : Fin n → Space n → Mat l} (h : LeftCoefficients H A) (j : Fin n) (a b : Fin l) :
    AnalyticOnNhd ℂ (fun x => A j x a b) (polydisc n 16) := by
  intro x hx
  apply (H.analytic x hx (h.index j a b)).congr
  filter_upwards [Cover.disc_open.mem_nhds hx] with y hy
  exact (h.eqn y hy j a b).symm

namespace MonodromySolution

open Transverse

variable (Y : MonodromySolution n s l r 16) {H : ComplexSystem n m s d B 16}

def boundary (i : Fin s) := coefficient i Y 0

private theorem zero_mem : (0 : Space 1) ∈ polydisc 1 16 := fun _ => by simp

theorem boundary_analytic (h : LeftCoefficients H Y.left) (i : Fin s) (a b : Fin l) :
    AnalyticAt ℂ (fun z => coefficient i Y z a b) 0 := by
  have h0 : base Y.axes i 0 ∈ polydisc n 16 := base_mem _ _ (by norm_num) zero_mem
  have ha : AnalyticAt ℂ (base Y.axes i) 0 := update_analytic _ _ 0
  exact (h.analytic _ _ _ _ h0).comp ha

theorem scalar_bounds (h : LeftCoefficients H Y.left) {i : Fin s} {v : Fin r → ℂ} {a : ℂ}
    (he : Y.monodromy i *ᵥ v = a • v) (ha : a ≠ 0) :
    (scalarLog i Y v a he ha).Bounds B ⌈‖exponent a‖⌉₊ := by
  constructor
  · intro j z hz b c
    have hh := base_mem Y.axes i (by norm_num) hz
    change ‖Y.left _ (base Y.axes i z) b c‖ ≤ _
    rw [h.eqn _ hh]
    exact H.bound _ hh _
  · intro j b c
    change ‖(exponent a • (1 : Mat 1)) b c‖ ≤ _
    have e : c = b := Subsingleton.elim _ _
    simp only [e,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one]
    exact Nat.le_ceil _

/-- Full column rank at the base point alone suffices. -/
theorem boundary_spectrum (h : LeftCoefficients H Y.left)
    (hr : Function.Injective (Y.value 0).mulVec) (i : Fin s)
    {a : ℂ} (ha : (endo (Y.monodromy i)).HasEigenvalue a) :
    ∃ b, (endo (Y.boundary i)).HasEigenvalue b ∧ Complex.exp (turn*b) = a := by
  obtain ⟨v,hv,hn⟩ := ha.exists_hasEigenvector
  have he : Y.monodromy i *ᵥ v = a • v := End.mem_eigenspace_iff.mp hv
  have h0 : Y.value 0 *ᵥ v ≠ 0 := fun h => hn (hr (by simpa using h))
  have hne : a ≠ 0 := by
    intro e
    have hw : -Cover.circuit Y.axes i ∈ Cover.domain n s 16 := by
      apply (Cover.circuit_mem _ _).mp
      rw [neg_add_cancel]
      exact Horizontal.origin_mem (by norm_num)
    have hh := Y.generator _ hw i
    rw [neg_add_cancel] at hh
    apply h0
    rw [hh,← mulVec_mulVec,he,e,zero_smul,mulVec_zero]
  let Z := scalarLog i Y v a he hne
  have hz : (Z.value 0).col 0 ≠ 0 := by
    change Y.value (line Y.axes i 0) *ᵥ v ≠ 0
    rwa [line_zero]
  obtain ⟨t,ht⟩ := scalar_indicial Z (a := exponent a) rfl (Y.scalar_bounds h he hne)
    (Y.boundary_analytic h i) hz
  refine ⟨exponent a+t,ht,?_⟩
  refine Eq.trans ?_ (exp_exponent hne)
  exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨t,by unfold turn; ring⟩

def RealBoundary : Prop := ∀ i b, (endo (Y.boundary i)).HasEigenvalue b → b.im = 0

theorem realBoundary_circle (h : LeftCoefficients H Y.left)
    (hr : Function.Injective (Y.value 0).mulVec) (hb : Y.RealBoundary) (i : Fin s) :
    CircleSpectrum (Y.monodromy i) := by
  intro a ha
  obtain ⟨b,hb',rfl⟩ := Y.boundary_spectrum h hr i ha
  simp [Complex.norm_exp,turn,Complex.mul_re,hb _ _ hb']

end MonodromySolution

end SharpPeriods.Boxes

end

/-!
## Quasi-unipotence from the spectrum

If all eigenvalues are roots of unity, a common multiple of
their orders makes the matrix unipotent. On each primary
block its nilpotence exponent is bounded by the ambient rank.
-/

noncomputable section

set_option autoImplicit false

open Polynomial Matrix Module

namespace SharpPeriods.Exponential

variable {r : ℕ}

theorem nilpotent_eigenvalue {M : Mat r} (hn : IsNilpotent M)
    {a : ℂ} (ha : (endo M).HasEigenvalue a) : a = 0 := by
  obtain ⟨v,hv,h0⟩ := ha.exists_hasEigenvector
  have hm : M *ᵥ v = a • v := End.mem_eigenspace_iff.mp hv
  have hp (k : ℕ) : M^k *ᵥ v = a^k • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,hm,smul_smul,pow_succ]
  obtain ⟨k,hk⟩ := hn
  have he := hp k
  rw [hk,zero_mulVec] at he
  by_contra h
  exact pow_ne_zero k h ((smul_eq_zero.mp he.symm).resolve_right h0)

theorem power_unipotent {M : Mat r} {k : ℕ}
    (he : ∀ a, (endo M).HasEigenvalue a → a^k = 1) : (M^k - 1)^r = 0 := by
  apply eq_on_primary M
  intro a ha v hv
  have hd : X - C a ∣ (X : Poly)^k-1 := by
    have h := sub_dvd_pow_sub_pow (X : Poly) (C a) k
    simpa only [← C_pow,he a ha,C_1] using h
  have h := primary_killed hv (pow_dvd_pow_of_dvd hd r)
  simpa only [zero_mulVec,map_pow,map_sub,map_one,aeval_X] using h

theorem quasi_of_roots {M : Mat r} (he : ∀ a, (endo M).HasEigenvalue a → ∃ k : ℕ, k ≠ 0 ∧ a^k = 1) :
    QuasiUnipotent M := by
  classical
  obtain ⟨S,hS⟩ := eigenvalues M
  choose k hk he using fun i : {a // a ∈ S} => he i.val ((hS _).mp i.property)
  let K := ∏ i, k i
  have hn : K ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hk i)
  refine ⟨K,hn,r,power_unipotent fun a ha => ?_⟩
  let i : {a // a ∈ S} := ⟨a,(hS _).mpr ha⟩
  obtain ⟨t,ht⟩ := (Finset.dvd_prod_of_mem k (Finset.mem_univ i) : k i ∣ K)
  change K = k i * t at ht
  rw [ht,pow_mul,show a^(k i) = 1 from he i,one_pow]

theorem rational_phase (a : ℚ) : ∃ k : ℕ, k ≠ 0 ∧ Complex.exp (turn * (a : ℂ)) ^ k = 1 := by
  have he : (a.den : ℂ) * (a : ℂ) = (a.num : ℂ) := by
    rw [Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast a.den_nz)]
  refine ⟨a.den,a.den_nz,?_⟩
  rw [← Complex.exp_nat_mul,mul_left_comm,he]
  have h : Complex.exp (turn * (a.num : ℂ)) = Complex.exp 0 :=
    Complex.exp_eq_exp_iff_exists_int.mpr ⟨a.num,by simp [turn,mul_comm]⟩
  simpa only [Complex.exp_zero] using h

end SharpPeriods.Exponential

end

/-!
## Real and rational spectra in a rectangular presentation

The recovery identity on the inner polydisc already implies
full rank at the base point of the logarithmic cover. Real
boundary eigenvalues give unit-circle monodromy, rational ones
give quasi-unipotence, and nilpotent residues give unipotence.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes SharpPeriods.Boxes.Cover
open scoped Topology

namespace SharpPeriods.Horizontal.Presentation

variable {n s l r m d B : ℕ} {S : System n s r 16} (P : Presentation S l)

def Recovers (K : Rect r l) : Prop := ∀ z ∈ regularDisc n s 1, K * P.rows z = 1

theorem recover_origin {K : Rect r l} (hK : P.Recovers K) : K * P.rows (proj s 0) = 1 := by
  let u := proj s (0 : Space n)
  let z := fun t : ℝ => (t : ℂ) • u
  have h1 : z 1 = u := by simp [z]
  have hc : Continuous z := Complex.continuous_ofReal.smul continuous_const
  have hz {t} (ht : t ∈ Ioo (0 : ℝ) 1) : z t ∈ regularDisc n s 1 := by
    constructor
    · intro i
      by_cases hi : i.val < s
      · simpa [z,u,proj,hi,abs_of_pos ht.1] using ht.2
      · simp [z,u,proj,hi]
    · intro i hi
      simp [z,u,proj,hi,ht.1.ne']
  have hu : z 1 ∈ regularDisc n s 16 := by
    rw [h1]
    exact ⟨S.connection.origin,proj_regular _ _⟩
  have hcl : (1 : ℝ) ∈ closure (Ioo 0 1) := by rw [closure_Ioo (by norm_num)]; simp
  ext i j
  have ha : ContinuousAt (fun t => (K * P.rows (z t)) i j) 1 := by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ =>
      continuousAt_const.mul ((P.analytic _ hu k j).continuousAt.comp hc.continuousAt)
  have h := ha.continuousWithinAt.eq_const_of_mem_closure hcl
    (fun t ht => congrArg (fun M : Mat r => M i j) (hK (z t) (hz ht)))
  simpa only [h1] using h

theorem rank_origin {K : Rect r l} (hK : P.Recovers K) : Function.Injective (P.solution.value 0).mulVec := by
  have he : K * P.solution.value 0 = 1 := by
    change K * (P.rows (proj s 0) * S.normalized 0) = _
    rw [S.normalized_spec.2.2,Matrix.mul_one,P.recover_origin hK]
  intro a b h
  simpa only [mulVec_mulVec,he,one_mulVec] using congrArg (fun v => K *ᵥ v) h

/-- Evaluate one regularized coefficient at the transverse
boundary point, setting the other Euler variables to one. -/
def residue (i : Fin s) := P.left (Fin.castLE S.axes i) (Function.update (proj s 0) (Fin.castLE S.axes i) 0)

variable {K : Rect r l} (hK : P.Recovers K)
  {H : ComplexSystem n m s d B 16} (hc : LeftCoefficients H P.left)

include hK hc in
theorem boundary_eigenvalue {i : Fin s} {a : ℂ} (ha : (endo (S.monodromy i)).HasEigenvalue a) :
    ∃ b, (endo (P.residue i)).HasEigenvalue b ∧ Complex.exp (turn*b) = a :=
  P.solution.boundary_spectrum hc (P.rank_origin hK) i ha

include hK hc in
theorem circle_of_real (he : ∀ i b, (endo (P.residue i)).HasEigenvalue b → b.im = 0) :
    ∀ i, CircleSpectrum (S.monodromy i) :=
  P.solution.realBoundary_circle hc (P.rank_origin hK) he

include hK hc in
theorem quasi_of_rational {i : Fin s} (he : ∀ b, (endo (P.residue i)).HasEigenvalue b → ∃ q : ℚ, (q : ℂ) = b) :
    QuasiUnipotent (S.monodromy i) := by
  refine quasi_of_roots fun a ha => ?_
  obtain ⟨b,hb,rfl⟩ := P.boundary_eigenvalue hK hc ha
  obtain ⟨q,rfl⟩ := he b hb
  exact rational_phase q

include hK hc in
theorem unipotent_of_nilpotent {i : Fin s} (he : IsNilpotent (P.residue i)) :
    (S.monodromy i - 1)^r = 0 := by
  have h (a) (ha : (endo (S.monodromy i)).HasEigenvalue a) : a^1 = 1 := by
    obtain ⟨b,hb,rfl⟩ := P.boundary_eigenvalue hK hc ha
    simp [nilpotent_eigenvalue he hb]
  simpa only [pow_one] using power_unipotent h

end SharpPeriods.Horizontal.Presentation