import AbelFormalization.AbelGeometricFamily
import Mathlib.Topology.Order.IntermediateValue

/-!
Real analytic functions on a compact cube can be pulled back along a
rational map of the entire real line. The map factors through the interior
of the cube, so regular zeros lift to *open* restricted cylinders while the
analyticity assumption need only be made on the original closed cube.
-/

noncomputable section
open AbelFormalization Set Function
open scoped ContDiff
namespace Short
set_option autoImplicit false

def smallRho (x : ℝ) : ℝ := x / (1 + x ^ 2)
def cubic (v : ℝ) : ℝ := 3 * v - 4 * v ^ 3
def rho (x : ℝ) : ℝ := cubic (smallRho x)

theorem smallRho_open (x : ℝ) : -1 < smallRho x ∧ smallRho x < 1 := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  constructor
  · apply (lt_div_iff₀ hp).2
    nlinarith [sq_nonneg (x + 1)]
  · apply (div_lt_iff₀ hp).2
    nlinarith [sq_nonneg (x - 1)]

theorem cubic_maps {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    cubic x ∈ Icc (-1 : ℝ) 1 := by
  have h₁ : 0 ≤ (1 + x) * (1 - 2*x)^2 :=
    mul_nonneg (by linarith [hx.1]) (sq_nonneg _)
  have h₂ : 0 ≤ (1 - x) * (1 + 2*x)^2 :=
    mul_nonneg (by linarith [hx.2]) (sq_nonneg _)
  unfold cubic
  constructor <;> nlinarith

theorem smallRho_analytic (x : ℝ) : AnalyticAt ℝ smallRho x := by
  have h : AnalyticAt ℝ (fun t : ℝ ↦ 1 + t ^ 2) x := by fun_prop
  exact analyticAt_id.div h (by positivity)

theorem cubic_analytic (v : ℝ) : AnalyticAt ℝ cubic v := by
  unfold cubic
  fun_prop

theorem rho_range : Set.range rho = Icc (-1 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, rfl⟩
    exact cubic_maps ⟨(smallRho_open x).1.le, (smallRho_open x).2.le⟩
  · have hc : Continuous rho := continuous_iff_continuousAt.mpr fun x ↦
      ((cubic_analytic _).comp (f := smallRho) (smallRho_analytic x)).continuousAt
    have h₁ : rho (-1) = -1 := by norm_num [rho, cubic, smallRho]
    have h₂ : rho 1 = 1 := by norm_num [rho, cubic, smallRho]
    intro z hz
    have h := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc.continuousOn
    rw [h₁, h₂] at h
    obtain ⟨x, _, hx⟩ := h hz
    exact ⟨x, hx⟩

abbrev Aff (n : ℕ) := RealEuclidean n →ᵃ[ℝ] ℝ
abbrev cube (n : ℕ) := Set.Icc (-1 : RealEuclidean n) 1

def boxInput {n m : ℕ} (a : Fin m → Aff n) (x : RealEuclidean n) :
    RealEuclidean m := fun i ↦ smallRho (a i x)

theorem boxInput_mem {n m : ℕ} (a : Fin m → Aff n) (x : RealEuclidean n) :
    boxInput a x ∈ cube m :=
  ⟨fun i ↦ (smallRho_open (a i x)).1.le, fun i ↦ (smallRho_open (a i x)).2.le⟩

theorem boxInput_analytic {n m : ℕ} (a : Fin m → Aff n) (x : RealEuclidean n) :
    AnalyticAt ℝ (boxInput a) x :=
  AnalyticAt.pi fun i ↦ (smallRho_analytic (a i x)).comp
    (f := a i) (analyticAt_realEuclideanAffineMap (a i) x)

/-- Finite expressions in total smooth functions, with division allowed
only by functions that never vanish. -/
inductive AnalyticForm (A : ℝ → ℝ) (n : ℕ) : RealEuclideanFunction n → Prop
  | const (c : ℝ) : AnalyticForm A n (fun _ ↦ c)
  | affine (a : Aff n) : AnalyticForm A n a
  | jet (r : ℕ) (a : Aff n) : AnalyticForm A n (Cr A r ∘ a)
  | box {m : ℕ} (h : RealEuclideanFunction m) (hh : AnalyticOnNhd ℝ h (cube m))
      (a : Fin m → Aff n) : AnalyticForm A n (h ∘ boxInput a)
  | add {f g} : AnalyticForm A n f → AnalyticForm A n g → AnalyticForm A n (f + g)
  | mul {f g} : AnalyticForm A n f → AnalyticForm A n g → AnalyticForm A n (f * g)
  | inv {f} : AnalyticForm A n f → (∀ x, f x ≠ 0) → AnalyticForm A n f⁻¹

def analyticFamily (A : ℝ → ℝ) (n : ℕ) : Set (RealEuclideanFunction n) :=
  {f | AnalyticForm A n f}

namespace AnalyticForm
variable {A : ℝ → ℝ} {n : ℕ}

theorem congr {f g : RealEuclideanFunction n}
    (hf : AnalyticForm A n f) (h : f = g) : AnalyticForm A n g := h ▸ hf

theorem affine_comp {m : ℕ} {f : RealEuclideanFunction n}
    (hf : AnalyticForm A n f) (a : RealEuclidean m →ᵃ[ℝ] RealEuclidean n) :
    AnalyticForm A m (f ∘ a) := by
  induction hf with
  | const c => exact .const c
  | affine b => exact .affine (b.comp a)
  | jet r b => exact .jet r (b.comp a)
  | box h hh b => exact .box h hh (fun i ↦ (b i).comp a)
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'
  | inv _ h ih => exact ih.inv (fun x ↦ h (a x))

theorem polynomial (P : MvPolynomial (Fin n) ℝ) :
    AnalyticForm A n (fun x ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using (const (A := A) (n := n) c)
  | add p q hp hq =>
      refine (hp.add hq).congr ?_
      funext x
      simp
  | mul_X p i hp =>
      refine (hp.mul (affine (AffineMap.proj i))).congr ?_
      funext x
      simp

theorem jet_analytic (hA : AnalyticOnNhd ℝ A (Ioi 0)) (r : ℕ) (x : ℝ) :
    AnalyticAt ℝ (Cr A r) x := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  change AnalyticAt ℝ ((iteratedDeriv r A) ∘ (fun y : ℝ ↦ 1 + y ^ 2)) x
  rw [iteratedDeriv_eq_iterate]
  exact ((hA.iterated_deriv r) (1 + x ^ 2) hp).comp
    (f := fun y : ℝ ↦ 1 + y ^ 2) (by fun_prop)

theorem analytic {f : RealEuclideanFunction n}
    (hf : AnalyticForm A n f) (hA : AnalyticOnNhd ℝ A (Ioi 0)) (x : RealEuclidean n) :
    AnalyticAt ℝ f x := by
  induction hf with
  | const => exact analyticAt_const
  | affine a => exact analyticAt_realEuclideanAffineMap a x
  | jet r a =>
      exact (jet_analytic hA r (a x)).comp (f := a) (analyticAt_realEuclideanAffineMap a x)
  | box h hh a =>
      exact (hh _ (boxInput_mem a x)).comp (f := boxInput a) (boxInput_analytic a x)
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'
  | inv _ h ih => exact ih.inv (h x)

end AnalyticForm

theorem analyticFamily_geometric (A : ℝ → ℝ) :
    IsGeometricFunctionFamily (analyticFamily A) where
  add := AnalyticForm.add
  mul := AnalyticForm.mul
  inv := AnalyticForm.inv
  polynomial := AnalyticForm.polynomial
  affine_comp hf a := AnalyticForm.affine_comp hf a

theorem analyticFamily_smooth {A : ℝ → ℝ} (hA : AnalyticOnNhd ℝ A (Ioi 0)) :
    IsEverywhereSmoothFunctionFamily (analyticFamily A) := by
  intro n f hf
  have h : AnalyticOnNhd ℝ f Set.univ := fun x _ ↦ AnalyticForm.analytic hf hA x
  exact h.contDiff

theorem analyticFamily_C0 (A : ℝ → ℝ) :
    (fun x : RealEuclidean 1 ↦ C0 A (x 0)) ∈ analyticFamily A 1 := by
  rw [← Cr_zero A]
  exact AnalyticForm.jet 0 firstCoordinateAffine

theorem analyticFamily_box (A : ℝ → ℝ) {n : ℕ} (h : RealEuclideanFunction n)
    (hh : AnalyticOnNhd ℝ h (Set.Icc (-1) 1)) :
    (fun x : RealEuclidean n ↦ h (fun i ↦ rho (x i))) ∈ analyticFamily A n := by
  let g : RealEuclidean n → RealEuclidean n := fun x i ↦ cubic (x i)
  have hg : AnalyticOnNhd ℝ (h ∘ g) (cube n) := by
    intro x hx
    have h' : ∀ i, cubic (x i) ∈ Icc (-1 : ℝ) 1 := fun i ↦
      cubic_maps ⟨hx.1 i, hx.2 i⟩
    have hx' : g x ∈ cube n := ⟨fun i ↦ (h' i).1, fun i ↦ (h' i).2⟩
    apply (hh (g x) hx').comp (f := g)
    exact AnalyticAt.pi fun i ↦ (cubic_analytic _).comp
      (f := fun v : RealEuclidean n ↦ v i) ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt x)
  exact AnalyticForm.box (h ∘ g) hg (fun i ↦ AffineMap.proj i)

end Short
