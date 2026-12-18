import Short.AnalyticFamily

/-! Differentiation of the total analytic family uses only analyticity of
the function on the positive ray. -/

noncomputable section
open AbelFormalization Set Function
namespace Short
set_option autoImplicit false
namespace AnalyticForm
variable {A : ℝ → ℝ} {n : ℕ} {f g : RealEuclideanFunction n}

theorem neg (hf : AnalyticForm A n f) : AnalyticForm A n (-f) :=
  (analyticFamily_geometric A).neg_mem hf

theorem sum {ι : Type*} (s : Finset ι) (t : ι → RealEuclideanFunction n)
    (h : ∀ i ∈ s, AnalyticForm A n (t i)) : AnalyticForm A n (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact .const 0
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The directional derivative in a fixed vector direction. -/
def dir (f : RealEuclideanFunction n) (v : RealEuclidean n) :
    RealEuclideanFunction n := fun x ↦ fderiv ℝ f x v

variable (hA : AnalyticOnNhd ℝ A (Ioi 0)) (v : RealEuclidean n)

theorem dir_affine (a : Aff n) : AnalyticForm A n (dir a v) := by
  refine (const (A := A) (a.linear v)).congr ?_
  funext x
  simp [dir, fderiv_realEuclideanAffineMap_apply]

theorem dir_const (c : ℝ) : AnalyticForm A n (dir (fun _ ↦ c) v) := by
  refine (const (A := A) 0).congr ?_
  funext x
  simp [dir]

include hA

theorem dir_add (hf : AnalyticForm A n f) (hg : AnalyticForm A n g)
    (hdf : AnalyticForm A n (dir f v)) (hdg : AnalyticForm A n (dir g v)) :
    AnalyticForm A n (dir (f + g) v) := by
  refine (hdf.add hdg).congr ?_
  funext x
  change _ = fderiv ℝ (f + g) x v
  rw [fderiv_add (hf.analytic hA x).differentiableAt (hg.analytic hA x).differentiableAt]
  rfl

theorem dir_mul (hf : AnalyticForm A n f) (hg : AnalyticForm A n g)
    (hdf : AnalyticForm A n (dir f v)) (hdg : AnalyticForm A n (dir g v)) :
    AnalyticForm A n (dir (f * g) v) := by
  refine ((hf.mul hdg).add (hg.mul hdf)).congr ?_
  funext x
  change _ = fderiv ℝ (f * g) x v
  rw [fderiv_mul (hf.analytic hA x).differentiableAt (hg.analytic hA x).differentiableAt]
  rfl

theorem dir_inv (hf : AnalyticForm A n f) (hn : ∀ x, f x ≠ 0)
    (hdf : AnalyticForm A n (dir f v)) : AnalyticForm A n (dir f⁻¹ v) := by
  have hp := (hf.mul hf).inv (fun x ↦ mul_ne_zero (hn x) (hn x))
  refine (hp.neg.mul hdf).congr ?_
  funext x
  have h : HasFDerivAt (fun y ↦ (f y)⁻¹) ((-(f x ^ 2)⁻¹) • fderiv ℝ f x) x :=
    (hasDerivAt_inv (hn x)).comp_hasFDerivAt x (hf.analytic hA x).differentiableAt.hasFDerivAt
  change -(f x * f x)⁻¹ * fderiv ℝ f x v = fderiv ℝ (fun y ↦ (f y)⁻¹) x v
  rw [h.fderiv, pow_two]
  rfl

theorem dir_smallRho (a : Aff n) : AnalyticForm A n (dir (smallRho ∘ a) v) := by
  have h := affine (A := A) a
  have hd := dir_affine (A := A) v a
  have hc := const (n := n) (A := A) 1
  have hq := hc.add (h.mul h)
  have hqd := dir_add hA v hc (h.mul h) (dir_const v 1) (dir_mul hA v h h hd hd)
  let g : RealEuclideanFunction n := fun x ↦ 1 + a x * a x
  change AnalyticForm A n g at hq
  change AnalyticForm A n (dir g v) at hqd
  have hn : ∀ x, g x ≠ 0 := by
    intro x
    dsimp [g]
    rw [← pow_two]
    positivity
  have heq : smallRho ∘ a = (a : RealEuclideanFunction n) * g⁻¹ := by
    funext x
    simp [g, smallRho, pow_two, div_eq_mul_inv]
  rw [heq]
  exact dir_mul hA v h (hq.inv hn) hd (dir_inv hA v hq hn hqd)

theorem dir_jet (r : ℕ) (a : Aff n) : AnalyticForm A n (dir (Cr A r ∘ a) v) := by
  refine (((const (2 * a.linear v)).mul (affine a)).mul (jet (r+1) a)).congr ?_
  funext x
  have h₁ : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * a x) (a x) := by
    simpa only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one] using
      (hasDerivAt_pow 2 (a x)).const_add 1
  have h₂ : HasDerivAt (iteratedDeriv r A)
      (iteratedDeriv (r+1) A (1 + (a x)^2)) (1 + (a x)^2) := by
    rw [iteratedDeriv_succ]
    apply DifferentiableAt.hasDerivAt
    rw [iteratedDeriv_eq_iterate]
    have hz : 0 < 1 + (a x)^2 := by positivity
    exact ((hA.iterated_deriv r) _ hz).differentiableAt
  have h₃ : HasDerivAt (Cr A r) (Cr A (r+1) (a x) * (2 * a x)) (a x) :=
    h₂.comp (a x) h₁
  have hd := h₃.comp_hasFDerivAt x (analyticAt_realEuclideanAffineMap a x).differentiableAt.hasFDerivAt
  change (2 * a.linear v * a x) * Cr A (r+1) (a x) = fderiv ℝ (Cr A r ∘ a) x v
  rw [hd.fderiv]
  change _ = (Cr A (r+1) (a x) * (2 * a x)) * fderiv ℝ a x v
  rw [fderiv_realEuclideanAffineMap_apply]
  ring

theorem dir_box {m : ℕ} (h : RealEuclideanFunction m)
    (hh : AnalyticOnNhd ℝ h (cube m)) (a : Fin m → Aff n) :
    AnalyticForm A n (dir (h ∘ boxInput a) v) := by
  let H := boxInput a
  let c : Fin m → RealEuclideanFunction m := fun i y ↦ fderiv ℝ h y (Pi.single i 1)
  have hc : ∀ i, AnalyticOnNhd ℝ (c i) (cube m) := by
    intro i y hy
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : RealEuclidean m)).analyticAt
      (fderiv ℝ h y)).fun_comp (hh y hy).fderiv
  let t : Fin m → RealEuclideanFunction n := fun i ↦
    dir (smallRho ∘ a i) v * (c i ∘ H)
  have ht : ∀ i ∈ Finset.univ, AnalyticForm A n (t i) := fun i _ ↦
    (dir_smallRho hA v (a i)).mul (box (c i) (hc i) a)
  refine (sum _ _ ht).congr ?_
  funext x
  have hd : DifferentiableAt ℝ H x := (boxInput_analytic a x).differentiableAt
  have hh' : DifferentiableAt ℝ h (H x) := (hh _ (boxInput_mem a x)).differentiableAt
  change _ = fderiv ℝ (h ∘ H) x v
  rw [fderiv_comp x hh' hd]
  simp only [ContinuousLinearMap.comp_apply, Finset.sum_apply]
  let D := fderiv ℝ h (H x)
  let w := fderiv ℝ H x v
  change (∑ i, t i x) = D w
  rw [← Finset.univ_sum_single w, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Pi.single i (w i) = w i • Pi.single i (1 : ℝ) := by
    ext k
    by_cases hki : k = i <;> simp [hki]
  rw [hi, map_smul]
  change fderiv ℝ (fun y ↦ H y i) x v * _ = w i * _
  rw [fderiv_apply hd i]
  rfl

theorem dir_mem (hf : AnalyticForm A n f) : AnalyticForm A n (dir f v) := by
  induction hf with
  | const c => exact dir_const _ c
  | affine a => exact dir_affine _ a
  | jet r a => exact dir_jet hA v r a
  | box h hh a => exact dir_box hA v h hh a
  | add hf hg ih ih' => exact dir_add hA v hf hg ih ih'
  | mul hf hg ih ih' => exact dir_mul hA v hf hg ih ih'
  | inv hf hn ih => exact dir_inv hA v hf hn ih

end AnalyticForm

theorem analyticFamily_derivative {A : ℝ → ℝ} (hA : AnalyticOnNhd ℝ A (Ioi 0)) :
    IsCoordinateDerivativeClosedFunctionFamily (analyticFamily A) :=
  fun _ _ hf i ↦ AnalyticForm.dir_mem hA (Pi.single i 1) hf

end Short
