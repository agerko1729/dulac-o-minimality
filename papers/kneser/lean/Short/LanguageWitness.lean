import Short.AnalyticFamily

/-! Two positive arguments with prescribed difference recover exp(x)
as a quotient. Two applications of exp then recover the original A
on the entire real line. -/

noncomputable section
open AbelFormalization Set Function
namespace Short
set_option autoImplicit false

variable {A : ℝ → ℝ} (hinj : Injective A) (heq : ∀ x, A (Real.exp x) = A x + 1)

def ExpWitness (A : ℝ → ℝ) (x y : ℝ) (w : RealEuclidean 4) : Prop :=
  x = w 0 ^ 2 - w 1 ^ 2 ∧
    C0 A (w 2) = C0 A (w 0) + 1 ∧ C0 A (w 3) = C0 A (w 1) + 1 ∧
    y * (1 + w 3 ^ 2) = 1 + w 2 ^ 2

def InvWitness (A : ℝ → ℝ) (s x : ℝ) (w : RealEuclidean 2) : Prop :=
  w 0 = Real.exp x ∧ 1 + w 1 ^ 2 = Real.exp (w 0) ∧ C0 A (w 1) = s + 2

theorem exists_sq_exp (z : ℝ) (hz : 0 ≤ z) : ∃ v : ℝ, 1 + v^2 = Real.exp z := by
  have h : 0 ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
  exact ⟨Real.sqrt (Real.exp z - 1), by rw [Real.sq_sqrt h]; ring⟩

include hinj heq in
theorem exp_witness_iff (x y : ℝ) : y = Real.exp x ↔ ∃ w, ExpWitness A x y w := by
  have hiff (t u : ℝ) : C0 A t = C0 A u + 1 ↔ 1 + t^2 = Real.exp (1 + u^2) := by
    unfold C0
    rw [← heq]
    exact hinj.eq_iff
  have he (u v : ℝ) (hx : x = u^2 - v^2) :
      Real.exp x * Real.exp (1 + v^2) = Real.exp (1 + u^2) := by
    rw [← Real.exp_add, hx]
    congr 1
    ring
  constructor
  · intro hy
    let u := (x+1)/2
    let v := (x-1)/2
    have hx : x = u^2-v^2 := by dsimp [u, v]; ring
    obtain ⟨t, ht⟩ := exists_sq_exp (1+u^2) (by positivity)
    obtain ⟨z, hz⟩ := exists_sq_exp (1+v^2) (by positivity)
    refine ⟨![u,v,t,z], hx, (hiff _ _).mpr ht, (hiff _ _).mpr hz, ?_⟩
    change y * (1 + z^2) = 1 + t^2
    rw [hy, ht, hz]
    exact he u v hx
  · rintro ⟨w, hx, ht, hz, hw⟩
    rw [(hiff _ _).mp hz, (hiff _ _).mp ht] at hw
    exact mul_right_cancel₀ (Real.exp_ne_zero _) (hw.trans (he _ _ hx).symm)

include heq in
theorem inverse_witness_iff (s x : ℝ) : A x = s ↔ ∃ w, InvWitness A s x w := by
  have h (u : ℝ) (hu : 1 + u^2 = Real.exp (Real.exp x)) :
      C0 A u = A x + 2 := by
    rw [C0, hu, heq, heq]
    ring
  constructor
  · intro hs
    obtain ⟨u, hu⟩ := exists_sq_exp (Real.exp x) (Real.exp_pos x).le
    exact ⟨![Real.exp x,u], rfl, hu, (h u hu).trans (by rw [hs])⟩
  · rintro ⟨w, h₁, h₂, h₃⟩
    rw [h₁] at h₂
    rw [h _ h₂] at h₃
    linarith

/-- Every cube point, including its boundary, has real preimages. -/
theorem box_witness_iff {d : ℕ} (h : RealEuclideanFunction d) (x : RealEuclidean d) (y : ℝ) :
    (x ∈ cube d ∧ y = h x) ↔ ∃ w : RealEuclidean d,
      (∀ i, x i = rho (w i)) ∧ y = h (fun i ↦ rho (w i)) := by
  constructor
  · rintro ⟨hx, hy⟩
    have hw (i : Fin d) : x i ∈ Set.range rho := by
      rw [rho_range]
      exact ⟨hx.1 i, hx.2 i⟩
    choose w hw' using hw
    have hh : x = fun i ↦ rho (w i) := funext fun i ↦ (hw' i).symm
    exact ⟨w, fun i ↦ (hw' i).symm, hy.trans (congrArg h hh)⟩
  · rintro ⟨w, hw, hy⟩
    have hmem (i : Fin d) : x i ∈ Icc (-1 : ℝ) 1 := by
      rw [← rho_range]
      exact ⟨w i, (hw i).symm⟩
    exact ⟨⟨fun i ↦ (hmem i).1, fun i ↦ (hmem i).2⟩,
      hy.trans (congrArg h (funext hw).symm)⟩

end Short
