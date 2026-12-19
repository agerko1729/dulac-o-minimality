module

public import SharpLN.ChartMember

/-!
# Testing the original cell inside its extension

On the real extended cell, two strict polynomial
inequalities per fiber suffice. Their coefficients can
depend on the extension ratio.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

noncomputable section

variable {n : ℕ} {δ : ℝ} {z : Space n} {y : ℂ}

def Fiber.check (F : Fiber n) (z : Space n) (y : ℂ) : Bool → ℂ :=
  match F with
  | .point => fun _ => 1
  | .disc a => fun b => if b then a^2 - y^2 else 1
  | .punctured a => fun b => if b then (a z)^2 - y^2 else 1
  | .annulus a b => fun t => if t then (b z)^2 - y^2 else y^2 - (a z)^2

def Cell.check : {n : ℕ} → Cell n → Space n → Fin n → Bool → ℂ
  | _, .nil, _ => Fin.elim0
  | _, .snoc C F, x => Fin.snoc (C.check (Fin.init x)) (F.check (Fin.init x) (x (Fin.last _)))

theorem Fiber.realAt_of_extend (F : Fiber n) (hp : 0 < δ) (h : (F.extend δ).realAt z) : F.realAt z := by
  have hc : (δ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hu (w : ℂ) (h : (w / (δ : ℂ)).im = 0) : w.im = 0 := by
    rw [← div_mul_cancel₀ w hc]
    simp [h]
  cases F with
  | point => exact trivial
  | disc => exact hu _ h
  | punctured => exact hu _ h
  | annulus =>
    refine ⟨?_, hu _ h.2⟩
    simpa [hp.ne'] using h.1

theorem squares_pos {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    0 < (a^2 - b^2).re ↔ ‖b‖ < ‖a‖ := by
  have he (z : ℂ) (hz : z.im = 0) : (z^2).re = ‖z‖^2 := by
    rw [Complex.sq_norm]
    simp [pow_two, Complex.normSq_apply, hz]
  rw [Complex.sub_re, he _ ha, he _ hb, sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem Fiber.check_real (F : Fiber n) (hr : F.realAt z) (hy : y.im = 0) (b : Bool) :
    (F.check z y b).im = 0 := by
  cases F <;> cases b <;> simp_all [Fiber.realAt, Fiber.check, pow_two]

theorem Fiber.check_pos (F : Fiber n) (hr : F.realAt z) (hy : y.im = 0)
    (hx : (F.extend δ).contains z y) :
    (∀ b, 0 < (F.check z y b).re) ↔ F.contains z y := by
  cases F with
  | point => exact iff_of_true (by simp [check]) hx
  | disc a =>
    exact ⟨fun h => (squares_pos hr hy).mp (h true),
      fun h b => by cases b; exact zero_lt_one; exact (squares_pos hr hy).mpr h⟩
  | punctured a =>
    exact ⟨fun h => ⟨hx.1, (squares_pos hr hy).mp (h true)⟩,
      fun h b => by cases b; exact zero_lt_one; exact (squares_pos hr hy).mpr h.2⟩
  | annulus a b =>
    refine ⟨fun h => ⟨(squares_pos hy hr.1).mp (h false), (squares_pos hr.2 hy).mp (h true)⟩, ?_⟩
    intro h i
    cases i with
    | false => exact (squares_pos hy hr.1).mpr h.1
    | true => exact (squares_pos hr.2 hy).mpr h.2

theorem Cell.checks (C : Cell n) (hp : 0 < δ) (hr : (C.extend δ).real)
    (hz : z ∈ (C.extend δ).domain) (hz' : C.realPart z) :
    (∀ i b, (C.check z i b).im = 0) ∧ ((∀ i b, 0 < (C.check z i b).re) ↔ z ∈ C.domain) := by
  induction C with
  | nil => exact ⟨fun i => i.elim0, iff_of_true (fun i => i.elim0) (Set.mem_univ _)⟩
  | @snoc m C F ih =>
    obtain ⟨hi, he⟩ := ih hr.1 hz.1 hz'.1
    have ht := (C.realPart_extend δ _).mpr hz'.1
    have hf : F.realAt (Fin.init z) := by
      apply F.realAt_of_extend hp
      have h := hr.2 _ ((C.extend δ).in_realDomain ht hz.1)
      rwa [(C.extend δ).lift_realPart ht] at h
    have hx := F.check_pos hf hz'.2.1 hz.2
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [check, Fin.snoc_last] using F.check_real hf hz'.2.1
      · simpa only [check, Fin.snoc_castSucc] using hi j
    · intro h
      exact ⟨he.mp (fun i => by simpa only [check, Fin.snoc_castSucc] using h i.castSucc),
        hx.mp (by simpa only [check, Fin.snoc_last] using h (Fin.last m))⟩
    · intro h i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [check, Fin.snoc_last] using hx.mpr h.2
      · simpa only [check, Fin.snoc_castSucc] using he.mpr h.1 j

end

end SharpLN.LN
