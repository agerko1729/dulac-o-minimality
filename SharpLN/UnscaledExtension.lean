module

public import SharpLN.LogNoetherian

/-!
# Unscaled radii throughout a log-Noetherian extension

Definition 8 also requires the original radius functions to be
log-Noetherian on the extended base. The scaled presentations
already imply this. Restriction to the original cell multiplies
each disc derivative by the constant δ. The other derivatives
are unchanged. No cost inequality for the nominal cell is used.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

open Set MvPolynomial

noncomputable section

variable {n N c k : ℕ} {B : Cell n} {F : Fiber n} {δ : ℝ} {f : Space n → ℂ}

def Cell.restrictFactor : {n : ℕ} → Cell n → ℝ → Fin n → ℂ
  | _, .nil, _ => Fin.elim0
  | _, .snoc B F, δ => Fin.snoc (B.restrictFactor δ) (match F with | .disc _ => (δ : ℂ) | _ => 1)

theorem Cell.frame_restrict (B : Cell n) (hp : 0 < δ) (z : Space n) (i : Fin n) :
    B.frame z i = B.restrictFactor δ i * (B.extend δ).frame z i := by
  induction B with
  | nil => exact i.elim0
  | snoc B F ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [frame,extend,restrictFactor,Fin.snoc_last]
      have hd : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      cases F <;> simp [Fiber.weight,Fiber.extend,hd,mul_div_cancel₀]
    · simpa only [frame,extend,restrictFactor,Fin.snoc_castSucc] using ih (Fin.init z) j

def Chain.onOriginal (G : Chain (B.extend δ) N) (hp : 0 < δ) (hq : δ ≤ 1) : Chain B N where
  value := G.value
  rule i j := C (B.restrictFactor δ j) * G.rule i j
  supBound := G.supBound
  sup_nonneg := G.sup_nonneg
  bounded z hz := G.bounded z (B.domain_subset_extend hp hq hz)
  analytic z hz := G.analytic z (B.domain_subset_extend hp hq hz)
  eqn z hz i j := by
    rw [B.frame_restrict hp z j,mul_assoc,G.eqn z (B.domain_subset_extend hp hq hz),eval_mul,eval_C]

/-- A presentation with no quantitative bound. A singleton zero
chain suffices for constant functions. -/
def Representable (B : Cell n) (f : Space n → ℂ) : Prop :=
  ∃ (N : ℕ) (_ : 0 < N) (G : Chain B N) (p : MvPolynomial (Fin N) ℂ),
    ∀ z ∈ B.domain, f z = eval (G.value z) p

theorem Representable.of_constant {r : ℂ} (h : ∀ z ∈ B.domain, f z = r) : Representable B f := by
  let G : Chain B 1 := {
    value := fun _ _ => 0
    rule := fun _ _ => 0
    supBound := 0
    sup_nonneg := le_rfl
    bounded := by simp
    analytic := fun _ _ _ => analyticAt_const
    eqn := by simp }
  exact ⟨1,by decide,G,C r,fun z hz => (h z hz).trans (eval_C _).symm⟩

theorem FunctionBudget.representable (h : FunctionBudget B c f k) : Representable B f := by
  by_cases hn : n = 0
  · subst n
    exact Representable.of_constant (r := f 0) (fun z _ => congrArg f (Subsingleton.elim z 0))
  rw [FunctionBudget,ite_eq_right hn] at h
  obtain ⟨N,G,p,he,_⟩ := h
  cases N with
  | zero =>
    exact Representable.of_constant (r := eval 0 p) (fun z hz => by
      rw [he z hz,show G.value z = 0 from Subsingleton.elim _ _])
  | succ N => exact ⟨_,Nat.succ_pos N,G,p,he⟩

theorem Representable.budget (h : Representable B f) (u : ℕ) : ∃ v, FunctionBudget B u f v := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨v,hv⟩ := exists_nat_ge ‖f 0‖
    exact ⟨v,fun z _ => by rwa [show z = 0 from Subsingleton.elim _ _]⟩
  obtain ⟨N,_,G,p,he⟩ := h
  obtain ⟨v,hv⟩ := exists_nat_ge ((u : ℝ)+G.weight+p.totalDegree+Polynomial.norm₁ p)
  refine ⟨v,?_⟩
  rw [FunctionBudget,ite_eq_right hn]
  exact ⟨N,G,p,he,hv⟩

theorem Representable.congr (h : Representable B f) {g : Space n → ℂ} (he : EqOn f g B.domain) :
    Representable B g := by
  obtain ⟨N,hN,G,p,h⟩ := h
  exact ⟨N,hN,G,p,fun z hz => (he hz).symm.trans (h z hz)⟩

theorem Representable.const_mul (h : Representable B f) (a : ℂ) :
    Representable B (fun z => a * f z) := by
  obtain ⟨N,hN,G,p,h⟩ := h
  exact ⟨N,hN,G,C a*p,fun z hz => by simp only [h z hz,eval_mul,eval_C]⟩

theorem Representable.onOriginal (h : Representable (B.extend δ) f) (hp : 0 < δ) (hq : δ ≤ 1) :
    Representable B f := by
  obtain ⟨N,hN,G,p,h⟩ := h
  exact ⟨N,hN,G.onOriginal hp hq,p,fun z hz => h z (B.domain_subset_extend hp hq hz)⟩

end

end SharpLN.LN
