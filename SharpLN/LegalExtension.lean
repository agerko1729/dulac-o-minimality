module

public import SharpLN.UnscaledExtension
public import SharpLN.RealContinuation

/-!
# Definition 8 in terms of the unscaled LN radii

A choice of continued radii supplies the values of the original
radius symbols throughout the enlarged prefixes. The definition
below requires the unscaled functions to be log-Noetherian and
ordered on those prefixes. The induced nominal and enlarged cells
are then both log-Noetherian.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

noncomputable section

variable {n c k : ℕ} {B : Cell n} {F : Fiber n} {δ : ℝ} {f : Space n → ℂ}

def Fiber.radiiLN (F : Fiber n) (B : Cell n) : Prop := match F with
  | .point => True
  | .disc r => Representable B (fun _ => r)
  | .punctured r => Representable B r
  | .annulus l r => Representable B l ∧ Representable B r

theorem Fiber.radiiLN_iff (u : ℕ) : F.radiiLN B ↔ ∃ v, F.budget B u v := by
  cases F with
  | point => exact ⟨fun _ => ⟨0,trivial⟩,fun _ => trivial⟩
  | disc | punctured =>
    exact ⟨fun h => Representable.budget h u,fun ⟨_,h⟩ => FunctionBudget.representable h⟩
  | annulus l r =>
    constructor
    · intro h
      obtain ⟨i,hi⟩ := h.1.budget u
      obtain ⟨j,hj⟩ := h.2.budget u
      exact ⟨i+j,i,j,hi,hj,le_rfl⟩
    · rintro ⟨_,_,_,hi,hj,_⟩
      exact ⟨hi.representable,hj.representable⟩

theorem Representable.mul_iff {a : ℂ} (ha : a ≠ 0) :
    Representable B (fun z => a * f z) ↔ Representable B f := by
  constructor
  · intro h
    exact (h.const_mul a⁻¹).congr (fun z _ => by simp [ha])
  · exact fun h => h.const_mul a

theorem Fiber.radiiLN_extend (hp : 0 < δ) : (F.extend δ).radiiLN B ↔ F.radiiLN B := by
  have hd : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have h (g : Space n → ℂ) : Representable B (fun z => g z / (δ : ℂ)) ↔ Representable B g := by
    rw [show (fun z => g z / (δ : ℂ)) = (fun z => (δ : ℂ)⁻¹ * g z) by ext; simp [div_eq_mul_inv,mul_comm]]
    exact Representable.mul_iff (inv_ne_zero hd)
  cases F with
  | point => rfl
  | disc r => exact h (fun _ => r)
  | punctured r => exact h r
  | annulus l r => exact and_congr (Representable.mul_iff hd) (h r)

theorem Fiber.radiiLN_restrict (hp : 0 < δ) (hq : δ ≤ 1) (h : F.radiiLN (B.extend δ)) :
    F.radiiLN B := by
  cases F with
  | point => exact trivial
  | disc | punctured => exact Representable.onOriginal h hp hq
  | annulus => exact ⟨h.1.onOriginal hp hq,h.2.onOriginal hp hq⟩

theorem Fiber.ordered_extend (hp : 0 < δ) (hq : δ ≤ 1) {z : Space n} (h : F.orderedAt z) :
    (F.extend δ).orderedAt z := by
  have hd : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  cases F with
  | point => exact trivial
  | disc | punctured => exact div_ne_zero h hd
  | annulus l r =>
    change 0 < ‖(δ : ℂ) * l z‖ ∧ ‖(δ : ℂ) * l z‖ < ‖r z / (δ : ℂ)‖
    simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact ⟨mul_pos hp h.1,
      (mul_le_of_le_one_left h.1.le hq).trans_lt (h.2.trans_le
        ((le_div_iff₀ hp).mpr (mul_le_of_le_one_right (norm_nonneg _) hq)))⟩

def Cell.admissibleExtension : {n : ℕ} → Cell n → ℝ → Prop
  | _, .nil, _ => True
  | _, .snoc B F, δ => B.admissibleExtension δ ∧
    (∀ z ∈ (B.extend δ).domain, F.orderedAt z) ∧ F.radiiLN (B.extend δ)

theorem Cell.admissibleExtension_iff (hp : 0 < δ) (hq : δ ≤ 1) :
    B.admissibleExtension δ ↔ B.orderedOnExtension δ ∧ ∃ c, (B.extend δ).budget c := by
  induction B with
  | nil => exact ⟨fun _ => ⟨trivial,1,le_rfl⟩,fun _ => trivial⟩
  | snoc B F ih =>
    constructor
    · rintro ⟨hb,ho,hf⟩
      obtain ⟨ho',u,hu⟩ := ih.mp hb
      obtain ⟨v,hv⟩ := (Fiber.radiiLN_iff u).mp ((Fiber.radiiLN_extend hp).mpr hf)
      exact ⟨⟨ho',ho⟩,1+u+v,fun z hz => Fiber.ordered_extend hp hq (ho z hz),u,v,hu,hv,le_rfl⟩
    · rintro ⟨⟨ho',ho⟩,_,_,u,v,hu,hv,_⟩
      exact ⟨ih.mpr ⟨ho',u,hu⟩,ho,(Fiber.radiiLN_extend hp).mp ((Fiber.radiiLN_iff u).mpr ⟨v,hv⟩)⟩

theorem Cell.nominal_budget (hp : 0 < δ) (hq : δ ≤ 1) (h : B.admissibleExtension δ) :
    ∃ c, B.budget c := by
  induction B with
  | nil => exact ⟨1,le_rfl⟩
  | snoc B F ih =>
    obtain ⟨u,hu⟩ := ih h.1
    obtain ⟨v,hv⟩ := (Fiber.radiiLN_iff u).mp (Fiber.radiiLN_restrict hp hq h.2.2)
    exact ⟨1+u+v,fun z hz => h.2.1 z (B.domain_subset_extend hp hq hz),u,v,hu,hv,le_rfl⟩

/-- The real graphs of §6, without a numerical format bound. -/
structure LegalGraph (B : Cell n) (δ : ℝ) (f : Space n → ℂ) : Prop where
  pos : 0 < δ
  lt : δ < 1
  admissible : B.admissibleExtension δ
  real : (B.extend δ).real
  image : ∀ x ∈ (B.extend δ).realDomain, (f (liftReal x)).im = 0
  value : Representable (B.extend δ) f

theorem legalGraph_iff : LegalGraph B δ f ↔ ∃ k, GraphBudget B δ f k := by
  constructor
  · intro h
    obtain ⟨ho,c,hc⟩ := (Cell.admissibleExtension_iff h.pos h.lt.le).mp h.admissible
    obtain ⟨t,ht⟩ := h.value.budget c
    obtain ⟨k,hk⟩ := exists_nat_ge ((t : ℝ) + 1/(1-δ))
    exact ⟨k,h.pos,h.lt,ho,h.real,h.image,c,t,hc,ht,hk⟩
  · rintro ⟨_,hp,hq,ho,hr,hf,c,t,hc,ht,_⟩
    exact ⟨hp,hq,(Cell.admissibleExtension_iff hp hq.le).mpr ⟨ho,c,hc⟩,hr,hf,ht.representable⟩

end

end SharpLN.LN
