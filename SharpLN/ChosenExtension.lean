module

public import SharpLN.LegalExtension

/-!
# Choosing representatives for a cell extension

A nominal cell and its extension can be given by different
functions. The radius continuations, with the scaling undone,
need agree with the original functions only on the appropriate
prefix. This choice preserves the nominal graph and gives
exactly the specified extended cell.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

open Set

noncomputable section

variable {n : ℕ} {B D : Cell n} {δ : ℝ} {f g : Space n → ℂ}

inductive Fiber.Agrees (U : Set (Space n)) : Fiber n → Fiber n → Prop
  | point : Agrees U .point .point
  | disc (r : ℂ) : Agrees U (.disc r) (.disc r)
  | punctured {a b : Space n → ℂ} : EqOn a b U → Agrees U (.punctured a) (.punctured b)
  | annulus {l r l' r' : Space n → ℂ} :
      EqOn l l' U → EqOn r r' U → Agrees U (.annulus l r) (.annulus l' r')

theorem Fiber.Agrees.contains {U : Set (Space n)} {F G : Fiber n}
    (h : F.Agrees U G) {z : Space n} (hz : z ∈ U) (t : ℂ) :
    F.contains z t ↔ G.contains z t := by
  cases h with
  | point | disc => rfl
  | punctured hr => simp only [Fiber.contains,hr hz]
  | annulus hl hr => simp only [Fiber.contains,hl hz,hr hz]

theorem Fiber.Agrees.positive {U : Set (Space n)} {F G : Fiber n}
    (h : F.Agrees U G) (t : ℝ) : F.positive t ↔ G.positive t := by cases h <;> rfl

inductive Cell.Agrees : {n : ℕ} → Cell n → Cell n → Prop
  | nil : Agrees .nil .nil
  | snoc {n : ℕ} {B D : Cell n} {F G : Fiber n} :
      Agrees B D → F.Agrees B.domain G → Agrees (B.snoc F) (D.snoc G)

theorem Cell.Agrees.domains (h : B.Agrees D) : B.domain = D.domain ∧ B.realDomain = D.realDomain := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @snoc n B D F G _ h ih =>
    constructor
    · ext z
      simp only [domain,mem_ofPred_eq,← ih.1]
      constructor
      · exact fun ⟨hx,ht⟩ => ⟨hx,(h.contains hx _).mp ht⟩
      · exact fun ⟨hx,ht⟩ => ⟨hx,(h.contains hx _).mpr ht⟩
    · ext z
      simp only [realDomain,mem_ofPred_eq,← ih.2,← h.positive]
      constructor
      · exact fun ⟨hx,ht,hu⟩ => ⟨hx,(h.contains (real_mem_domain B hx) _).mp ht,hu⟩
      · exact fun ⟨hx,ht,hu⟩ => ⟨hx,(h.contains (real_mem_domain B hx) _).mpr ht,hu⟩

theorem Cell.Agrees.graph_eq (h : B.Agrees D)
    (he : ∀ x ∈ B.realDomain, f (liftReal x) = g (liftReal x)) : graph B f = graph D g := by
  ext z
  simp only [graph,mem_ofPred_eq,← h.domains.2]
  constructor
  · exact fun ⟨hx,hy⟩ => ⟨hx,(he _ hx).symm.trans hy⟩
  · exact fun ⟨hx,hy⟩ => ⟨hx,(he _ hx).trans hy⟩

theorem Fiber.extend_inv (F : Fiber n) (hd : δ ≠ 0) : (F.extend δ⁻¹).extend δ = F := by
  have ht : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  cases F <;> simp [extend,ht]

theorem Cell.extend_inv (D : Cell n) (hd : δ ≠ 0) : (D.extend δ⁻¹).extend δ = D := by
  induction D with
  | nil => rfl
  | snoc B F ih => rw [extend,extend,ih,F.extend_inv hd]

/-- The outer expansion factor is λ = 1/δ. The graph charge
uses the inverse gap associated to δ. -/
theorem reciprocal_margin (hp : 0 < δ) (hq : δ < 1) :
    1 < δ⁻¹ ∧ 1/(1-δ) = 1 + 1/(δ⁻¹-1) := by
  have ha : 1 < δ⁻¹ := (one_lt_inv₀ hp).mpr hq
  refine ⟨ha,?_⟩
  field_simp
  ring

end

end SharpLN.LN
