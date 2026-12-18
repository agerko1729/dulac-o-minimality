module

public import SharpLN.ArityCosts
public import SharpLN.CollisionFrontiers
public import SharpLN.GraphExtrusions
public import SharpLN.ExhaustedWalls

@[expose] public section

/-!
# Polynomial bounds for compact operations (§§7–8)

The cost of the whole input family is charged in this
induction. At each stage one integer bounds the format
and the exponent of that input cost, as well as the
exponent in the count of pieces.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Filtration Set Arity

set_option autoImplicit false

noncomputable section

variable {H E U V : ℕ → ℕ} {f g b d e : ℕ}

def major (E U V : ℕ → ℕ) (f : ℕ) := 128 + E f + U f + V f + interExponent E f

theorem major_primrec (he : Primrec E) (hu : Primrec U) (hv : Primrec V) : Primrec (major E U V) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (.const _) he) hu) hv) (interExponent_primrec he)

theorem major_mono (he : Monotone E) (hu : Monotone U) (hv : Monotone V) : Monotone (major E U V) := by
  intro x y h
  have h₁ := he h
  have h₂ := hu h
  have h₃ := hv h
  have h₄ := he (show x+x ≤ y+y by omega)
  have hi : interExponent E x ≤ interExponent E y :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold major
  omega

structure Majorant (H E : ℕ → ℕ) : Prop where
  mono : Monotone H
  bounds : ∀ f, 128 + E f + interExponent E f ≤ H f

theorem common_majorant (he : Monotone E) (hu : Monotone U) (hv : Monotone V) :
    Majorant (major E U V) E :=
  ⟨major_mono he hu hv,fun f => by unfold major; omega⟩

namespace Majorant

theorem power (h : Majorant H E) (hb : 2 ≤ b) (hd : d ≤ b^f+7) (he : e ≤ H f) :
    d^e ≤ b^grow H f := by
  have hq : H f ≤ H (f+1) := h.mono (Nat.le_succ f)
  have h₁ : 8 ≤ b^3 := Nat.pow_le_pow_left hb 3
  have h₂ := Nat.mul_le_mul_left (b^f) h₁
  rw [← pow_add] at h₂
  have h₃ := index_le_power hb f
  have h₄ := Nat.pow_le_pow_left (show d ≤ b^(f+3) by omega) e
  rw [← pow_mul] at h₄
  exact h₄.trans (power_le hb (Nat.mul_le_mul (by omega) (by omega)))

theorem inter (h : Majorant H E) (hb : 2 ≤ b) (hf : f ≤ g) (hd : d ≤ b^g) :
    interDegree E f d ≤ b^grow H g := by
  have he := (h.bounds f).trans (h.mono hf)
  exact (inter_degree E f d).trans (h.power hb (by omega) (by omega))

theorem level (h : Majorant H E) (hb : 2 ≤ b) (hf : f ≤ g) (hd : d ≤ b^g) (he : e ≤ 3) :
    levelDegree E f d e ≤ b^grow H g := by
  have ht := (h.bounds f).trans (h.mono hf)
  exact h.power hb (by omega) (by omega)

theorem cylinder (h : Majorant H E) (hb : 2 ≤ b) (f : ℕ) :
    cylinderDegree (b^f) ≤ b^grow H f := by
  have he := h.bounds f
  exact (cylinder_degree _).trans (h.power hb (by omega) (by omega))

theorem pair (h : Majorant H E) (hb : 2 ≤ b) (f : ℕ) :
    productDegree (b^f) (b^f+b^f) ≤ b^grow H f := by
  have he := h.bounds f
  exact ((Nat.le_succ _).trans (product_degree _)).trans (h.power hb (by omega) (by omega))

theorem restrict (h : Majorant H E) (hb : 2 ≤ b) (f : ℕ) :
    restrictDegree E f (b^f) ≤ b^iter H f 2 := by
  have hg := grow_large H f
  exact h.inter hb (show f+f ≤ grow H f by omega) (h.cylinder hb f)

theorem extrusion (h : Majorant H E) (hb : 2 ≤ b) (f : ℕ) :
    extrudeDegree E f (b^f) ≤ b^iter H f 2 := by
  have hg := grow_large H f
  exact h.level hb (show f+f ≤ grow H f by omega) (h.cylinder hb f) (by omega)

theorem pullback (h : Majorant H E) (hb : 2 ≤ b) (f : ℕ) :
    levelDegree E (f+f) (productDegree (b^f) (b^f+b^f)) 3 ≤ b^iter H f 2 := by
  have hg := grow_large H f
  exact h.level hb (show f+f ≤ grow H f by omega) (h.pair hb f) le_rfl

theorem collisions (h : Majorant H E) (hb : 2 ≤ b) (f : ℕ) :
    b^f+collisionDegree E f (b^f) ≤ b^iter H f 5 := by
  have hg := grow_large H f
  have hF : collisionFormat f ≤ iter H f 2 :=
    le_trans (show collisionFormat f ≤ grow H f by unfold collisionFormat; omega) (grow_le _ _)
  have hD := h.restrict hb f
  have h₁ := h.level hb hF hD (show 2 ≤ 3 by omega)
  have h₂ : collisionDegree E f (b^f) ≤ b^iter H f 4 :=
    h.level hb (hF.trans (grow_le H _)) h₁ (by omega)
  have h₃ := power_le hb (iter_le H f 4)
  have h₄ := expand_linear H hb (iter H f 4)
  rw [show iter H f 5 = grow H (iter H f 4) from rfl]
  omega

end Majorant

end

end SharpLN.Presentation.CompactInduction
