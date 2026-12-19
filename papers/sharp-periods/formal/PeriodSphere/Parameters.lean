module

public import PeriodSphere.Rings

@[expose] public section

/-!
# Evaluating regular functions at complex points over a given parameter
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open MvPolynomial

variable {a : ℕ} {R S : Type} [CommRing R] [CommRing S]
  [Algebra (SlotRing a) R] [Algebra (SlotRing a) S] [Algebra R S] [IsScalarTower (SlotRing a) R S]

def Over (s : CSpace a) (f : R →+* ℂ) := f.comp (algebraMap (SlotRing a) R) = eval s

theorem over_iff (s : CSpace a) (g : S →+* ℂ) :
    Over s (g.comp (algebraMap R S)) ↔ Over s g := by
  rw [Over,Over,RingHom.comp_assoc,← IsScalarTower.algebraMap_eq]

theorem Over.coefficient [Algebra ℂ R] [IsScalarTower ℂ (SlotRing a) R] {s : CSpace a}
    {f : R →+* ℂ} (h : Over s f) : f.comp (algebraMap ℂ R) = RingHom.id ℂ := by
  rw [IsScalarTower.algebraMap_eq ℂ (SlotRing a) R,← RingHom.comp_assoc,h]
  ext c
  exact eval_C c

theorem Over.slot {s : CSpace a} {f : R →+* ℂ} (h : Over s f) (i : Fin a) :
    f (algebraMap (SlotRing a) R (X i)) = s i :=
  (DFunLike.congr_fun h (X i)).trans (eval_X i)

namespace System

variable {n q : ℕ} (P : System a n q) {s : CSpace a} {f : SphereRing a n →+* ℂ}

theorem eval_baseDen (h : Over s f) (j : Fin q) :
    f (P.baseDen j) = P.denom s (f ∘ yGen a n) j := by
  have hu : f ∘ baseValue a n = Sum.elim s (f ∘ yGen a n) := by
    funext i
    cases i with
    | inl i => exact h.slot i
    | inr i => rfl
  rw [baseDen,aeval_def,eval₂_comp_left,h.coefficient,hu,eval₂_id]
  rfl

def restrictOpen (f : P.CoverRing →+* ℂ) := f.comp (algebraMap P.OpenRing P.CoverRing)

def restrictBase (f : P.CoverRing →+* ℂ) :=
  (P.restrictOpen f).comp (algebraMap (SphereRing a n) P.OpenRing)

theorem restrict_iff (s : CSpace a) (f : P.CoverRing →+* ℂ) :
    Over s (P.restrictBase f) ↔ Over s f :=
  (over_iff s (P.restrictOpen f)).trans (over_iff s f)

def values (f : P.CoverRing →+* ℂ) : Point n q :=
  Fin.append ((P.restrictBase f) ∘ yGen a n) (f ∘ P.zGen)

@[simp] theorem Y_values (f : P.CoverRing →+* ℂ) : Y (P.values f) = (P.restrictBase f) ∘ yGen a n :=
  Y_append _ _

@[simp] theorem Z_values (f : P.CoverRing →+* ℂ) : Z (P.values f) = f ∘ P.zGen := Z_append _ _

def asElement (i : Variable a n q) : P.CoverRing :=
  Sum.elim (fun j => algebraMap P.OpenRing P.CoverRing
    (algebraMap (SphereRing a n) P.OpenRing (baseValue a n j))) P.zGen i

theorem eval_asElement {f : P.CoverRing →+* ℂ} (h : Over s f) (Q : MvPolynomial (Variable a n q) ℂ) :
    f (aeval P.asElement Q) = eval (assign s (P.values f)) Q := by
  have he : f ∘ P.asElement = assign s (P.values f) := by
    funext i
    simp only [assign,Y_values,Z_values]
    rcases i with ((i|i)|i)
    · exact ((P.restrict_iff _ _).mpr h).slot i
    · rfl
    · rfl
  rw [aeval_def,eval₂_comp_left,h.coefficient,he,eval₂_id]

end System
end SharpPeriods.Sphere
