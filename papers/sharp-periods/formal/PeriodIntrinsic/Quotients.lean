module

public import PeriodIntrinsic.Descriptions

@[expose] public section

/-!
# Rational coordinates with independently varying denominators
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating Counts

open Volumes hiding Fits
open Cycles.Size (Fits height)

variable {N j k l : ℕ} {Q : Set (RealSpace k)} {f : RealSpace k → RealSpace l}

theorem Describes.quotients {d : ℕ} (hd : Fits N j d) (p q : Fin l → RealSpace k → ℝ)
    (hp : ∀ i, Rep (p i) d) (hq : ∀ i, Rep (q i) d)
    (he : ∀ x ∈ Q, ∀ i, q i x ≠ 0 ∧ f x i = p i x / q i x) : Describes N (j+2) Q f := by
  let E := {z : RealSpace (k+l) | ∀ i, suffix z i * q i (initial z) = p i (initial z)}
  have hi : ∀ i : Fin l, Rep (fun z : RealSpace (k+l) => suffix z i * q i (initial z)) (1+d) :=
    fun i => (Rep.coordinate (Copy.right k l) i).mul (Forms.rep_copy (hq i) (Copy.left k l))
  have hw := Tests.equations hi
    (fun i => (Forms.rep_copy (hp i) (Copy.left k l)).mono (Nat.le_add_left d 1)) (by omega)
  have hb : Fits N (j+2) (2*(1+d)) := ((Size.Fits.two N).mul ((Size.Fits.one N).add hd)).widen (by omega)
  refine ⟨E,Low.of_signs hw hb,fun x hx y => ?_⟩
  simp only [E,mem_ofPred_eq,initial_append,suffix_append,funext_iff]
  apply forall_congr'
  intro i
  rw [(he x hx i).2,eq_div_iff (he x hx i).1]

theorem Describes.trees (p q : Fin l → PolynomialTree k)
    (hp : ∀ i, Forms.Small (p i) N) (hq : ∀ i, Forms.Small (q i) N)
    (he : ∀ x ∈ Q, ∀ i, Forms.evaluate (q i) x ≠ 0 ∧
      f x i = Forms.evaluate (p i) x / Forms.evaluate (q i) x) : Describes N 3 Q f :=
  quotients (fits_height N 1) _ _ (fun i => (hp i).rep) (fun i => (hq i).rep) he

theorem Describes.copy {m : ℕ} {R : Set (RealSpace m)} {P : RealSpace m → RealSpace k}
    (h : Describes N j Q f) (hp : Copy P) (hr : MapsTo P R Q) : Describes N j R (f ∘ P) := by
  obtain ⟨T,hT,ht⟩ := h
  have hh := hT.copy ((hp.comp (Copy.left m l)).append (Copy.right m l))
  refine ⟨_,hh,fun x hx y => ?_⟩
  change Fin.append (P (initial (Fin.append x y))) (suffix (Fin.append x y)) ∈ T ↔ y = f (P x)
  rw [initial_append,suffix_append]
  exact ht _ (hr hx) y

end SharpPeriods.Intrinsic
