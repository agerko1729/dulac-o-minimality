module

public import SharpLN.SharpBlocks

@[expose] public section

/-!
# Effective control from compact covers (§9.3)

Take the sum of the presentation indices, the component
exponent, and both indices needed for selection of walls.
This supplies one primitive recursive monotone majorant.
-/

namespace SharpLN.Presentation.Arity

open LN Filtration

set_option autoImplicit false

noncomputable section

variable {R : Blocks} {U V E u v : ℕ → ℕ}

def major (u v U V E : ℕ → ℕ) (F : ℕ) :=
  (finalBudget u v F).1 + (finalBudget u v F).2 + selectionFormat U F + selectionExponent V F + E F

theorem major_primrec (hu : Primrec u) (hv : Primrec v) (hU : Primrec U) (hV : Primrec V)
    (hE : Primrec E) : Primrec (major u v U V E) := by
  have h := finalBudget_primrec hu hv
  have hc : Primrec (fun F : ℕ => F+1+(F+1)) := Primrec.nat_add.comp Primrec.succ Primrec.succ
  have hf : Primrec (selectionFormat U) := hU.comp hc
  have he : Primrec (selectionExponent V) := Primrec.nat_mul.comp (.const _) (hV.comp hc)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.fst.comp h) (Primrec.snd.comp h)) hf) he) hE

theorem major_mono (hu : Monotone u) (hv : Monotone v) (hU : Monotone U) (hV : Monotone V)
    (hE : Monotone E) : Monotone (major u v U V E) := by
  intro a b hab
  have h := finalBudget_mono hu hv hab
  have hc : a+1+(a+1) ≤ b+1+(b+1) := by omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.1 h.2) (hU hc))
    (Nat.mul_le_mul_left _ (hV hc))) (hE hab)

/-- The selection and unary inputs to the induction require
nothing beyond the cover and local presentation estimates. -/
theorem control_of_covers
    (h : LocalBounds (seeds (definableTable R)) (definableTable R) u v)
    (cov : CoverBounds (sources R) compress U V)
    (pu : Primrec u) (pv : Primrec v) (pU : Primrec U) (pV : Primrec V)
    (hu : Monotone u) (hv : Monotone v) (hU : Monotone U) (hV : Monotone V) :
    ∃ H, Primrec H ∧ Control (seeds (definableTable R)) R H U V := by
  have ht : ComponentBound (definableTable R) :=
    ⟨V,pV,hV,fun _ _ _ _ hx => cov.components hx.2⟩
  obtain ⟨E,pe,he,hh⟩ := transfer h pu pv hu hv ht
  let H := major u v U V E
  have hr := rules h (fun _ _ _ _ hx => hx.1)
  refine ⟨H,major_primrec pu pv pU pV pe,major_mono hu hv hU hV he,
    hr.arity,hr.definable,?_,?_,?_,?_,?_,cov⟩
  · intro X F D hx
    have hv : (D+2)^E F ≤ (D+2)^H F := power_le (by omega) (by unfold H major; omega)
    exact (hh _ _ _ _ hx).trans (by exact_mod_cast hv)
  · intro n X F D hx
    exact h.enlarge (cost_presentation h hx) (by unfold H major; omega)
      (power_le (by omega) (by unfold H major; omega))
  · intro n X F D hd hx
    exact Cost.atom (.inr ⟨hx.2.1,hd,hx⟩)
  · intro F; unfold H major; omega
  · intro F; unfold H major; omega

end

end SharpLN.Presentation.Arity
