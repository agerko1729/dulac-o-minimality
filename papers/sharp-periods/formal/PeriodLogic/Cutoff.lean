module

public import PeriodLogic.Budget

@[expose] public section

/-!
# An explicit witness for eventual integral parameters
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset

variable {s b d : ℕ}

/-- The parameter need only be known to work eventually at the integers. -/
theorem Says.eventually_nat {p : RealSpace 1 → Prop} (h : Says b d p)
    (he : ∀ᶠ t : ℕ in Filter.atTop, p (fun _ => (t : ℝ)))
    {t : ℕ} (ht : bound b d ≤ t) : p (fun _ => (t : ℝ)) := by
  obtain ⟨f,hf,hp⟩ := h _ le_rfl
  obtain ⟨k,hk,hh⟩ := (he.and (Filter.eventually_ge_atTop (bound b d))).exists
  have hv := hf.mono (show b ≤ 16+b+1+2*b*d by omega)
  exact (hp _).mp ((hv.tail (by omega) (by omega) (by omega)
    (Nat.cast_le.mpr hh) (Nat.cast_le.mpr ht)).mp ((hp _).mpr hk))

def scale (s : ℕ) := levelZero^[18] (512+s)

theorem scale_primrec : Primrec scale :=
  (Elimination.iterate_primrec 18).comp (Primrec.nat_add.comp (.const _) .id)

theorem scale_mono : Monotone scale :=
  fun _ _ h => levelZero_mono.iterate 18 (Nat.add_le_add_left h 512)

theorem scale_large (s : ℕ) : 512+s ≤ scale s := levelZero_iterate _ (Nat.zero_le _)

private theorem from_le {x y : ℕ} (h : x ≤ y) : Within y 0 x := h

section

attribute [local irreducible] Within

theorem base_le (s : ℕ) (hd : d ≤ 512) : Within (512+s) 8 (16+budget s+1+2*budget s*d) := by
  have H : Within (512+s) 0 512 := from_le (by omega)
  have A : Within (512+s) 0 16 := H.down (by omega)
  have O : Within (512+s) 0 1 := H.down (by omega)
  have T : Within (512+s) 0 2 := H.down (by omega)
  have B : Within (512+s) 5 (budget s) := budget_le (by omega) (by omega)
  exact ((A.add B).add O).add ((T.mul B).mul (H.down hd))

end

theorem cutoff_le (s : ℕ) (hd : d ≤ 512) : bound (budget s) d ≤ scale s := by
  rw [scale,show 18 = 10+8 by rfl,Function.iterate_add_apply]
  exact levelZero_mono.iterate 10 (base_le s hd)

theorem Says.at_scale {p : RealSpace 1 → Prop} (h : Says (budget s) d p) (hd : d ≤ 512)
    (he : ∀ᶠ t : ℕ in Filter.atTop, p (fun _ => (t : ℝ))) : p (fun _ => (scale s : ℝ)) :=
  h.eventually_nat he (cutoff_le s hd)

end SharpPeriods.Logic
