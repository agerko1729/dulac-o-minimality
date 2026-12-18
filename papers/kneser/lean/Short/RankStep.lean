import Short.Prune
import Short.Shear
import Short.DescentStepHeight

noncomputable section
open scoped Classical
namespace Short
open Flat Descent MvPolynomial AbelFormalization

variable {B : Type} {R : Type*} [CommRing R] [Fintype B] [Nonempty B]
  {d : ℕ} (W : B → Stream d) (k : B → ℕ) (g : R →+* Hyperreal)

theorem step_error (hs : Separated W) (v : Vars d (advance W k)) :
    Negl (scale W (advance W k))
      (scale W k ^ Wt (fun _ => d+1) (largest W k) v * before W k (advance W k) v -
        eval₂Hom g (values W (advance W k)) (stirBlock (fun _ => d+1) (largest W k) (X v))) := by
  let i := largest W k
  let y := scale W (advance W k)
  let a := (W i).jet
  change Negl y ((W i).s (k i) ^ Wt _ i v * _ - eval₂Hom _ _ (stirBlock _ i _))
  have hk : advance W k i = k i + 1 := inc_self k i
  rcases v with ⟨j,r⟩ | u
  · rw [stirBlock_X_block]
    by_cases h : i = j
    · subst j
      simp only [Wt, ↓reduceIte, terminalGlobalStirlingEquiv_X_block,
        map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', before, values, hk]
      have he : ∀ l : Fin (d+1),
          g (if l ≤ r then (signedStirling (r.val+1) (l.val+1) : R) else 0) =
            if l ≤ r then (signedStirling (r.val+1) (l.val+1) : Hyperreal) else 0 := by
        intro l
        split <;> simp
      simp only [he]
      change Negl y ((W i).s (k i)^(r.val+1) * a (k i) r - mix (a (k i+1)) r)
      by_cases h0 : k i = 0
      · have hs1 : (W i).s 1 ≤ y := by
          simpa only [hk, h0, zero_add] using le_scale W (advance W k) i
        have hg : Negl y ((W i).s (k i))⁻¹ := scale_gap W k hs
        rw [h0] at hg ⊢
        exact (W i).start y hs1 hg r
      · rw [show (W i).s (k i)^(r.val+1) * a (k i) r = mix (a (k i+1)) r from
            (W i).next _ h0 r, sub_self]
        exact Negl.zero y
    · have hj : advance W k j = k j := inc_other k h
      simpa [Wt, h, hj, before, values] using Negl.zero y
  · rw [stirBlock_X_keep]
    cases u <;> simpa [Wt, before, values] using Negl.zero y

theorem rank_step [IsNoetherianRing R] (hs : Separated W) (hg : Bounded g) :
    rank W k g ≤ rank W (advance W k) g := by
  apply (rank_prune W k g).trans
  exact peel_height (scale_two _ _) (scale_step W k) (scale_gap W k hs)
    (Wt (fun _ => d+1) (largest W k)) g _ _ (stirEquiv (fun _ => d+1) (largest W k))
    (hg.mod (scale_large _ _)) (mod_values _ _ (le_scale _ _)) (step_error W k g hs)

end Short
