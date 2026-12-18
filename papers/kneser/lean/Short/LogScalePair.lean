import Short.LogScale
import AbelFormalization.RestrictedPairMergeLowerCountContradiction

/-! A collision of two finite logarithmic iterates merges two Abel
arguments, contradicting regular-zero finiteness at lower count.
Together with the power comparison this gives separation at every
fixed pair of depths. -/

noncomputable section
open AbelFormalization Filter Function
namespace Short
set_option autoImplicit false

theorem LogScale_pair_negl {A : ℝ → ℝ} (hA : IsAbel A) {m : ℕ}
    (hlower : RestrictedBaseRegularZeroFiniteForRepresentativeCount A m)
    {ι : Type} [Finite ι] {p a : ℕ} (D : RestrictedBox p)
    (representative : ι → Fin (m+1))
    (offset : ι → RestrictedBox.analyticNearClosedBoxSubalgebra D)
    (R : ℝ)
    (hDomain : restrictedBaseClosedDomain (m := m+1) (a := a) D R ⊆
      restrictedAbelJetDomain (a := a) D representative offset)
    (F : Fin (((m+1)+p)+a) → RestrictedSource (m+1) p a → ℝ)
    (hF : ∀ r, F r ∈ restrictedExpressionBase D
      (restrictedAbelJetGenerators (a := a) A representative offset))
    (x : ℕ → RestrictedSource (m+1) p a) (w₀ : RestrictedBoxSpace p)
    (hxinj : Injective x)
    (hxmem : ∀ n, x n ∈ regularZeroSet (restrictedBaseOpenDomain D R) (constraintMap F))
    (hw₀ : w₀ ∈ D.closedBox)
    (hxlim : Tendsto (fun n ↦ (x n).1.2) atTop (nhds w₀))
    (hxrep : ∀ r, Tendsto (fun n ↦ (x n).1.1 r) atTop atTop)
    (i j : Fin (m+1)) (hij : i ≠ j) (d e : ℕ)
    (hle : LogScale (fun n ↦ (x n).1.1 i) d ≤ LogScale (fun n ↦ (x n).1.1 j) e) :
    Flat.Negl (LogScale (fun n ↦ (x n).1.1 i) d) (LogScale (fun n ↦ (x n).1.1 j) e)⁻¹ := by
  cases m with
  | zero => exact (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim
  | succ q =>
    by_contra hbad
    obtain ⟨φ,hφ,hlog⟩ := LogScale_collision (hxrep i) (hxrep j) d e hle hbad
    let y := x ∘ φ
    have contra (u v : Fin (q+2)) (huv : u ≠ v) (b c : ℕ) (hbc : b ≤ c)
        (h : Tendsto (fun n ↦ L^[3+c] ((y n).1.1 u) - L^[3+b] ((y n).1.1 v))
          atTop (nhds 0)) : False := by
      obtain ⟨v', hv'⟩ := Fin.exists_succAbove_eq huv.symm
      have he : (3+b)+(c-b) = 3+c := by omega
      have hxi : Tendsto (fun n ↦
          L^[(3+b)+(c-b)] ((y n).1.1 u) - L^[3+b] ((y n).1.1 (u.succAbove v')))
          atTop (nhds 0) := by
        rwa [he, hv']
      exact hA.false_of_restrictedPairMergeBranch_q_add_two hlower D representative offset R
        hDomain F hF y w₀ u v' (by omega : 1 ≤ 3+b) (hxinj.comp hφ.injective)
        (fun n ↦ hxmem (φ n)) hw₀ (hxlim.comp hφ.tendsto_atTop)
        (fun r ↦ (hxrep r).comp hφ.tendsto_atTop) hxi
    rcases le_total d e with h | h
    · exact contra j i hij.symm d e h hlog
    · apply contra i j hij e d h
      simpa only [y, comp_apply, neg_sub, neg_zero] using hlog.neg

end Short
