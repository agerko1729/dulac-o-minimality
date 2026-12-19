module

public import SharpLN.Angles
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# The cones used to count the signed terms of Lemma 2.1

A projected point on the terminal stratum fixes all the ray
parameters. Positive first coordinates give simultaneous truncation
of every cone over a compact source.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN

open Set

variable {Z E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] {j : ℕ}

/-- The ambient map in (2.6), before restricting parameters to
the positive orthant. -/
def cone (g : Z → E) (v : Fin j → E) (p : (Fin j → ℝ) × Z) : E :=
  g p.2 + ∑ i, p.1 i • v i

/-- Any fiber of a restricted cone injects into a fiber of the
projection on the terminal stratum. The same statement works
when the parameter set contains orthant faces. -/
theorem cone_fiber_le (g : Z → E) (v : Fin j → E) (hv : LinearIndependent ℝ v)
    (L : E →ₗ[ℝ] F) (hL : ∀ i, L (v i) = 0)
    (S : Set ((Fin j → ℝ) × Z)) (y : E) :
    (S ∩ cone g v ⁻¹' {y}).encard ≤
      ((Prod.snd '' S) ∩ (L ∘ g) ⁻¹' {L y}).encard := by
  refine Set.encard_le_encard_of_injOn (f := Prod.snd) ?_ ?_
  · intro x hx
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    change L (g x.2) = L y
    have := congrArg L (show cone g v x = y from hx.2)
    simpa only [cone, map_add, map_sum, map_smul, hL, smul_zero,
      Finset.sum_const_zero, add_zero] using this
  · rintro ⟨t, z⟩ hx ⟨u, z'⟩ hx' he
    change z = z' at he
    subst z'
    have hsum : ∑ i, t i • v i = ∑ i, u i • v i := by
      apply add_left_cancel (a := g z)
      exact (show cone g v (t,z) = y from hx.2).trans hx'.2.symm
    have hz : ∑ i, (t i - u i) • v i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
    have htu : t = u := funext fun i =>
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv (fun i => t i - u i) hz i)
    rw [htu]

/-- The truncation radius does not depend on the length of a flag.
In the paper `ℓ` is first-coordinate projection and `m` is the
minimum of that coordinate of `g` on the compact source. -/
theorem cone_truncation (g : Z → E) (v : Fin j → E) (ℓ : E →ₗ[ℝ] ℝ)
    (c m M : ℝ) (hc : 0 < c) (hv : ∀ i, c ≤ ℓ (v i))
    (p : (Fin j → ℝ) × Z) (ht : ∀ i, 0 ≤ p.1 i)
    (hbase : m ≤ ℓ (g p.2)) (htarget : ℓ (cone g v p) ≤ M) :
    ∀ i, p.1 i ≤ (M - m) / c := by
  unfold cone at htarget
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at htarget
  intro i
  rw [le_div_iff₀ hc]
  have hterm : p.1 i * ℓ (v i) ≤ ∑ l, p.1 l * ℓ (v l) :=
    Finset.single_le_sum (fun k _ => mul_nonneg (ht k) (hc.le.trans (hv k))) (Finset.mem_univ _)
  exact (mul_le_mul_of_nonneg_left (hv i) (ht i)).trans (by linarith)

end SharpLN
