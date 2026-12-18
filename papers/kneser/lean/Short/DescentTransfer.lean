import Short.DescentStepHeight
import Short.Flat

/-!
# A change of scale with exact jet transport

The scaling factor need not be the scale itself. Its powers are moderate at
the old scale and its reciprocal is negligible at the new scale.
-/

noncomputable section
open MvPolynomial

namespace Short.Descent
open Short.Flat

variable {R σ K : Type*} [CommRing R] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma negl_sum {ι : Type*} (s : Finset ι) {y : K} (hy : 2 ≤ y)
    (f : ι → K) (hh : ∀ a ∈ s, Negl y (f a)) : Negl y (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Negl.zero _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hh _ (Finset.mem_insert_self _ _)).add
      (ih (fun b hb => hh b (Finset.mem_insert_of_mem hb))) hy

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma scaled_monomial (w : σ → ℕ) {q : K} (F G : MvPolynomial σ R →+* K)
    (hC : ∀ a, F (C a) = G (C a)) (hX : ∀ i, q ^ w i * F (X i) = G (X i))
    (m : σ →₀ ℕ) (a : R) :
    q ^ (Finsupp.weight w m) * F (monomial m a) = G (monomial m a) := by
  induction m using Finsupp.induction with
  | zero => simpa [← C_apply] using hC a
  | single_add i c m _ _ ih =>
    rw [map_add, Finsupp.weight_single, pow_add, monomial_single_add, map_mul, map_mul,
      map_pow, map_pow, ← hX, ← ih, mul_pow]
    rw [nsmul_eq_mul, Nat.cast_id, mul_comm c, pow_mul]
    ring

lemma high_term {y q a b : K} (hy : 2 ≤ y) (hq : q ≠ 0) (hi : Negl y q⁻¹)
    (hb : Mod y b) {k l : ℕ} (hkl : k < l) (he : q^l * a = b) :
    Negl y (q^k * a) := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ l from hkl)
  have ht : l = (s+1)+k := by omega
  have hmul : q⁻¹ ^ (s+1) * b = q^k * a := by
    rw [← he, ht, pow_add q (s+1) k, ← mul_assoc, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hq, one_pow, one_mul]
  rw [← hmul, pow_succ']
  exact (hi.mul_mod (hi.mod.pow s hy) hy).mul_mod hb hy

theorem negl_low (w : σ → ℕ) {x y q : K} (hy : 2 ≤ y) (hyx : y ≤ x)
    (hq : q ≠ 0) (hqm : Mod x q) (hi : Negl y q⁻¹)
    (F G : MvPolynomial σ R →+* K) (hG : ∀ p, Mod y (G p))
    (hC : ∀ a, F (C a) = G (C a)) (hX : ∀ i, q ^ w i * F (X i) = G (X i))
    (p : MvPolynomial σ R) (hp : Negl x (F p)) : Negl y (G (low w p)) := by
  classical
  let k := least w p
  let u := fun m => monomial m (p.coeff m)
  have hx := hy.trans hyx
  have ht : Negl y (q^k * F p) := ((hqm.pow k hx).mul_negl hp hx).mono hy hyx
  have hd : Negl y (q^k * F p - G (low w p)) := by
    have hf : F p = ∑ m ∈ p.support, F (u m) := by
      rw [← map_sum, show (∑ m ∈ p.support, u m) = p from p.as_sum.symm]
    have hg : G (low w p) = ∑ m ∈ p.support,
        if Finsupp.weight w m = k then G (u m) else 0 := by
      rw [low, weightedHomogeneousComponent_apply, map_sum, Finset.sum_filter]
    rw [hf, hg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply negl_sum _ hy
    intro m hm
    have he : q ^ (Finsupp.weight w m) * F (u m) = G (u m) :=
      scaled_monomial w F G hC hX m (p.coeff m)
    by_cases hw : Finsupp.weight w m = k
    · rw [ite_eq_left hw, ← hw, he, sub_self]
      exact Negl.zero _
    · rw [ite_eq_right hw, sub_zero]
      exact high_term hy hq hi (hG _) (lt_of_le_of_ne (least_le w hm) (Ne.symm hw)) he
  simpa only [sub_sub_cancel] using ht.sub hd hy

variable {h : ℕ} (d : Fin h → ℕ)

theorem flat_block_transfer (i : Fin h) {x y q : K} (hy : 2 ≤ y) (hyx : y ≤ x)
    (hq : q ≠ 0) (hqm : Mod x q) (hi : Negl y q⁻¹)
    (F G : Jets R d →+* K) (hG : ∀ p, Mod y (G p))
    (hC : ∀ a, F (C a) = G (C a))
    (hX : ∀ v, q ^ Wt (size d) i v * F (X v) = G (stirBlock (size d) i (X v)))
    {p : Jets R d} (hp : Negl x (F p)) :
    Negl y (G (blockStep d i p)) := by
  let G' := G.comp (stirBlock (size d) i).toRingHom
  have hc : ∀ a, F (C a) = G' (C a) := by
    intro a
    simpa [G'] using hC a
  exact negl_low _ hy hyx hq hqm hi F G' (fun p => hG _) hc hX p hp

theorem flat_block_height [IsNoetherianRing R] (i : Fin h) {x y q : K}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hyx : y ≤ x)
    (hq : q ≠ 0) (hqm : Mod x q) (hi : Negl y q⁻¹)
    (F G : Jets R d →+* K) (hF : ∀ p, Mod x (F p)) (hG : ∀ p, Mod y (G p))
    (hC : ∀ a, F (C a) = G (C a))
    (hX : ∀ v, q ^ Wt (size d) i v * F (X v) = G (stirBlock (size d) i (X v))) :
    (ideal x hx F hF).height ≤ (ideal y hy G hG).height :=
  block_step_height (size d) i _ _ fun _ hp =>
    flat_block_transfer d i hy hyx hq hqm hi F G hG hC hX hp

end Short.Descent
