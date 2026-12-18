import Short.Descent
import AbelFormalization.IdealHeight
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Lifts with unchanged support

Once the coefficient contraction stabilizes, reduction by that ideal is
compatible with passing to the least component *on an appropriate lift*.
These lemmas make no primality assumption.
-/

noncomputable section
open MvPolynomial

namespace Short.Descent

variable {σ R : Type*} [CommRing R]

abbrev reduce (P : Ideal R) :
    MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P) :=
  MvPolynomial.map (Ideal.Quotient.mk P)

theorem reduce_surj (P : Ideal R) : Function.Surjective (reduce (σ := σ) P) :=
  MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective

theorem reduce_zero_iff (P : Ideal R) (p : MvPolynomial σ R) :
    reduce P p = 0 ↔ p ∈ P.map C := by
  rw [MvPolynomial.eq_zero_iff, mem_map_C_iff]
  simp only [reduce, coeff_map, Ideal.Quotient.eq_zero_iff_mem]

theorem reduce_mem_iff {P : Ideal R} {I : Ideal (MvPolynomial σ R)}
    (hle : P ≤ I.comap C) (p : MvPolynomial σ R) :
    reduce P p ∈ I.map (reduce P) ↔ p ∈ I := by
  constructor
  · intro hm
    obtain ⟨q, hq, he⟩ := (Ideal.mem_map_iff_of_surjective _ (reduce_surj P)).mp hm
    have hz : reduce P (p - q) = 0 := by rw [map_sub, he, sub_self]
    have h := (Ideal.map_le_iff_le_comap.mpr hle) ((reduce_zero_iff P _).mp hz)
    simpa using I.add_mem h hq
  · exact Ideal.mem_map_of_mem _

theorem exists_lift_same_support {P : Ideal R} {I : Ideal (MvPolynomial σ R)}
    (hle : P ≤ I.comap C) {f : MvPolynomial σ (R ⧸ P)}
    (hf : f ∈ I.map (reduce P)) :
    ∃ p ∈ I, reduce P p = f ∧ p.support = f.support := by
  classical
  obtain ⟨q, he⟩ := reduce_surj P f
  let p := ∑ m ∈ f.support, monomial m (q.coeff m)
  have hec (m : σ →₀ ℕ) : Ideal.Quotient.mk P (q.coeff m) = f.coeff m := by
    rw [← coeff_map, ← he]
  have he' : reduce P p = f := by
    simp only [p, reduce, map_sum, map_monomial, hec, ← f.as_sum]
  refine ⟨p, (reduce_mem_iff hle p).mp (he' ▸ hf), he', ?_⟩
  ext m
  rw [mem_support_iff, mem_support_iff]
  have hc : p.coeff m = if m ∈ f.support then q.coeff m else 0 := by
    simp [p, coeff_monomial, eq_comm]
  rw [hc]
  by_cases hm : f.coeff m = 0
  · simp [mem_support_iff, hm]
  · have hq : q.coeff m ≠ 0 := fun hz => hm (by rw [← hec, hz, map_zero])
    simp [mem_support_iff, hm, hq]

theorem reduce_low_of_support {P : Ideal R} (w : σ → ℕ) (p : MvPolynomial σ R)
    (hs : p.support = (reduce P p).support) :
    reduce P (low w p) = low w (reduce P p) := by
  have hl : least w p = least w (reduce P p) := by rw [least, least, hs]
  apply MvPolynomial.ext
  intro m
  simp only [low, reduce, coeff_map, coeff_weightedHomogeneousComponent, hl]
  split_ifs <;> simp

theorem eq_extension_of_map_eq_bot {P : Ideal R} {I : Ideal (MvPolynomial σ R)}
    (hle : P ≤ I.comap C) (hz : I.map (reduce P) = ⊥) :
    I = P.map C := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr hle)
  intro p hp
  have hm := Ideal.mem_map_of_mem (reduce P) hp
  rw [hz] at hm
  exact (reduce_zero_iff P p).mp hm

theorem coeff_stabilizes [IsNoetherianRing R] (P : ℕ → Ideal R)
    (hm : Monotone P) : ∃ N, ∀ n ≥ N, P n = P N := by
  obtain ⟨I, ⟨N, rfl⟩, hmax⟩ :=
    exists_maximal_of_wellFoundedGT (fun I : Ideal R => ∃ n, P n = I) ⟨P 0, 0, rfl⟩
  exact ⟨N, fun n hn => le_antisymm (hmax ⟨n, rfl⟩ (hm hn)) (hm hn)⟩

end Short.Descent
