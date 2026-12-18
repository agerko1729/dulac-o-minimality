import Short.DescentCarry
import AbelFormalization.WeightedDeformationGenerators

/-! The one-block step cannot decrease the height of the ideal of relations. -/

noncomputable section
open MvPolynomial AbelFormalization

namespace Short.Descent

variable {R B K σ : Type*} [CommRing R]

lemma block_injective (d : B → ℕ) (i : B) :
    Function.Injective (stirBlock (R := R) (K := K) d i) := by
  intro p q hpq
  by_contra hn
  have he := (blockMap_lowers (K := K) d (stirEntries (R := R) d)).nonzero i
    (sub_ne_zero.mpr hn)
  apply he
  change stirBlock d i (p-q) = 0
  rw [map_sub, hpq, sub_self]

lemma set_injective (d : B → ℕ) (U : Finset B) :
    Function.Injective (stirSet (R := R) (K := K) d U) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    rw [stirSet_empty]
    exact Function.injective_id
  | insert i U hi ih =>
    rw [stirSet_insert _ _ _ hi]
    exact ih.comp (block_injective d i)

def stirEquiv [Fintype B] (d : B → ℕ) (i : B) :
    CentralPolynomial R B d K ≃ₐ[R] CentralPolynomial R B d K := by
  classical
  refine AlgEquiv.ofBijective (stirBlock d i) ⟨block_injective d i, ?_⟩
  intro p
  let U := Finset.univ.erase i
  have he : (terminalGlobalStirlingEquiv R B d K).toAlgHom =
      (stirSet d U).comp (stirBlock d i) := by
    rw [← stirSet_univ, ← stirSet_insert d U i (by simp [U])]
    simp [U]
  obtain ⟨q, hq⟩ := (terminalGlobalStirlingEquiv R B d K).surjective (stirSet d U p)
  refine ⟨q, set_injective d U ?_⟩
  change (stirSet d U).comp (stirBlock d i) q = _
  rw [← he]
  exact hq

lemma weight_intCast (w : σ → ℕ) (m : σ →₀ ℕ) :
    Finsupp.weight (fun x => (w x : ℤ)) m = (Finsupp.weight w m : ℕ) := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add x c m _ _ ih => simp [map_add, Finsupp.weight_single, ih]

lemma least_eq_minimum (w : σ → ℕ) {p : MvPolynomial σ R} (hp : p ≠ 0) :
    (least w p : ℤ) = minimumSupportWeight (fun x => (w x : ℤ)) p := by
  obtain ⟨a, ha, he⟩ := least_mem w hp
  obtain ⟨b, hb, hf⟩ := exists_support_weight_eq_minimum (fun x => (w x : ℤ)) hp
  apply le_antisymm
  · rw [← hf, weight_intCast]
    exact Nat.cast_le.mpr (least_le w hb)
  · rw [← he, ← weight_intCast]
    exact minimumSupportWeight_le _ _ ha

theorem low_eq_minimum_component (w : σ → ℕ) (p : MvPolynomial σ R) :
    low w p = weightedHomogeneousComponent (fun x => (w x : ℤ))
      (minimumSupportWeight (fun x => (w x : ℤ)) p) p := by
  by_cases hp : p = 0
  · simp [hp, low]
  rw [← least_eq_minimum w hp]
  ext a
  simp [low, coeff_weightedHomogeneousComponent, weight_intCast]

theorem step_height [IsNoetherianRing R] [Finite σ] (w : σ → ℕ)
    (S : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) (I J : Ideal (MvPolynomial σ R))
    (hc : ∀ p ∈ I, S (low w p) ∈ J) : I.height ≤ J.height := by
  let H := weightedInitialIdeal (fun x => (w x : ℤ)) I
  have hle : H.map S.toRingHom ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    change S (weightedHomogeneousComponent _ _ p) ∈ J
    rw [← low_eq_minimum_component]
    exact hc p hp
  exact (weightedInitialIdeal_height _ I).trans
    ((S.toRingEquiv.height_map H).symm.le.trans (Ideal.height_mono hle))

theorem block_step_height [IsNoetherianRing R] [Fintype B] [Finite K]
    (d : B → ℕ) (i : B) (I J : Ideal (CentralPolynomial R B d K))
    (hc : ∀ p ∈ I, stirBlock d i (low (Wt d i) p) ∈ J) : I.height ≤ J.height :=
  step_height (Wt d i) (stirEquiv d i) I J hc

theorem Carries.heights [IsNoetherianRing R] {h : ℕ} {d : Fin h → ℕ}
    {H : ℕ → Ideal (Jets R d)} {pick : ℕ → Fin h} (hc : Carries d pick H) :
    Monotone (fun n => (H n).height) :=
  monotone_nat_of_le_succ fun n => block_step_height (size d) (pick n) _ _ (hc n)

end Short.Descent
