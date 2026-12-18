import Short.DescentBlocks
import AbelFormalization.TerminalGlobalStirling

/-!
# Recurrent one-block signed Stirling substitutions

The final polynomial is homogeneous for the full multigrading and fixed
by the simultaneous substitution used in the terminal Lie calculation.
-/

noncomputable section
open MvPolynomial AbelFormalization
open scoped Classical

namespace Short.Descent

variable {R B K : Type*} [CommRing R] (d : B → ℕ)

def stirEntries : Entries (R := R) d :=
  fun _ r s => (signedStirling (r.val + 1) (s.val + 1) : R)

def stirBlock (i : B) : CentralPolynomial R B d K →ₐ[R] CentralPolynomial R B d K :=
  blockMap d (stirEntries d) i

@[simp]
theorem stirBlock_X_keep (i : B) (k : K) :
    stirBlock (R := R) d i (X (Sum.inr k)) = X (Sum.inr k) := by
  simp [stirBlock, blockMap, entryDelta]

theorem stirBlock_X_block (i b : B) (r : Fin (d b)) :
    stirBlock (R := R) (K := K) d i (X (Sum.inl ⟨b,r⟩)) =
      if i = b then terminalGlobalStirlingEquiv R B d K (X (Sum.inl ⟨b,r⟩))
      else X (Sum.inl ⟨b,r⟩) := by
  rw [stirBlock, blockMap, aeval_X]
  by_cases he : i = b
  · rw [ite_eq_left he, terminalGlobalStirlingEquiv_X_block]
    simp only [entryDelta, he, ↓reduceIte]
    let f (s : Fin (d b)) : CentralPolynomial R B d K :=
      C (if s ≤ r then (signedStirling (r.val+1) (s.val+1) : R) else 0) *
        X (Sum.inl ⟨b,s⟩)
    change _ = ∑ s, f s
    rw [← Finset.sum_subset (s₁ := insert r (Finset.Iio r)) (Finset.subset_univ _)
      (f := f) (by
        intro s _ hs
        simp only [Finset.mem_insert, Finset.mem_Iio, not_or] at hs
        have hn : ¬s ≤ r := fun h => (lt_or_eq_of_le h).elim hs.2 hs.1
        simp [f, hn]), Finset.sum_insert (by simp)]
    have hf : f r = X (Sum.inl ⟨b,r⟩) := by simp [f, signedStirling_self]
    rw [hf]
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    simp [f, stirEntries, (Finset.mem_Iio.mp hs).le]
  · simp [entryDelta, he]

def stirSet (U : Finset B) :
    CentralPolynomial R B d K →ₐ[R] CentralPolynomial R B d K :=
  aeval fun x => match x with
  | Sum.inl ⟨b,_⟩ => if b ∈ U then terminalGlobalStirlingEquiv R B d K (X x) else X x
  | Sum.inr _ => X x

lemma stirSet_empty : stirSet (R := R) (K := K) d ∅ = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  rintro (⟨b,r⟩ | k) <;> simp [stirSet]

lemma stirSet_insert (U : Finset B) (i : B) (hi : i ∉ U) :
    stirSet (R := R) (K := K) d (insert i U) =
      (stirSet d U).comp (stirBlock d i) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨b,r⟩ | k)
  · simp only [AlgHom.comp_apply, stirBlock_X_block]
    by_cases he : i = b
    · subst b
      simp [stirSet, hi, terminalGlobalStirlingEquiv_X_block]
    · simp [stirSet, he, Ne.symm he]
  · simp [stirSet]

lemma stirSet_univ [Fintype B] :
    stirSet (R := R) (K := K) d Finset.univ = (terminalGlobalStirlingEquiv R B d K).toAlgHom := by
  apply MvPolynomial.algHom_ext
  rintro (⟨b,r⟩ | k) <;> simp [stirSet]

theorem fixed_global [Fintype B] {p : CentralPolynomial R B d K}
    (hp : ∀ i, stirBlock d i p = p) :
    terminalGlobalStirlingEquiv R B d K p = p := by
  have hs (U : Finset B) : stirSet d U p = p := by
    induction U using Finset.induction_on with
    | empty => simp [stirSet_empty]
    | insert i U hi ih => rw [stirSet_insert d U i hi, AlgHom.comp_apply, hp, ih]
  simpa only [stirSet_univ, AlgEquiv.coe_toAlgHom] using hs Finset.univ

theorem Wt_global (i : B) (v : Index d K) :
    terminalGlobalWeight B d K v i = Wt d i v := by
  rcases v with ⟨b,r⟩ | k
  · by_cases hi : i = b <;> simp [Wt, hi]
  · simp [Wt]

theorem weight_global (i : B) (a : Index d K →₀ ℕ) :
    Finsupp.weight (terminalGlobalWeight B d K) a i = Finsupp.weight (Wt d i) a := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add x c m _ _ ih => simp [map_add, Finsupp.weight_single, Wt_global, ih]

theorem homogeneous_global {p : CentralPolynomial R B d K} (hp : p ≠ 0)
    (hh : ∀ i, ∃ k, IsWeightedHomogeneous (Wt d i) p k) :
    ∃ a, IsWeightedHomogeneous (terminalGlobalWeight B d K) p a := by
  obtain ⟨s, hs⟩ := support_nonempty.mpr hp
  refine ⟨Finsupp.weight (terminalGlobalWeight B d K) s, ?_⟩
  intro t ht
  ext i
  obtain ⟨k, hk⟩ := hh i
  rw [weight_global, weight_global, hk ht, hk (mem_support_iff.mp hs)]

theorem stir_descent [Fintype B] (pick : ℕ → B)
    (hrecur : ∀ i n, ∃ m ≥ n, pick m = i)
    (H : ℕ → Set (CentralPolynomial R B d K))
    (hcarry : ∀ n p, p ∈ H n → stirBlock d (pick n) (low (Wt d (pick n)) p) ∈ H (n+1))
    {p : CentralPolynomial R B d K} (hp : p ∈ H 0) (hn : p ≠ 0) :
    ∃ n q, q ∈ H n ∧ q ≠ 0 ∧ terminalGlobalStirlingEquiv R B d K q = q ∧
      ∃ a, IsWeightedHomogeneous (terminalGlobalWeight B d K) q a := by
  let o := orbit (Wt d) (fun i f => stirBlock d i f) pick p
  have ho (n : ℕ) : o n ∈ H n := by
    induction n with
    | zero => exact hp
    | succ n ih => exact hcarry n (o n) ih
  obtain ⟨N, q, hq, he, h⟩ := blockMap_orbit_stabilizes d (stirEntries d) pick hrecur hn
  have hN : o N = q := he N le_rfl
  exact ⟨N, q, hN ▸ ho N, hq, fixed_global d (fun i => (h i).2),
    homogeneous_global d hq (fun i => ⟨_, (h i).1⟩)⟩

theorem map_stirBlock {T : Type*} [CommRing T] (f : R →+* T) (i : B)
    (p : CentralPolynomial R B d K) :
    MvPolynomial.map f (stirBlock d i p) = stirBlock d i (MvPolynomial.map f p) := by
  have he : (MvPolynomial.map f).comp (stirBlock (K := K) d i).toRingHom =
      (stirBlock d i).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · rintro (⟨b,r⟩ | k)
      · by_cases hi : i = b <;> simp [stirBlock, blockMap, entryDelta, hi, stirEntries]
      · simp
  exact RingHom.congr_fun he p

end Short.Descent
