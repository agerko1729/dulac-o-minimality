module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Separation.Connected

@[expose] public section

/-!
# Lower bound for the common partition in §4.6 of the period paper

Order the slots arbitrarily. The tests range over *all* ordered pairs, so the
family is the same in that order. We use only two cylindrical properties.
Projection maps each class onto a whole class at the preceding level, and
the bottom classes are preconnected. No degree or definability restriction
on the partitions is needed.
-/

noncomputable section

open Set Function

namespace SharpPeriods

set_option autoImplicit false

/-- The quadratic map used in the off-diagonal test. -/
def logistic (u : ℝ) : ℝ := 4 * u * (1 - u)

private def leftRoot (v : ℝ) : ℝ := (1 - Real.sqrt (1 - v)) / 2
private def rightRoot (v : ℝ) : ℝ := 1 - leftRoot v

private theorem roots {v : ℝ} (hv : v ∈ Ioo 0 1) :
    leftRoot v ∈ Ioo 0 (1 / 2) ∧ rightRoot v ∈ Ioo (1 / 2) 1 ∧
    logistic (leftRoot v) = v ∧ logistic (rightRoot v) = v := by
  have h := Real.sq_sqrt (sub_nonneg.mpr hv.2.le)
  have hp := Real.sqrt_pos.mpr (sub_pos.mpr hv.2)
  have hlt : Real.sqrt (1 - v) < 1 := by nlinarith [hv.1]
  unfold rightRoot leftRoot logistic
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩

private theorem preimages (s : Set ℝ) (hs : s.Finite) (hi : s ⊆ Ioo 0 1) :
    (logistic ⁻¹' s).Finite ∧ logistic ⁻¹' s ⊆ Ioo 0 1 ∧
      (logistic ⁻¹' s).ncard = 2 * s.ncard := by
  have hL : ∀ v ∈ s, logistic (leftRoot v) = v := fun v h => (roots (hi h)).2.2.1
  have hR : ∀ v ∈ s, logistic (rightRoot v) = v := fun v h => (roots (hi h)).2.2.2
  have eqn : logistic ⁻¹' s = leftRoot '' s ∪ rightRoot '' s := by
    ext x
    constructor
    · intro hx
      have hf := hL (logistic x) hx
      generalize ha : leftRoot (logistic x) = a at hf
      unfold logistic at hf
      have he : (a - x) * (1 - a - x) = 0 := by nlinarith
      rcases mul_eq_zero.mp he with hl | hr
      · exact Or.inl ⟨logistic x, hx, by linarith⟩
      · exact Or.inr ⟨logistic x, hx, by unfold rightRoot; linarith⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · simpa [hL v hv] using hv
      · simpa [hR v hv] using hv
  have hd : Disjoint (leftRoot '' s) (rightRoot '' s) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    linarith [(roots (hi hu)).1.2, (roots (hi hv)).2.1.1]
  have inj (g : ℝ → ℝ) (hg : ∀ v ∈ s, logistic (g v) = v) : InjOn g s := by
    intro u hu v hv he
    rw [← hg u hu, ← hg v hv, he]
  rw [eqn]
  refine ⟨(hs.image _).union (hs.image _), ?_, ?_⟩
  · rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨(roots (hi hv)).1.1, (roots (hi hv)).1.2.trans (by norm_num)⟩
    · exact ⟨lt_trans (by norm_num) (roots (hi hv)).2.1.1, (roots (hi hv)).2.1.2⟩
  · rw [ncard_union_eq hd (hs.image _) (hs.image _),
      (inj _ hL).ncard_image, (inj _ hR).ncard_image, two_mul]

/-- Count solutions in the whole line, including a proof that none fall outside
the open unit interval. -/
theorem iterate_fiber (h : ℕ) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    {x | logistic^[h] x = y}.Finite ∧ {x | logistic^[h] x = y} ⊆ Ioo 0 1 ∧
      {x | logistic^[h] x = y}.ncard = 2 ^ h := by
  induction h with
  | zero =>
    change ({y} : Set ℝ).Finite ∧ {y} ⊆ Ioo 0 1 ∧ ({y} : Set ℝ).ncard = 1
    exact ⟨finite_singleton _, singleton_subset_iff.mpr hy, ncard_singleton _⟩
  | succ h ih =>
    have he : {x | logistic^[h + 1] x = y} = logistic ⁻¹' {x | logistic^[h] x = y} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, iterate_succ_apply]
    rw [he, pow_succ']
    simpa only [ih.2.2] using preimages _ ih.1 ih.2.1

/-- One real parameter for each slot. -/
abbrev Slots (n : ℕ) := Fin n → ℝ

/-- One polynomial for each ordered pair. Diagonal entries are the linear tests. -/
def test {n : ℕ} (x : Slots n) (i j : Fin n) : ℝ :=
  if i = j then 2 * x j - 1 else x j - logistic (x i)

/-- The zero-dimensional fiber of a node when its test polynomial has value `p`. -/
def nodeFiber (p : ℝ) : Set ℝ := {z | z * (z - 1) = 0 ∧ z * p = 0}

theorem nodeFiber_ncard (p : ℝ) : (nodeFiber p).ncard = if p = 0 then 2 else 1 := by
  by_cases hp : p = 0
  · have he : nodeFiber p = {0, 1} := by
      ext z
      simp [nodeFiber, hp, mul_eq_zero, sub_eq_zero]
    rw [he, ncard_pair zero_ne_one, ite_eq_left hp]
  · have he : nodeFiber p = {0} := by
      ext z
      simp [nodeFiber, hp, mul_eq_zero, sub_eq_zero]
      exact Or.inl
    rw [he, ncard_singleton, ite_eq_right hp]

/-- Each node has constant fiber cardinality on each partition class. -/
def Compatible {n : ℕ} (S : Setoid (Slots n)) : Prop :=
  ∀ x y, S.r x y → ∀ i j, (nodeFiber (test x i j)).ncard = (nodeFiber (test y i j)).ncard

/-- Deleting the last coordinate maps each upper class onto a lower class. -/
structure Projects {n : ℕ} (S : Setoid (Slots (n + 1))) (T : Setoid (Slots n)) : Prop where
  project : ∀ {x y}, S.r x y → T.r (Fin.init x) (Fin.init y)
  lift : ∀ {x y}, T.r x y → ∀ z : ℝ, ∃ w : ℝ, S.r (Fin.snoc x z) (Fin.snoc y w)

/-- The projection and connectedness properties used here, for `k + 1` slots. -/
def Cylindrical : (k : ℕ) → Setoid (Slots (k + 1)) → Prop
  | 0, S => ∀ x : ℝ, IsPreconnected {y : ℝ | S.r (fun _ => x) (fun _ => y)}
  | k + 1, S => ∃ T, Projects S T ∧ Cylindrical k T

private structure Tests {n : ℕ} (S : Setoid (Slots n)) (h : ℕ) : Prop where
  pair : ∀ {x y}, S.r x y → ∀ {i j : Fin n}, i ≠ j →
    logistic^[h] (x i) = x j → logistic^[h] (y i) = y j
  half : ∀ {x y}, S.r x y → ∀ i, x i = 1 / 2 → y i = 1 / 2

private theorem tests_one {n : ℕ} {S : Setoid (Slots n)} (hs : Compatible S) : Tests S 1 := by
  have hz {x y} (hxy : S.r x y) (i j : Fin n) (hx : test x i j = 0) : test y i j = 0 := by
    have he := hs x y hxy i j
    rw [nodeFiber_ncard, nodeFiber_ncard, ite_eq_left hx] at he
    by_contra hy
    rw [ite_eq_right hy] at he
    contradiction
  constructor
  · intro x y hxy i j hij hx
    have he := hz hxy i j (by simpa [test, hij, sub_eq_zero] using hx.symm)
    rw [test, ite_eq_right hij, sub_eq_zero] at he
    exact he.symm
  · intro x y hxy i hx
    have he := hz hxy i i (by norm_num [test, hx])
    simp [test] at he
    linarith

/-- Use the slot that is about to be forgotten as the intermediate value. -/
private theorem tests_project {n h : ℕ} {S : Setoid (Slots (n + 1))}
    {T : Setoid (Slots n)} (hp : Projects S T) (ht : Tests S h) : Tests T (2 * h) := by
  constructor
  · intro x y hxy i j _ hx
    rw [two_mul, iterate_add_apply] at hx ⊢
    obtain ⟨w, hw⟩ := hp.lift hxy (logistic^[h] (x i))
    have hi := ht.pair hw (Fin.castSucc_ne_last i) (by simp)
    have hj := ht.pair hw (Fin.castSucc_ne_last j).symm (by simpa using hx)
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hi hj
    rw [hi, hj]
  · intro x y hxy i hx
    obtain ⟨w, hw⟩ := hp.lift hxy 0
    simpa using ht.half hw i.castSucc (by simpa using hx)

/-- After all projections, the relevant preimages lie in singleton classes. -/
private theorem separates (k h : ℕ) (S : Setoid (Slots (k + 2)))
    (hc : Cylindrical (k + 1) S) (ht : Tests S h) {u v : ℝ}
    (hu : logistic^[2 ^ k * h] u = 1 / 2) (he : S.r (fun _ => u) (fun _ => v)) : u = v := by
  induction k generalizing h with
  | zero =>
    simp only [pow_zero, one_mul] at hu
    obtain ⟨T, hp, hc⟩ := hc
    let a : Set ℝ := {w | T.r (fun _ => u) (fun _ => w)}
    have ha : a ⊆ {x | logistic^[h] x = 1 / 2} := by
      intro w hw
      obtain ⟨z, hz⟩ := hp.lift hw (1 / 2)
      have h₁ := ht.pair hz (Fin.castSucc_ne_last (0 : Fin 1))
        (by simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hu)
      have h₂ := ht.half hz (Fin.last 1) (by rw [Fin.snoc_last])
      simpa only [Fin.snoc_castSucc, mem_ofPred_eq] using h₁.trans h₂
    have hf := (iterate_fiber h (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)).1.subset ha
    by_contra hn
    exact (hc u).infinite_of_nontrivial ⟨u, T.refl _, v, hp.project he, hn⟩ hf
  | succ k ih =>
    obtain ⟨T, hp, hc⟩ := hc
    exact ih (2 * h) T hc (tests_project hp ht) (by simpa [pow_succ, mul_assoc] using hu)
      (hp.project he)

/-- Every finite common cylindrical partition of the `(k + 2)²` nodes has
at least `2 ^ (2 ^ k)` classes in the full slot space. -/
theorem partition_lower_bound (k : ℕ) (S : Setoid (Slots (k + 2))) [Finite (Quotient S)]
    (hc : Cylindrical (k + 1) S) (hs : Compatible S) :
    2 ^ (2 ^ k) ≤ Nat.card (Quotient S) := by
  let s : Set ℝ := {x | logistic^[2 ^ k] x = 1 / 2}
  let f : s → Quotient S := fun u => Quotient.mk S (fun _ => u.val)
  have hi : Injective f := by
    intro u v he
    apply Subtype.ext
    apply separates k 1 S hc (tests_one hs) _ (Quotient.exact he)
    simpa only [mul_one, s, mem_ofPred_eq] using u.property
  have he := (iterate_fiber (2 ^ k) (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)).2.2
  rw [← he]
  exact Nat.card_le_card_of_injective f hi

open Filter Topology

/-- The level-zero majorant from §2.4. -/
def levelZero (t : ℕ) : ℕ := 2 ^ ((t + 1) ^ 4)

private theorem exponential_dominates (B : ℕ) :
    ∀ᶠ k : ℕ in atTop, B * k ^ 16 < 2 ^ k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 16 (show (1 : ℝ) < 2 by norm_num)
  have ht' : Tendsto (fun k : ℕ => (B : ℝ) * (k : ℝ) ^ 16 / 2 ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using ht.const_mul (B : ℝ)
  filter_upwards [ht'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with k hk
  have := (div_lt_one (by positivity : (0 : ℝ) < 2 ^ k)).mp hk
  exact_mod_cast this

/-- For every fixed quartic bound on description size, level zero eventually
fails already for the number of top cells. This concerns constructions
requiring the common partition. It gives no lower bound on optimal graph cost. -/
theorem index_zero_obstruction (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (N : ℕ), N ≤ C * (k + 3) ^ 4 →
      ∀ S : Setoid (Slots (k + 2)), [Finite (Quotient S)] →
        Cylindrical (k + 1) S → Compatible S →
          levelZero (2 ^ 20 + N) < Nat.card (Quotient S) := by
  let A := 2 ^ 20 + 1 + C * 4 ^ 4
  filter_upwards [exponential_dominates (A ^ 4), eventually_ge_atTop 1] with k hk hk'
  intro N hN S _ hc hs
  have ha : 2 ^ 20 + N + 1 ≤ A * k ^ 4 := calc
    2 ^ 20 + N + 1 ≤ (2 ^ 20 + 1) + C * (k + 3) ^ 4 := by omega
    _ ≤ (2 ^ 20 + 1) * k ^ 4 + C * (4 * k) ^ 4 := by
      apply Nat.add_le_add
      · exact Nat.le_mul_of_pos_right _ (by positivity)
      · gcongr
        omega
    _ = A * k ^ 4 := by unfold A; ring
  have hb : (2 ^ 20 + N + 1) ^ 4 < 2 ^ k := calc
    _ ≤ (A * k ^ 4) ^ 4 := by gcongr
    _ = A ^ 4 * k ^ 16 := by ring
    _ < 2 ^ k := hk
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hb) (partition_lower_bound k S hc hs)

end SharpPeriods
