module

public import SharpLN.FiniteArea
public import SharpLN.SignedArea
public import SharpLN.HigherFibers

/-!
# From a product boundary rule to an all-fibers bound

In this version of Lemma 2.1 the boundary assumption concerns
integrals on injective charts. No density, multiplicity bound or
finiteness of top or cone fibers enters that assumption. The top
term is the absolute chart Jacobian paired with a test function.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent

open Set MeasureTheory Sheets
open scoped ContDiff

noncomputable section

variable {m q k : ℕ}

/-- A terminal contribution is zero, or the signed integral on a
restricted cone. Each chart may use a different orientation. -/
def Terminal (m q k j : ℕ) (b η : ℝ) (P : ℕ) (T : (E k → ℝ) → ℝ) : Prop :=
  (∀ φ, T φ = 0) ∨
  ∃ (D' : ℕ) (f : Piece m (k-j)) (u : f.source → E k)
    (v : Fin j → E k) (L : E k →ₗ[ℝ] E (k-j))
    (S : Set ((Fin j → ℝ) × f.source))
    (a : Atlas (S.domRestrict (cone u v))) (c : ℕ → ℝ),
    D' ≤ P ∧ factored m q (k-j) (FlagRecursion.angle k j b) η D' f ∧
    LinearIndependent ℝ v ∧ (∀ i, L (v i) = 0) ∧ f.map = L ∘ u ∧ (∀ i, |c i| ≤ 1) ∧
    ∀ φ : E k → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      T φ = ∑' i, c i * ∫ t in a.domain i, |(fderiv ℝ (a.map i) t).det| • φ (a.map i t)

/-- Disjoint parameter sheets and their signs are independent of
the test, as are all incidence coefficients. -/
structure TestBoundary (q : ℕ) (b η : ℝ) (f : Piece m k)
    (charts : Atlas f.map) (P : ℕ) where
  num : ℕ
  start : Fin num
  rank : Fin num → ℕ
  a : Fin num → Fin num → ℝ
  T : List (Fin num) → Fin num → (E k → ℝ) → ℝ
  hnum : num ≤ P
  bound : ∀ s t, |a s t| ≤ P
  dim : rank start = k
  lower : ∀ s t, a s t ≠ 0 → rank t < rank s
  square : ∀ s u, ∑ t, a s t * a t u = 0
  top : ∀ φ : E k → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    T [] start φ = ∑' i, ∫ t in charts.domain i, |(fderiv ℝ (charts.map i) t).det| • φ (charts.map i t)
  product : ∀ φ : E k → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∃ F : List (Fin num) → Fin num → ℝ, ∀ p z, Flags.Incident a start p z →
      T p z φ = Flags.productBoundary a F p z
  child : ∀ p z, 0 < p.length → p.length ≤ k → Flags.Incident a start p z →
    Terminal m q k p.length b η P (T p z)

theorem Terminal.bound {j P V : ℕ} {b η : ℝ} {T : (E k → ℝ) → ℝ}
    (h : Terminal m q k j b η P T)
    (hind : ∀ D' ≤ P, ∀ N',
      Sample (factored m q) (k-j) (FlagRecursion.angle k j b) η D' N' → N' ≤ V)
    (φ : E k → ℝ) (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hn : 0 ≤ φ) :
    |T φ| ≤ (V : ℝ) * ∫ y, φ y := by
  rcases h with h | ⟨D', f, u, v, L, S, a, c, hD, hf, hv, hL, he, hc, htop⟩
  · rw [h, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hn)
  have hV (y : E k) : (S.domRestrict (cone u v) ⁻¹' {y}).encard ≤ V := by
    have hsmall : (f.map ⁻¹' {L y}).encard ≤ V := by
      apply ENat.forall_natCast_le_iff_le.mp
      intro n h
      exact Nat.cast_le.mpr (hind D' hD n ⟨f, hf, L y, h⟩)
    have hcone := cone_fiber_le u v hv L hL S y
    rw [← he] at hcone
    rw [← Subtype.val_injective.encard_image (S.domRestrict (cone u v) ⁻¹' {y})]
    refine (encard_mono ?_).trans (hcone.trans ((encard_mono inter_subset_right).trans hsmall))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.prop, hx⟩
  have ht : T φ = a.split.signed c φ := by
    rw [htop φ hd hk, Split.signed]
    apply tsum_congr
    intro i
    rw [← a.image_domain, integral_image_eq_integral_abs_det_fderiv_smul volume
      (a.measurable_domain i) (a.derivative i) (a.inj i) φ]
  rw [ht]
  exact a.split.signed_bound a.measurable_target hV c hc φ hd.continuous hk hn

theorem TestBoundary.count {b η : ℝ} {P V : ℕ} {f : Piece m k} {a : Atlas f.map}
    (B : TestBoundary q b η f a P) (hg : IsOpenMap f.map) (ha : a.area ≠ ⊤)
    (hind : ∀ j, 0 < j → j ≤ k → ∀ D' ≤ P, ∀ N',
      Sample (factored m q) (k-j) (FlagRecursion.angle k j b) η D' N' → N' ≤ V) (y : E k) :
    (f.map ⁻¹' {y}).encard ≤ (↑(∑ j ∈ Finset.range k, P^(2*(j+1)) * V) : ℕ∞) := by
  refine count_of_tests hg a ha _ ?_ y
  intro φ hd hk hn
  rw [a.pairing ha φ hd.continuous hk, ← B.top φ hd hk]
  let T p z := B.T p z φ
  obtain ⟨F, hF⟩ := B.product φ hd hk
  have hz := Flags.signed_identity B.a B.rank B.lower B.square B.start T F hF
  rw [B.dim] at hz
  have hnum : (Fintype.card (Fin B.num) : ℝ) ≤ P := by
    simpa using (show (B.num : ℝ) ≤ P from Nat.cast_le.mpr B.hnum)
  have hb : 0 ≤ (V : ℝ) * ∫ y, φ y := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hn)
  have ht := Flags.top_le B.a P hnum B.bound k B.start T (fun _ => (V : ℝ) * ∫ y, φ y)
    (fun _ => hb) hz (fun p z hp hpk hi => (B.child p z hp hpk hi).bound (hind _ hp hpk) φ hd hk hn)
  exact (le_abs_self _).trans (by
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_mul, mul_assoc] using ht)

/-- The remaining geometric hypothesis in the test-function version.
The chart choice is existential. No integrability is requested. -/
def HigherTestBoundaries (e : ℕ → ℕ → ℕ) : Prop :=
  ∀ m q k b η D (p : Piece m k), 2 ≤ k → k ≤ q → 0 < b → b ≤ 1 →
    η ≤ FlagRecursion.threshold k b → Presentation q b η D p → p.source.Nonempty →
    ∃ P ≤ (D+2)^(e m q), ∃ a : Atlas p.map, Nonempty (TestBoundary q b η p a P)

theorem of_test_boundaries (e : ℕ → ℕ → ℕ) (he : Primrec₂ e)
    (boundary : HigherTestBoundaries e) : FactoredFiberBound := by
  apply of_higher_step e he
  intro m q k b η D p h₂ hk hb hb' ht d hne
  obtain ⟨P, hP, a, ⟨B⟩⟩ := boundary m q k b η D p h₂ hk hb hb' ht d hne
  have hlt := (ht.trans (FlagRecursion.threshold_le_half _ hb.le)).trans_lt (half_lt_self hb)
  obtain ⟨a', ha'⟩ := finite_atlas d hlt hne
  have ha : a.area ≠ ⊤ := by rwa [← a.integral_mass, a'.integral_mass]
  exact ⟨P, hP, (Nat.succ_le_of_lt (Fin.pos B.start)).trans B.hnum,
    fun _ hv y => B.count (d.openMap hlt) ha hv y⟩

end
end SharpLN.FiberDescent
