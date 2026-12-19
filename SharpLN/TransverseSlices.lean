module

public import SharpLN.AnnularSlice
public import SharpLN.AnnularReduction
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Transverse slices and regular zeros

For a coordinate slice, injectivity of the remaining test rows on
the coordinate hyperplane is the transversality condition. Rescaling
transports a finite sample to distinct regular zeros at the lower
height and the *same* test degree.
-/

set_option autoImplicit false

namespace SharpLN.Annular

open SharpLN.AnnularRecursion

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l R : ℝ} {m B d : ℕ}

/-- A regular zero is isolated, without a uniform estimate on the
inverse derivative. -/
theorem Chain.IsRegularZero.isolated {G : Chain A l m B} {T : Tests ι m d}
    {z : ι → ℂ} (hz : G.IsRegularZero T z) : G.IsIsolatedZero T z := by
  have hf := G.system_diff T (A.K_subset_P G.enlarged hz.1)
  obtain ⟨K, _, hK⟩ := (fderiv ℂ (G.system T) z).toLinearMap.injective_iff_antilipschitz.mp hz.2.2.1
  have he := hf.hasFDerivAt.eventually_ne (c := 0) ⟨K, hK⟩
  rw [eventually_nhdsWithin_iff] at he
  refine ⟨hz.1, hz.2.1, _, he, ?_⟩
  intro y hy hy'
  by_contra h
  exact hy h hy'

/-- Counts of finite samples of regular zeros for all admissible
products and all bounded chain data. -/
inductive RegularCounts : ℕ → ℕ → ℕ → ℕ → ℝ → Prop where
  | mk {J : Type} [Fintype J] [DecidableEq J] {P : Product J} {L : ℝ} {k b t : ℕ}
      (G : Chain P L k b) (T : Tests J k t) (S : Finset (J → ℂ))
      (hz : ∀ z ∈ S, G.IsRegularZero T z) :
      RegularCounts (Fintype.card J) P.euler.card b t S.card

theorem lift_fderiv (i : ι) (w c : ℂ) (z v : Rest i → ℂ) :
    (fderiv ℂ (lift i w c) z) v = lift i 0 c v := by
  funext j
  change (ContinuousLinearMap.proj j ∘SL fderiv ℂ (lift i w c) z) v = _
  rw [← fderiv_apply (lift_diff i w c z)]
  by_cases hj : j = i
  · simp [lift, hj]
  · simp only [lift, dite_eq_right hj]
    rw [fderiv_const_mul (differentiableAt_apply _ z),
        (hasFDerivAt_apply (𝕜 := ℂ) (⟨j, hj⟩ : Rest i) z).fderiv]
    rfl

/-- Pointwise transversality on the ambient coordinate hyperplane. -/
def Transverse (F : (ι → ℂ) → ι → ℂ) (i : ι) (pick : Rest i → ι) (z : ι → ℂ) : Prop :=
  ∀ v : ι → ℂ, v i = 0 → (∀ j : Rest i, fderiv ℂ F z v (pick j) = 0) → v = 0

theorem transverse_bijective (F : (ι → ℂ) → ι → ℂ) (i : ι) (w : ℂ)
    {c : ℂ} (hc : c ≠ 0) (pick : Rest i → ι) (z : Rest i → ℂ)
    (hd : DifferentiableAt ℂ F (lift i w c z)) (ht : Transverse F i pick (lift i w c z)) :
    Function.Bijective (fderiv ℂ (fun y j => F (lift i w c y) (pick j)) z) := by
  let f := fun y j => F (lift i w c y) (pick j)
  have hf : DifferentiableAt ℂ f z := differentiableAt_pi.mpr fun j =>
    differentiableAt_pi.mp (hd.comp z (lift_diff i w c z)) (pick j)
  have hder (v : Rest i → ℂ) (j : Rest i) :
      fderiv ℂ f z v j = fderiv ℂ F (lift i w c z) (lift i 0 c v) (pick j) := by
    change (ContinuousLinearMap.proj j ∘SL fderiv ℂ f z) v = _
    rw [← fderiv_apply hf]
    change (fderiv ℂ ((fun y => F y (pick j)) ∘ lift i w c) z) v = _
    rw [fderiv_comp z (differentiableAt_pi.mp hd _) (lift_diff _ _ _ _), fderiv_apply hd,
      ContinuousLinearMap.comp_apply, lift_fderiv]
    rfl
  let u := (fderiv ℂ f z).toLinearMap
  have hinj : Function.Injective u := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change fderiv ℂ f z v = 0 at hv
    have hh : lift i 0 c v = 0 := by
      apply ht _ (by simp)
      intro j
      rw [← hder, hv]
      rfl
    funext j
    simpa [hc] using congrFun hh j.val
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Exact lower-dimensional sample after freezing coordinate `i`.
The choice of rows is independent of the frozen coordinate. -/
theorem Chain.slice_regular_counts (G : Chain A l m B) (T : Tests ι m d)
    (i : ι) (w : ℂ) (hR : 1 ≤ R) (hR' : R ≤ 1 + 6 * margin B) (hw : ‖w‖ ≤ R)
    (hw' : i ∈ A.euler → w ≠ 0 ∧ A.inner i ≤ R * ‖w‖)
    (pick : Rest i → ι) (S : Finset (ι → ℂ))
    (hz : ∀ x ∈ S, x ∈ A.K R ∧ x i = w ∧ (∀ j, G.system T x (pick j) = 0) ∧
      Transverse (G.system T) i pick x) :
    RegularCounts (Fintype.card ι - 1) (A.slice i hR).euler.card (growth B) d S.card := by
  classical
  have hc : (R : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hR).ne'
  let p := project i (R : ℂ)
  have hp (x : ι → ℂ) (hx : x ∈ S) : lift i w R (p x) = x := by
    rw [← (hz x hx).2.1]
    exact lift_project i hc x
  have hcard : (S.image p).card = S.card := Finset.card_image_of_injOn fun x hx y hy he =>
    (hp x hx).symm.trans ((congrArg (lift i w R) he).trans (hp y hy))
  let G' := G.slice i w hR hR' hw hw'
  let T' := T.slice i w R pick
  have hz' (z : Rest i → ℂ) (hs : z ∈ S.image p) : G'.IsRegularZero T' z := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hK, _, heq, htrans⟩ := hz x hx
    have hproj : p x ∈ (A.slice i hR).K 1 :=
      (Product.slice_K i hR w hw hw' _).mpr (by rwa [hp x hx])
    have hP : x ∈ A.P l := by
      have := (lt_div_iff₀ (zero_lt_one.trans_le hR)).mp G'.enlarged
      exact A.K_subset_P (by simpa using this) hK
    refine ⟨hproj, ?_⟩
    have hsys := G.slice_system T i w hR hR' hw hw' pick
    change G'.system T' = _ at hsys
    rw [hsys]
    refine ⟨?_, transverse_bijective _ _ _ hc _ _ ?_ ?_⟩
    · funext j
      exact (congrArg (fun y => G.system T y (pick j)) (hp x hx)).trans (heq j)
    · rw [hp x hx]
      exact G.system_diff T hP
    · rwa [hp x hx]
  have h := RegularCounts.mk G' T' (S.image p) hz'
  rwa [rest_card, hcard] at h

/-- The slice estimate needed by the area argument follows from the
lower-dimensional regular-zero hypothesis of the recursion. -/
theorem Chain.transverse_bound (G : Chain A l m B) (T : Tests ι m d)
    (i : ι) (w : ℂ) (hR : 1 ≤ R) (hR' : R ≤ 1 + 6 * margin B)
    (pick : Rest i → ι) (S : Finset (ι → ℂ))
    (hz : ∀ x ∈ S, x ∈ A.K R ∧ x i = w ∧ (∀ j, G.system T x (pick j) = 0) ∧
      Transverse (G.system T) i pick x) {q : ℝ} (hq : 0 ≤ q)
    (hchild : ∀ k ≤ A.euler.card, k ≤ Fintype.card ι - 1 →
      AtMost RegularCounts (Fintype.card ι - 1) k (growth B) d q) :
    (S.card : ℝ) ≤ q := by
  rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simpa [he] using hq
  obtain ⟨hK, he, _⟩ := hz x hx
  have hw : ‖w‖ ≤ R := he ▸ hK.1 i
  have hw' := hK.2 i
  rw [he] at hw'
  have hcard : (A.slice i hR).euler.card ≤ Fintype.card ι - 1 := by
    rw [← rest_card i]
    exact Finset.card_le_univ _
  exact hchild _ (Product.slice_card i hR) hcard _ _ _ (G.format_ge.trans (le_growth B))
    ((Nat.sub_le _ _).trans (G.dim_le.trans (le_growth B))) le_rfl le_rfl
    (G.slice_regular_counts T i w hR hR' hw hw' pick S hz)

/-- A uniform bound on arbitrary finite samples gives finiteness as
well as the cardinality estimate. Using `ncard` alone would allow
an infinite zero set (whose `ncard` would be zero). -/
theorem finite_of_bounded_samples {X : Type*} {s : Set X} {K : ℕ}
    (h : ∀ u : Finset X, (↑u : Set X) ⊆ s → u.card ≤ K) :
    s.Finite ∧ s.ncard ≤ K := by
  classical
  have aux (t : Set X) (ht : t.Finite) (hts : t ⊆ s) : t.ncard ≤ K := by
    rw [Set.ncard_eq_toFinset_card _ ht]
    exact h _ (by simpa using hts)
  have hs : s.Finite := by
    by_contra he
    obtain ⟨t, ht, hf, hcard⟩ := Set.Infinite.exists_subset_ncard_eq he (K + 1)
    have := aux t hf ht
    omega
  exact ⟨hs, aux s hs Set.Subset.rfl⟩

/-- Remaining hypotheses for bounding *regular* zeros of actual
chains by the reduction in §4.5. The ordinary bound and the area,
strip and cut estimates for these data are inputs. Multiplicity at
singular zeros is outside this statement. -/
theorem regular_zeros_of_cuts {E₀ : ℕ → ℕ} (hE : Primrec E₀)
    (h₀ : ∀ n B d N, RegularCounts n 0 B d N → N ≤ ((d : ℝ) + 2) ^ E₀ B)
    (hcut : CutReduction RegularCounts) :
    ∃ E : ℕ → ℕ, Primrec E ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] (P : Product J) (L : ℝ) (k b t : ℕ)
        (G : Chain P L k b) (T : Tests J k t),
        {z | G.IsRegularZero T z}.Finite ∧
        {z | G.IsRegularZero T z}.ncard ≤ (t + 2) ^ E b := by
  obtain ⟨E, hpr, hcount⟩ := uniform_bound_of_cuts hE
  refine ⟨E, hpr, fun J _ _ P L k b t G T => ?_⟩
  apply finite_of_bounded_samples
  intro S hS
  have h := hcount RegularCounts
    (fun n b t N _ _ hz => ⟨b, le_growth b, h₀ _ _ _ _ hz⟩) hcut
    _ _ _ _ _ (Finset.card_le_univ P.euler) G.dim_le G.format_ge
    (RegularCounts.mk G T S (fun z hz => hS hz))
  exact_mod_cast h

end

end SharpLN.Annular
