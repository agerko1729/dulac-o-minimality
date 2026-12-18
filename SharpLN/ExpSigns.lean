module

public import SharpLN.ExpZeros
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Topology.Connected.CardComponents
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boolean sign tests on the real exponential graph

Count connected components by marking the roots of each test that does
not vanish identically. The sign condition can be an arbitrary predicate
of the vector of signs. No quantifiers over additional real variables
are treated by this argument.
-/

@[expose] public section

noncomputable section

namespace SharpLN.ExpZeros

open Set

set_option autoImplicit false

private def slot (r x : ℝ) : ℕ := if x < r then 0 else if x = r then 1 else 2

private def rank (R : Finset ℝ) (x : ℝ) : ℕ := ∑ r ∈ R, slot r x

private theorem rank_le (R : Finset ℝ) (x : ℝ) : rank R x ≤ 2 * R.card := by
  unfold rank
  calc
    _ ≤ ∑ _r ∈ R, 2 := Finset.sum_le_sum (fun r _ => by simp [slot]; split_ifs <;> omega)
    _ = 2 * R.card := by simp [mul_comm]

private theorem rank_increases {R : Finset ℝ} {x y r : ℝ} (hxy : x < y)
    (hr : r ∈ R) (h : r ∈ Icc x y) : rank R x < rank R y := by
  unfold rank
  apply Finset.sum_lt_sum
  · intro z _
    unfold slot
    grind
  · refine ⟨r, hr, ?_⟩
    unfold slot
    grind

/-- Any labels which put equal-label points of `S` in the same
interval in `S` bound its number of components. -/
theorem interval_labels {S : Set ℝ} {k : ℕ} (label : ℝ → Fin k)
    (hs : ∀ x ∈ S, ∀ y ∈ S, label x = label y → Icc x y ⊆ S) :
    ENat.card (ConnectedComponents S) ≤ k := by
  have eq_of_le (x y : S) (h : (x : ℝ) ≤ y) (he : label x = label y) :
      ConnectedComponents.mk x = ConnectedComponents.mk y := by
    have hm : (x : ℝ) ∈ connectedComponentIn S y :=
      isPreconnected_Icc.subset_connectedComponentIn ⟨h, le_rfl⟩
        (hs x x.property y y.property he) ⟨le_rfl, h⟩
    rw [connectedComponentIn_eq_image y.property] at hm
    obtain ⟨x', hx, hxx⟩ := hm
    have : x' = x := Subtype.ext hxx
    subst x'
    exact ConnectedComponents.coe_eq_coe'.mpr hx
  choose repr hrepr using (ConnectedComponents.surjective_coe (α := S))
  have hi : Function.Injective (fun j => label (repr j)) := by
    intro i j heq
    rw [← hrepr i, ← hrepr j]
    rcases le_total (repr i : ℝ) (repr j : ℝ) with hi | hj
    · exact eq_of_le _ _ hi heq
    · exact (eq_of_le _ _ hj heq.symm).symm
  simpa using ENat.card_le_card_of_injective hi

private theorem sign_same {f : ℝ → ℝ} {x y : ℝ} (h : x ≤ y)
    (hc : ContinuousOn f (Icc x y)) (hz : ∀ z ∈ Icc x y, f z ≠ 0) :
    SignType.sign (f x) = SignType.sign (f y) := by
  rcases lt_or_gt_of_ne (hz x ⟨le_rfl, h⟩) with hn | hp
  · have hy : f y < 0 := by
      by_contra! hg
      obtain ⟨z, hm, he⟩ := intermediate_value_Icc h hc ⟨hn.le, hg⟩
      exact hz z hm he
    rw [sign_neg hn, sign_neg hy]
  · have hy : 0 < f y := by
      by_contra! hg
      obtain ⟨z, hm, he⟩ := intermediate_value_Icc' h hc ⟨hg, hp.le⟩
      exact hz z hm he
    rw [sign_pos hp, sign_pos hy]

variable {n : ℕ}

/-- A condition on any Boolean combination of signs, restricted to `s`. -/
def signSet (s : Set ℝ) (f : Fin n → ℝ → ℝ) (test : (Fin n → SignType) → Prop) : Set ℝ :=
  {x ∈ s | test (fun i => SignType.sign (f i x))}

/-- One-variable sign conditions on continuous functions with finite
zero sets, allowing identically zero functions. -/
theorem sign_component_bound {s : Set ℝ} (hs : s.OrdConnected) {f : Fin n → ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (f i) s) (test : (Fin n → SignType) → Prop) {k : ℕ}
    (hroot : ∀ i, (∀ x ∈ s, f i x = 0) ∨
      ({x ∈ s | f i x = 0}.Finite ∧ {x ∈ s | f i x = 0}.ncard ≤ k)) :
    ENat.card (ConnectedComponents (signSet s f test)) ≤ (2 * (n * k) + 1 : ℕ) := by
  classical
  have hmarks (i : Fin n) : ∃ T : Finset ℝ, T.card ≤ k ∧
      ((∀ x ∈ s, f i x = 0) ∨ ∀ x ∈ s, f i x = 0 → x ∈ T) := by
    rcases hroot i with h | ⟨hf, h⟩
    · exact ⟨∅, by simp, .inl h⟩
    · rw [ncard_eq_toFinset_card _ hf] at h
      exact ⟨hf.toFinset, h, .inr (fun x hx he => hf.mem_toFinset.mpr ⟨hx, he⟩)⟩
  choose T hcard hT using hmarks
  let R := Finset.univ.biUnion T
  have hR : R.card ≤ n * k := calc
    _ ≤ ∑ i, (T i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, k := Finset.sum_le_sum (fun i _ => hcard i)
    _ = n * k := by simp
  let label (x : ℝ) : Fin (2 * (n * k) + 1) := ⟨rank R x, by have := rank_le R x; omega⟩
  apply interval_labels label
  intro x hx y hy he z hz
  have hxy := hz.1.trans hz.2
  rcases hxy.eq_or_lt with rfl | hlt
  · have : z = x := le_antisymm hz.2 hz.1
    simpa [this]
  have hsubset : Icc x y ⊆ s := hs.out hx.1 hy.1
  have hno : ∀ r ∈ Icc x y, r ∉ R := by
    intro r hr hin
    exact (rank_increases hlt hin hr).ne (congrArg Fin.val he)
  have hsame (i : Fin n) : SignType.sign (f i x) = SignType.sign (f i z) := by
    rcases hT i with hv | hm
    · rw [hv x hx.1, hv z (hsubset hz)]
    · apply sign_same hz.1 ((hc i).mono (hs.out hx.1 (hsubset hz)))
      intro a ha heq
      have ha' : a ∈ Icc x y := ⟨ha.1, ha.2.trans hz.2⟩
      exact hno a ha' (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm a (hsubset ha') heq⟩)
  refine ⟨hsubset hz, ?_⟩
  rw [← funext hsame]
  exact hx.2

private theorem Killed.continuous {f : ℝ → ℝ} {ks : List ℝ}
    (h : Killed ks f) : Continuous f := by
  cases ks with
  | nil =>
      have he : f = fun _ => 0 := funext h
      rw [he]
      exact continuous_const
  | cons b ks =>
      obtain ⟨g, hD, _⟩ := h
      exact continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt

/-- Polynomial component bound for Boolean sign tests on the exponential
graph, on any real interval. -/
theorem exp_sign_bound {s : Set ℝ} (hs : s.OrdConnected)
    (P : Fin n → MvPolynomial (Fin 2) ℝ) (test : (Fin n → SignType) → Prop)
    {d : ℕ} (hd : ∀ i, (P i).totalDegree ≤ d) :
    ENat.card (ConnectedComponents (signSet s (fun i => evalExp (P i)) test)) ≤
      (2 * (n * (d + 1)^2) + 1 : ℕ) := by
  refine sign_component_bound hs (fun i => (killed_evalExp (P i) (hd i)).continuous.continuousOn)
    test fun i => ?_
  rcases exp_zero_bound (P i) (hd i) with hv | ⟨hf, hc⟩
  · exact .inl fun x _ => hv x
  · have hh : {x ∈ s | evalExp (P i) x = 0} ⊆ {x | evalExp (P i) x = 0} :=
      fun _ hx => hx.2
    exact .inr ⟨hf.subset hh, (ncard_le_ncard hh hf).trans hc.le⟩

/-- The same type of bound for tests also involving a reciprocal. Each
test may use a different numerator. No lower bound on `|x|` is assumed. -/
theorem reciprocal_exp_sign_bound {s : Set ℝ} (hs : s.OrdConnected) (hs0 : 0 ∉ s)
    (P : Fin n → MvPolynomial (Fin 3) ℝ) (a : Fin n → ℝ)
    (test : (Fin n → SignType) → Prop) {d : ℕ} (hd : ∀ i, (P i).totalDegree ≤ d) :
    ENat.card (ConnectedComponents (signSet s (fun i => evalReciprocalExp (P i) (a i)) test)) ≤
      (2 * (n * ((d + 1) * (2 * d + 1))) + 1 : ℕ) := by
  have hn {x : ℝ} (hx : x ∈ s) : x ≠ 0 := fun he => hs0 (he ▸ hx)
  have cont (i : Fin n) : ContinuousOn (evalReciprocalExp (P i) (a i)) s := by
    have hc := (killed_cleared (P i) (a i) (hd i)).continuous
    have hquot : ContinuousOn (fun x => cleared (P i) d (a i) x / x^d) s :=
      hc.continuousOn.div (continuous_id.pow d).continuousOn (fun x hx => pow_ne_zero _ (hn hx))
    refine hquot.congr ?_
    intro x hx
    change evalReciprocalExp (P i) (a i) x = cleared (P i) d (a i) x / x^d
    rw [← cleared_eq (P i) (a i) (hn hx) (hd i), mul_div_cancel_left₀ _ (pow_ne_zero _ (hn hx))]
  refine sign_component_bound hs cont test fun i => ?_
  rcases reciprocal_exp_zero_bound (P i) (a i) (hd i) s hs0 with hv | ⟨hf, hc⟩
  · exact .inl hv
  · exact .inr ⟨hf, hc.le⟩

end SharpLN.ExpZeros
