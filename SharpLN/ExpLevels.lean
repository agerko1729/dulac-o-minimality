module

public import SharpLN.ExpAlgebra

/-!
# From regular exponential systems to level components

The perturbation includes the box barrier in the strict
inequality. Its regular gradients remain in the same
algebra after multiplication by the frame weights.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Rectangle

noncomputable section

open Set Function Morse MvPolynomial

variable {B r d e N : ℕ} {T : Rectangle B} {g : Fin r → T.states → ℝ}
  {f h : T.states → ℝ}

namespace Algebra

theorem add_degree (hf : T.Algebra g d f) (hh : T.Algebra g e h) {b : ℕ} (hd : d ≤ b) (he : e ≤ b) :
    T.Algebra g b (fun x => f x + h x) := (hf.mono hd).add (hh.mono he)

theorem c_mul (hf : T.Algebra g d f) (t : ℝ) : T.Algebra g d (fun x => t * f x) := by
  simpa only [zero_add] using (const (d := 0) t).mul hf

theorem sq (hf : T.Algebra g d f) : T.Algebra g (2*d) (fun x => (f x)^2) := by
  simpa only [pow_two, two_mul] using hf.mul hf

theorem sum {ι : Type*} (S : Finset ι) {f : ι → T.states → ℝ} (hf : ∀ i ∈ S, T.Algebra g d (f i)) :
    T.Algebra g d (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert i s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} (S : Finset ι) {f : ι → T.states → ℝ} (hf : ∀ i ∈ S, T.Algebra g d (f i)) :
    T.Algebra g (S.card*d) (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | insert i s hn ih =>
    rw [Finset.card_insert_of_notMem hn, add_mul, one_mul, add_comm]
    simp only [Finset.prod_insert hn]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem tilted (hf : T.Algebra g d f) (hh : T.Algebra g d h) (t : ℝ) :
    T.Algebra g d (tilt f h t) :=
  ((hf.sub (hh.c_mul t)).c_mul (t^2)⁻¹).congr fun _ _ => by simp [tilt, div_eq_mul_inv, mul_comm]

end Algebra

def RegularBound (B r d N : ℕ) :=
  ∀ (T : Rectangle B) (g : Fin r → T.states → ℝ), (∀ i, T.test B (g i)) →
    ∀ F : T.states → T.states, (∀ i, T.Algebra g d (fun x => F x i)) →
      (regular T.box F 0).encard ≤ (N : ℕ∞)

variable (hg : ∀ i, T.test B (g i))

include hg in
theorem Algebra.jet_bound (hf : T.Algebra g d f) (hb : RegularBound B r (d+2*B) N) (a : T.states) :
    (regular T.box (jet f) a).encard ≤ (N : ℕ∞) := by
  let F := T.A.weightedJet f a
  have hd (i) : T.Algebra g (d+2*B) (fun x => F x i) := by
    have he : T.Algebra g (d+2*B) (fun x => T.A.realWeight x i) :=
      (Algebra.base (weight_test i)).mono (by have := T.chain.format_ge; omega)
    exact ((hf.derivative hg i).sub (he.c_mul (a i))).congr (fun x _ => by
      simp only [F, Product.weightedJet, weighted]; ring)
  refine (encard_mono ?_).trans (hb T g hg F hd)
  rintro x ⟨hx, he, hi⟩
  exact ⟨hx, (T.A.weightedJet_regular (T.within x hx) he hi).2⟩

include hg in
theorem Algebra.continuousOn (hf : T.Algebra g d f) : ContinuousOn f T.box :=
  fun _ hx => (hf.diff hg hx).continuousAt.continuousWithinAt

include hg in
theorem Algebra.level (hf : T.Algebra g d f) (hh : T.Algebra g d h)
    (hn : ∀ x ∈ T.box, 0 ≤ f x) (hb : RegularBound B r (d + 2*B + 2*B) N) :
    ENat.card (ConnectedComponents {x : T.box | f x.val = 0 ∧ 0 < h x.val}) ≤ (N : ℕ∞) := by
  classical
  let U := T.box
  have hU := box_open T.lo T.hi
  let S := {x : U | f x.val = 0 ∧ 0 < h x.val}
  apply ENat.forall_natCast_le_iff_le.mp
  intro k hk
  change (k : ℕ∞) ≤ ENat.card (ConnectedComponents S) at hk
  rw [← encard_univ] at hk
  obtain ⟨u, _, hu⟩ := (le_encard_iff_exists_fin_injective _ k).mp hk
  choose x hx using fun i => ConnectedComponents.surjective_coe (u i)
  have hi : Injective (fun i => ConnectedComponents.mk (x i)) :=
    fun i j he => hu ((hx i).symm.trans (he.trans (hx j)))
  obtain ⟨K, p, hc, hd, hr, hy⟩ := barrier (fun i => (x i).val)
  let g' := fun y => h y * eval y p
  have hdim : T.dim ≤ B := by simpa using T.chain.dim_le
  have hg' : T.Algebra g (d + 2*B) g' := hh.mul (.base (Output.polynomial p (hd.trans (by omega))))
  have ht (t : ℝ) : T.Algebra g (d + 2*B) (tilt f g' t) :=
    (hf.mono (Nat.le_add_right _ _)).tilted hg' t
  apply Nat.cast_le.mpr
  refine Morse.level_sample hU hc x hi f g' (hf.continuousOn hg) (hg'.continuousOn hg) hn ?_ ?_ ?_ ?_
  · exact fun i => ⟨(hr i).1, (x i).prop.1, mul_pos (x i).prop.2 (hr i).2⟩
  · intro y hmem hf₀ hp
    have h := pos_of_mul_pos_left hp (hy y hmem).1
    exact ⟨⟨hf₀, h⟩, (hy y hmem).2 (pos_of_mul_pos_right hp h.le)⟩
  · exact fun t _ _ hy' => ⟨(ht t).diff hg hy', (ht t).jet_diff hg hy'⟩
  · exact fun t _ c => (ht t).jet_bound hg hb c

theorem base_bound (hb : ∀ n s t, RegularCounts n s B d t → t ≤ N) : RegularBound B 0 d N := by
  classical
  intro T g hg F hF
  choose P hd he using fun i => (hF i).zero_rows
  let Q : Tests (Fin T.dim) T.length d := ⟨P, hd⟩
  apply Set.encard_le_coe_iff_finite_ncard_le.mpr
  apply finite_of_bounded_samples
  intro S hS
  have hz (z) (h : z ∈ S.image complexify) : T.chain.IsRegularZero Q z := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hK, hzero, hreg⟩ := hS hx
    have hreal : T.chain.system Q ∘ complexify =ᶠ[nhds x] complexify ∘ F := by
      filter_upwards [(box_open _ _).mem_nhds hK] with y hy
      exact funext (fun i => he i y hy)
    exact T.chain.real_regular Q (T.within _ hK) hreal
      (differentiableAt_pi.mpr (fun i => (hF i).diff hg hK)) hzero hreg
  have hc : RegularCounts T.dim T.A.euler.card B d S.card := by
    simpa only [Fintype.card_fin, Finset.card_image_of_injective S complexify_injective] using
      RegularCounts.mk T.chain Q (S.image complexify) hz
  exact_mod_cast hb _ _ _ hc

end

end SharpLN.Annular.Rectangle
