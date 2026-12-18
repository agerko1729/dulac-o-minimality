module

public import SharpLN.ExpCrossingDescent
public import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterating the compact exponential descent

The partition hypotheses describe the geometric construction that must
be supplied for the base. In particular they do not assert a bound for
intersections with any positive number of exponential equations. A
compact exhaustion is expressed by coverage of finite samples.
-/

@[expose] public section

noncomputable section

namespace SharpLN.ExpCrossing

open Set

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

/-- Compact or other approximants need only capture each finite sample.
Distinct components of the target stay distinct in every subset. -/
theorem component_exhaustion {A : Set X} {K : ℕ}
    (h : ∀ s : Finset X, (s : Set X) ⊆ A → ∃ B : Set X,
      (s : Set X) ⊆ B ∧ B ⊆ A ∧ ENat.card (ConnectedComponents B) ≤ K) :
    ENat.card (ConnectedComponents A) ≤ K := by
  classical
  choose p hp using (ConnectedComponents.surjective_coe (α := A))
  have hb (s : Finset (ConnectedComponents A)) : s.card ≤ K := by
    let t := s.image fun i => (p i).val
    have ht : (t : Set X) ⊆ A := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (p j).property
    obtain ⟨B, htB, hBA, hB⟩ := h t ht
    let v : ↥s → B := fun j =>
      ⟨(p j.val).val, htB (Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩)⟩
    let inc : B → A := inclusion hBA
    have hc : Continuous inc := continuous_inclusion _
    have hi : Function.Injective (ConnectedComponents.mk ∘ v) := by
      intro i j he
      have hd : v i ∈ connectedComponent (v j) := ConnectedComponents.coe_eq_coe'.mp he
      have hh : p i.val ∈ connectedComponent (p j.val) :=
        hc.image_connectedComponent_subset _ ⟨v i, hd, rfl⟩
      have heq := ConnectedComponents.coe_eq_coe'.mpr hh
      exact Subtype.ext ((hp i.val).symm.trans (heq.trans (hp j.val)))
    have hs := (ENat.card_le_card_of_injective hi).trans hB
    simpa using hs
  rcases finite_or_infinite (ConnectedComponents A) with hfin | hinf
  · let _ := Fintype.ofFinite (ConnectedComponents A)
    simpa using hb Finset.univ
  · obtain ⟨U, _, hu, hsize⟩ :=
      (Set.infinite_univ : (univ : Set (ConnectedComponents A)).Infinite).exists_subset_ncard_eq (K + 1)
    rw [ncard_eq_toFinset_card _ hu] at hsize
    have := hb hu.toFinset
    omega

/-- Increase the format through all `j` descents in advance. Each step
inflates the component exponent by at most `2(q+1)` at that format. -/
def exponent (m q e : ℕ → ℕ) (j F : ℕ) : ℕ :=
  let H := (m^[j]) F
  (2 * (q H + 1)) ^ j * (e H + 1)

theorem exponent_primrec {m q e : ℕ → ℕ} (hm : Primrec m) (hq : Primrec q)
    (he : Primrec e) : Primrec₂ (exponent m q e) := by
  have h : Primrec (fun x : ℕ × ℕ => (m^[x.1]) x.2) :=
    Primrec.nat_iterate .fst .snd (hm.comp₂ .right)
  have hp : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact (Primrec.nat_mul.comp
    (hp.comp (Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp (hq.comp h))) .fst)
    (Primrec.succ.comp (he.comp h))).to₂

private theorem exponent_step {m q e : ℕ → ℕ} (hm : ∀ F, F ≤ m F) (hq : Monotone q)
    (j F : ℕ) : q F * (1 + exponent m q e j (m F)) ≤ exponent m q e (j + 1) F := by
  have grow (k : ℕ) : F ≤ (m^[k]) F := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hm _)
  let H := (m^[j]) (m F)
  have hF : q F ≤ q H + 1 := (hq (grow (j + 1))).trans (Nat.le_succ _)
  have he : 0 < exponent m q e j (m F) := by unfold exponent; positivity
  calc
    _ ≤ (q H + 1) * (2 * exponent m q e j (m F)) := Nat.mul_le_mul hF (by omega)
    _ = _ := by simp only [exponent, Function.iterate_succ_apply, pow_succ, H]; ring

/-- Data needed at the base, before intersections with exponential
graphs. The selected pieces need not partition the test. They cover
points without moving arcs and admit controlled compact exhaustions.
This hypothesis must be proved separately for the intended LN costs. -/
structure Descent {r : ℕ} (x y : Fin r → X → ℝ) (cost : ℕ → ℕ → Set X → Prop)
    (c : ℕ → X → ℝ) (size : ℕ) (m q e : ℕ → ℕ) : Prop where
  base : ∀ F D A, cost F D A → IsCompact A →
    ENat.card (ConnectedComponents A) ≤ ((D + 2) ^ e F : ℕ)
  select : ∀ (j : Fin r) F D A, cost F D A → IsCompact A →
    ∃ (n : ℕ) (T : Fin n → Set X),
      n ≤ (D + 2) ^ q F ∧
      (∀ i, TransversePiece x y j (T i)) ∧
      (∀ z ∈ A ∩ prefixSet x y (j.val + 1), (∀ i, z ∉ T i) →
        Moving c size (A ∩ prefixSet x y (j.val + 1)) z) ∧
      (∀ i (s : Finset X), (s : Set X) ⊆ T i → ∃ D' U,
        D' + 2 ≤ (D + 2) ^ q F ∧ cost (m F) D' U ∧ IsCompact U ∧
        (s : Set X) ⊆ U ∧ U ⊆ T i)

variable {r size : ℕ} {x y : Fin r → X → ℝ} {cost : ℕ → ℕ → Set X → Prop}
  {c : ℕ → X → ℝ} {m q e : ℕ → ℕ}

/-- The polynomial bound follows by induction on the number of graph
equations. Compact exhaustions eliminate a compactness requirement on
the lower-prefix pieces themselves. -/
theorem Descent.bound [T2Space X] (h : Descent x y cost c size m q e)
    (hx : ∀ i, Continuous (x i)) (hy : ∀ i, Continuous (y i))
    (hc : ∀ i < size, Continuous (c i)) (hm : ∀ u, u ≤ m u) (hq : Monotone q)
    {j F D : ℕ} (hj : j ≤ r) {A : Set X} (hA : cost F D A) (hk : IsCompact A) :
    ENat.card (ConnectedComponents ↥(A ∩ prefixSet x y j)) ≤
      ((D + 2) ^ exponent m q e j F : ℕ) := by
  induction j generalizing F D A with
  | zero =>
      have hp : prefixSet x y 0 = univ := by ext; simp [prefixSet]
      rw [hp, inter_univ]
      apply (h.base F D A hA hk).trans
      have he : e F ≤ exponent m q e 0 F := by simp [exponent]
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < D + 2) he
  | succ j ih =>
      let a : Fin r := ⟨j, by omega⟩
      obtain ⟨n, T, hn, hT, hmove, hex⟩ := h.select a F D A hA hk
      let Z := ((D + 2) ^ q F) ^ exponent m q e j (m F)
      have hb (i : Fin n) : ENat.card (ConnectedComponents ↥(T i ∩ prefixSet x y j)) ≤ Z := by
        apply component_exhaustion
        intro s hs
        obtain ⟨D', U, hD', hU, hu, hsU, hUT⟩ := hex i s (hs.trans inter_subset_left)
        refine ⟨U ∩ prefixSet x y j, subset_inter hsU (hs.trans inter_subset_right),
          inter_subset_inter_left _ hUT, ?_⟩
        apply (ih (by omega) hU hu).trans
        exact_mod_cast Nat.pow_le_pow_left hD' (exponent m q e j (m F))
      have hnum : n * Z ≤ (D + 2) ^ exponent m q e (j + 1) F := calc
        _ ≤ (D + 2) ^ q F * Z := Nat.mul_le_mul_right Z hn
        _ = (D + 2) ^ (q F * (1 + exponent m q e j (m F))) := by
          simp only [Z, mul_add, mul_one, pow_add, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (exponent_step hm hq j F)
      calc
        _ ≤ ∑ i, ENat.card (ConnectedComponents ↥(T i ∩ prefixSet x y j)) :=
          prefix_component_step hx hy a hk T hT hc hmove
        _ ≤ ∑ _i : Fin n, (Z : ℕ∞) := Finset.sum_le_sum fun i _ => hb i
        _ = ((n * Z : ℕ) : ℕ∞) := by simp
        _ ≤ _ := by exact_mod_cast hnum

private theorem exponent_mono (hm : ∀ F, F ≤ m F) (hq : Monotone q) (he : Monotone e)
    (F : ℕ) : Monotone (fun j => exponent m q e j F) := by
  apply monotone_nat_of_le_succ
  intro j
  let H := (m^[j]) F
  have hq' : q H ≤ q (m H) := hq (hm H)
  have he' : e H ≤ e (m H) := he (hm H)
  simp only [exponent, Function.iterate_succ_apply']
  change (2 * (q H + 1)) ^ j * (e H + 1) ≤ (2 * (q (m H) + 1)) ^ (j + 1) * (e (m H) + 1)
  apply Nat.mul_le_mul _ (by omega)
  exact (Nat.pow_le_pow_left (by omega : 2 * (q H + 1) ≤ 2 * (q (m H) + 1)) j).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))

/-- If the format bounds the number of rows, a single primitive
recursive exponent works independently of the equations and the
underlying space. Its inputs are the three format bounds in
`Descent`, which must themselves be supplied in the original formats. -/
theorem uniform_bound (hm : ∀ F, F ≤ m F) (hq : Monotone q) (he : Monotone e)
    (hmp : Primrec m) (hqp : Primrec q) (hep : Primrec e) :
    ∃ E : ℕ → ℕ, Primrec E ∧ ∀ {X : Type*} [TopologicalSpace X] [T2Space X]
      {r size : ℕ} {x y : Fin r → X → ℝ} {cost : ℕ → ℕ → Set X → Prop} {c : ℕ → X → ℝ},
      Descent x y cost c size m q e →
      (∀ i, Continuous (x i)) → (∀ i, Continuous (y i)) →
      (∀ i < size, Continuous (c i)) →
      ∀ {j F D : ℕ}, j ≤ r → j ≤ F → ∀ {A : Set X}, cost F D A → IsCompact A →
      ENat.card (ConnectedComponents ↥(A ∩ prefixSet x y j)) ≤ ((D + 2) ^ E F : ℕ) := by
  refine ⟨fun F => exponent m q e F F, (exponent_primrec hmp hqp hep).comp .id .id, ?_⟩
  intro X _ _ r size x y cost c h hx hy hc j F D hj hjF A hA hk
  apply (h.bound hx hy hc hm hq hj hA hk).trans
  exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < D + 2) (exponent_mono hm hq he F hjF)

end SharpLN.ExpCrossing
