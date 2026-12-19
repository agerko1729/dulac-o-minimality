module

public import SharpLN.SmoothPalette
public import SharpLN.SmoothColorCosts

@[expose] public section

/-!
# Quantitative refinement with tangent tests

The labels of an implicit piece are first tested on that
piece. At full dimension they are inherited by subpieces.
On every lower dimensional subpiece one repeats the test
with its new tangent space.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent

noncomputable section

set_option autoImplicit false

variable {m d D t n : ℕ} {a : ℕ → ℕ} {β : Type} {S : Set (Space m)} {g : Color m β}

def TestCost (S : Set (Space m)) (g : Color m β) (d t : ℕ) : Prop :=
  ∀ D, d ≤ D → ∀ P : Patch m D, P.r ≤ m → P.source ⊆ S →
    PatternBudget P.source (fun x => g x (P.plane x)) ((D+2)^t)

theorem Colored.next (a t k D : ℕ) {s : Fin n → Set (Space m)}
    (hn : n ≤ (D+2)^growth a t)
    (hc : ∀ i, Colored g (s i) (((D+2)^growth a t+2)^score a t k)) :
    Colored g (⋃ i, s i) ((D+2)^score a t (k+1)) := by
  have h := score_next a t k D
  exact Colored.combine hc ((Nat.mul_le_mul_right _ hn).trans h)
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans h)

theorem Patch.refine_colors (P : Patch m D) (ha : LabeledCover a) (h : TestCost S g d t)
    (k : ℕ) (hd : d ≤ D) (hs : P.source ⊆ S) (hk : m < P.r + k) :
    Colored g P.source ((D+2)^score (a m) t k) := by
  induction k generalizing D with
  | zero =>
    refine Colored.single ?_ (price_up D (score_pos _ _ _)) (Nat.one_le_pow _ _ (by omega))
    intro x hx
    have := P.dim hx
    omega
  | succ k ih =>
    by_cases hr : P.r ≤ m
    swap
    · refine Colored.single ?_ (price_up D (score_pos _ _ _)) (Nat.one_le_pow _ _ (by omega))
      intro x hx
      have := P.dim hx
      omega
    obtain ⟨n,hn,c,hc,h₁⟩ := ha.determined P.cost (h D hd P hr hs)
    let C := (D+2)^growth (a m) t
    have hC : D ≤ C := price_up D (growth_bound _ _)
    have hu := growth_cost (a m) t D
    let u (i) : Patch m C := (c i).raise hu
    rw [hc]
    refine Colored.next (a m) t k D (hn.trans hu) fun i => ?_
    have hi : (u i).source ⊆ P.source := hc.symm ▸ subset_iUnion (fun j => (c j).source) i
    by_cases h' : (u i).r ≤ P.r
    · have he : (u i).constant g := by
        intro x hx y hy
        rw [(u i).plane_eq P hi h' hx,(u i).plane_eq P hi h' hy]
        exact h₁ i x hx y hy
      exact Colored.single (P := u i) he (price_up C (score_pos _ _ _)) (Nat.one_le_pow _ _ (by omega))
    · exact ih _ (hd.trans hC) (hi.trans hs) (by omega)

theorem colored_of_labeled (ha : LabeledCover a) (hs : SignBudget id S d) (h : TestCost S g d t) :
    Colored g S ((d+2)^colorCost a m t) := by
  obtain ⟨n,hn,c,hc⟩ := ha.smooth m d S hs
  have hu : (d+2)^a m ≤ (d+2)^growth (a m) t := by
    exact (Nat.pow_le_pow_left (by omega) _).trans (growth_cost _ _ _)
  rw [hc]
  refine Colored.next (a m) t (m+1) d (hn.trans hu) fun i => ?_
  let T := (c i).raise hu
  exact T.refine_colors ha h (m+1) (price_up _ (growth_bound _ _))
    (hc.symm ▸ subset_iUnion (fun j => (c j).source) i) (by omega)

theorem TestCost.of_tests {ι : Type} [Fintype ι] {p : Color m (ι → Prop)}
    (h : ∀ D, d ≤ D → ∀ P : Patch m D, P.r ≤ m → P.source ⊆ S → ∀ i,
      SignBudget id {x | x ∈ P.source ∧ p x (P.plane x) i} ((D+2)^t)) :
    TestCost S p d (Fintype.card ι + t) := by
  intro D hd P hr hs
  refine (PatternBudget.of_tests (h D hd P hr hs)).mono ?_
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))

end
end SharpLN.SmoothSA
