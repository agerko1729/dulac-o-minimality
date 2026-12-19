module

public import PeriodTriangulation.Minima

@[expose] public section

/-!
# Ordered continuous heights

Include both fixed endpoints. Intervals of length
zero are allowed, including at a fiber where heights
are distinct nearby.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- A family of `k` heights, padded by `-1` and `1`. -/
structure Levels (X : Type*) [TopologicalSpace X] (k : ℕ) where
  val : ℕ → X → ℝ
  left : ∀ x, val 0 x = -1
  right : ∀ i, k < i → ∀ x, val i x = 1
  step : ∀ i x, val i x ≤ val (i+1) x
  continuous : ∀ i, Continuous (val i)

namespace Levels

variable (H : Levels X k)

theorem mono {i j : ℕ} (h : i ≤ j) (x : X) : H.val i x ≤ H.val j x :=
  monotone_nat_of_le_succ (fun l => H.step l x) h

theorem mem (i : ℕ) (x : X) : H.val i x ∈ line := by
  have hl := H.mono (Nat.zero_le i) x
  have hr := H.mono (show i ≤ i+k+1 by omega) x
  rw [H.left] at hl
  rw [H.right (i+k+1) (by omega)] at hr
  exact ⟨hl,hr⟩

def layer (i : ℕ) (x : X) := Icc (H.val i x) (H.val (i+1) x)

theorem layer_sub (i : ℕ) (x : X) : H.layer i x ⊆ line :=
  Icc_subset_Icc (H.mem i x).1 (H.mem (i+1) x).2

theorem layer_exists (x : X) {t : ℝ} (ht : t ∈ line) : ∃ i ≤ k, t ∈ H.layer i x := by
  have aux : ∀ j, t ≤ H.val (j+1) x → ∃ i ≤ j, t ∈ H.layer i x := by
    intro j
    induction j with
    | zero =>
      exact fun h => ⟨0,le_rfl,by rw [H.left]; exact ht.1,h⟩
    | succ j ih =>
      intro h
      rcases le_total t (H.val (j+1) x) with hl | hl
      · obtain ⟨i,hi,hm⟩ := ih hl
        exact ⟨i,by omega,hm⟩
      · exact ⟨j+1,le_rfl,hl,h⟩
  apply aux k
  rw [H.right _ (by omega)]
  exact ht.2

theorem gap (x : X) (i j : ℕ) : H.val j x ∉ Ioo (H.val i x) (H.val (i+1) x) := by
  intro h
  rcases le_or_gt j i with hj | hj
  · exact h.1.not_ge (H.mono hj x)
  · exact h.2.not_ge (H.mono hj x)

def flat : Levels X 0 where
  val i _ := if i = 0 then -1 else 1
  left _ := rfl
  right i hi _ := ite_eq_right (by omega)
  step i _ := by cases i <;> norm_num
  continuous _ := continuous_const

def pull {Y : Type*} [TopologicalSpace Y] {f : Y → X} (hf : Continuous f) : Levels Y k where
  val i y := H.val i (f y)
  left y := H.left (f y)
  right i hi y := H.right i hi (f y)
  step i y := H.step i (f y)
  continuous i := (H.continuous i).comp hf

def Captures (f : X → ℝ → ℝ) : Prop :=
  ∀ x t, t ∈ line → f x t = 0 → ∃ i < k, t = H.val (i+1) x

variable {g f : X → ℝ → ℝ}

theorem next_injective (h : H.Captures g) (hc : Continuous (Function.uncurry f))
    (hd : ∀ x t, HasDerivAt (f x) (g x t) t) (i : ℕ) (x : X) : InjOn (f x) (H.layer i x) := by
  apply Minima.injective (hc.comp (continuous_const.prodMk continuous_id)).continuousOn (fun t _ => hd x t)
  intro t ht h0
  obtain ⟨j,_,rfl⟩ := h x t (H.layer_sub i x ⟨ht.1.le,ht.2.le⟩) h0
  exact H.gap x i (j+1) ht

def Interlaces (J : Levels X (k+1)) (f : X → ℝ → ℝ) : Prop :=
  ∀ i x, Minima.Picks (f x) (H.val i x) (H.val (i+1) x) (J.val (i+1) x)

theorem interlaces_exists (h : H.Captures g) (hc : Continuous (Function.uncurry f))
    (hd : ∀ x t, HasDerivAt (f x) (g x t) t) :
    ∃ J, H.Interlaces J f ∧ J.Captures f := by
  have hex : ∀ i x, ∃ z, Minima.Picks (f x) (H.val i x) (H.val (i+1) x) z :=
    fun i x => Minima.picks_exists (H.step i x) (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
  choose s hs using hex
  have hb i x := H.layer_sub i x (hs i x).1
  have hi := H.next_injective h hc hd
  have hr : ∀ i, k < i → ∀ x, s i x = 1 := by
    intro i h' x
    have hp := (hs i x).1.1
    rw [H.right _ h'] at hp
    exact le_antisymm (hb i x).2 hp
  let v : ℕ → X → ℝ := fun i => match i with
    | 0 => fun _ => -1
    | j+1 => s j
  let J : Levels X (k+1) := {
    val := v
    left _ := rfl
    right := by
      rintro (_|i) h' x
      · omega
      · exact hr i (by omega) x
    step := by
      rintro (_|i) x
      · exact (hb 0 x).1
      · exact (hs i x).1.2.trans (hs (i+1) x).1.1
    continuous := by
      rintro (_|i)
      · exact continuous_const
      · exact Minima.continuous_select (H.step i) (H.continuous i) (H.continuous (i+1)) hc (hi i) (hs i) (hb i) }
  refine ⟨J,hs,fun x t ht hz => ?_⟩
  obtain ⟨i,hk,h'⟩ := H.layer_exists x ht
  exact ⟨i,by omega,(hs i x).root h' hz (hi i x)⟩

end Levels


end SharpPeriods.Triangulating
