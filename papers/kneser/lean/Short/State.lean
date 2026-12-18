import Short.Stream
import Short.Measure

/-! A state consists of a depth per block. Unpeeled centres have depth zero. -/
noncomputable section
open scoped Classical
namespace Short
open Flat

variable {B : Type} {R : Type*} [CommRing R] {d : ℕ}
abbrev Heads (k : B → ℕ) := {b // k b = 0}
abbrev Vars (d : ℕ) (k : B → ℕ) := (Σ _ : B, Fin (d+1)) ⊕ (B ⊕ Heads k)
variable (W : B → Stream d) (k : B → ℕ)

def Separated : Prop := ∀ i j : B, i ≠ j → ∀ n m : ℕ,
  (W i).s n ≤ (W j).s m → Negl ((W i).s n) ((W j).s m)⁻¹

def Bounded (g : R →+* Hyperreal) : Prop :=
  ∀ a, ∃ C : ℝ, |g a| ≤ Hyperreal.ofReal C

theorem Bounded.mod {g : R →+* Hyperreal} (hg : Bounded g) {x : Hyperreal}
    (hx : ∀ C : ℝ, Hyperreal.ofReal C ≤ x) (a : R) : Mod x (g a) := by
  obtain ⟨c,hc⟩ := hg a
  exact ⟨1, by simpa using hc.trans (hx c)⟩

def values : Vars d k → Hyperreal
  | .inl ⟨b,r⟩ => (W b).jet (k b) r
  | .inr (.inl b) => (W b).time
  | .inr (.inr b) => (W b.val).s 0

def inc (i : B) (b : B) : ℕ := if i = b then k b + 1 else k b
@[simp] theorem inc_self (i : B) : inc k i i = k i + 1 := by simp [inc]
theorem inc_other {i b : B} (h : i ≠ b) : inc k i b = k b := if_neg h

theorem Stream.two (U : Stream d) (n : ℕ) : 2 ≤ U.s n := U.large n 2

theorem mod_values {x : Hyperreal} (h : ∀ i, (W i).s (k i) ≤ x)
    (v : Vars d k) : Mod x (values W k v) := by
  rcases v with ⟨b,r⟩ | (b | ⟨b,hb⟩)
  · exact ((W b).mjet _ r).mono ((W b).two _) (h b)
  · exact ((W b).mtime _).mono ((W b).two _) (h b)
  · change Mod x ((W b).s 0)
    rw [← hb]
    exact (Mod.self ((W b).two _)).mono ((W b).two _) (h b)

variable [Fintype B] [Nonempty B]

theorem largest_exists : ∃ i, ∀ j, (W j).s (k j) ≤ (W i).s (k i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun b : B => (W b).s (k b)) Finset.univ_nonempty
  exact ⟨i, fun j => hi _ (Finset.mem_univ j)⟩

def largest : B := (largest_exists W k).choose
def scale : Hyperreal := (W (largest W k)).s (k (largest W k))
theorem le_scale (b : B) : (W b).s (k b) ≤ scale W k := (largest_exists W k).choose_spec b
theorem scale_two : 2 ≤ scale W k := (W _).two _
theorem scale_large (c : ℝ) : Hyperreal.ofReal c ≤ scale W k := (W _).large _ c

def advance := inc k (largest W k)

theorem scale_step : scale W (advance W k) ≤ scale W k := by
  let j := largest W (advance W k)
  change (W j).s (inc k (largest W k) j) ≤ _
  apply le_trans _ (le_scale W k j)
  unfold inc
  split
  · exact (W j).dec _
  · rfl

theorem scale_gap (hs : Separated W) :
    Negl (scale W (advance W k)) (scale W k)⁻¹ := by
  let i := largest W k
  let j := largest W (advance W k)
  change Negl ((W j).s (inc k i j)) ((W i).s (k i))⁻¹
  by_cases h : i = j
  · rw [← h, inc_self]
    exact (W i).gap _
  · rw [inc_other k h]
    exact hs j i (Ne.symm h) _ _ (le_scale W k j)

def rank (g : R →+* Hyperreal) : ℕ∞ := height (scale W k) g (values W k)

end Short
