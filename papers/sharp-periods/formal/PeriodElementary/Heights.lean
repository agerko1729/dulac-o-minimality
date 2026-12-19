module

public import PeriodTriangulation.Periods

@[expose] public section

/-!
# Recognizing all selected heights by triples of real numbers
-/

namespace SharpPeriods.Elementary

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Signs of all derivatives distinguish the selected heights
-/

section Match

open Triangulating SharpLN.Delineation

namespace Jet

variable {X : Type*} [TopologicalSpace X] {q : ℕ} (T : Tower X q) {x y : X} {a b : ℝ}

structure Match (x y : X) (a b : ℝ) : Prop where
  range : a ∈ line ↔ b ∈ line
  lower : a = -1 ↔ b = -1
  upper : a = 1 ↔ b = 1
  signs : ∀ j ≤ q, SignsEq (T.f j x a) (T.f j y b)

def Special (x : X) (a : ℝ) := a = -1 ∨ a = 1 ∨ ∃ j ≤ q, T.f j x a = 0

variable {T}

theorem Match.symm (h : Match T x y a b) : Match T y x b a :=
  ⟨h.range.symm,h.lower.symm,h.upper.symm,fun i hi => (h.signs i hi).symm⟩

theorem Match.trans {z : X} {c : ℝ} (h : Match T x y a b) (g : Match T y z b c) : Match T x z a c :=
  ⟨h.range.trans g.range,h.lower.trans g.lower,h.upper.trans g.upper,
   fun i hi => (h.signs i hi).trans (g.signs i hi)⟩

private theorem excludes {u v : ℝ} (h : SignsEq u v) (hne : u ≠ v)
    {z : ℝ} (hz : z ∈ Icc u v) : z ≠ 0 := by
  intro he
  subst z
  have h₁ := h.1
  have h₂ := h.2
  rcases eq_or_lt_of_le hz.2 with he|he
  · exact hne ((h₂.mpr he.symm).trans he)
  exact (h₁.mpr he).not_ge hz.1

theorem Match.no_root (h : Match T x x a b) (ha : a ∈ line) (hab : a < b) (j : ℕ) (hj : j ≤ q) :
    ∀ z ∈ Icc a b, T.f j x z ≠ 0 := by
  have hb := h.range.mp ha
  induction j with
  | zero => exact fun z hz => T.nonzero _ _ ⟨ha.1.trans hz.1,hz.2.trans hb.2⟩
  | succ j ih =>
    have hv : ContinuousOn (T.f (j+1) x) (Icc a b) :=
      ((T.continuous _).comp (continuous_const.prodMk continuous_id)).continuousOn
    have hi : InjOn (T.f (j+1) x) (Icc a b) :=
      Minima.injective hv (fun t _ => T.deriv j hj x t) (fun t ht => ih (by omega) t ⟨ht.1.le,ht.2.le⟩)
    have hl : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
    have hr : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
    have he : T.f (j+1) x a ≠ T.f (j+1) x b := fun he => hab.ne (hi hl hr he)
    intro z hz
    rcases hv.strictMonoOn_of_injOn_Icc' hab.le hi with hg|hg
    · exact excludes (h.signs _ hj) he ⟨hg.monotoneOn hl hz hz.1,hg.monotoneOn hz hr hz.2⟩
    exact excludes (h.signs _ hj).symm he.symm ⟨hg.antitoneOn hz hr hz.2,hg.antitoneOn hl hz hz.1⟩

theorem Match.unique (h : Match T x x a b) (ha : a ∈ line) (he : Special T x a) : a = b := by
  rcases he with hl|hr|⟨j,hj,he⟩
  · exact hl.trans (h.lower.mp hl).symm
  · exact hr.trans (h.upper.mp hr).symm
  rcases lt_trichotomy a b with hh|hh|hh
  · exact (h.no_root ha hh j hj a ⟨le_rfl,hh.le⟩ he).elim
  · exact hh
  exact (h.symm.no_root (h.range.mp ha) hh j hj a ⟨hh.le,le_rfl⟩ he).elim

end Jet

end Match

/-!
## Recognizing all selected heights by triples of real numbers
-/

section Picks

open Triangulating

namespace Jet

variable {X : Type*} [TopologicalSpace X] {q : ℕ} (T : Tower X q) {x y : X}

theorem special (x : X) (j : ℕ) (hj : j ≤ q) (i : ℕ) : Special T x ((T.row j hj).val i x) := by
  induction j generalizing i with
  | zero =>
    rcases i with _|i
    · exact .inl ((T.row 0 hj).left x)
    exact .inr (.inl ((T.row 0 hj).right _ (by omega) x))
  | succ j ih =>
    rcases i with _|i
    · exact .inl ((T.row _ hj).left x)
    have h := T.interlaces (j := j) hj i x
    rcases eq_or_lt_of_le h.1.1 with hl|hl
    · rw [← hl]; exact ih (by omega) i
    rcases eq_or_lt_of_le h.1.2 with hr|hr
    · rw [hr]; exact ih (by omega) (i+1)
    let t := (T.row (j+1) hj).val (i+1) x
    have hs : IsLocalMin ((T.f (j+1) x)^2) t := by
      filter_upwards [Ioo_mem_nhds hl hr] with u hu
      exact sq_le_sq.mpr (h.2 _ ⟨hu.1.le,hu.2.le⟩)
    have he := hs.hasDerivAt_eq_zero ((T.deriv j hj x t).pow 2)
    simp only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one,mul_eq_zero,OfNat.ofNat_ne_zero,false_or] at he
    exact .inr (.inr (he.elim (fun h => ⟨j+1,hj,h⟩) (fun h => ⟨j,by omega,h⟩)))

def Triple (x y : X) :=
  ∀ a b u : ℝ, ∃ a' b' u' : ℝ, Match T x y a a' ∧ Match T x y b b' ∧ Match T x y u u' ∧
    ∀ j ≤ q, Minima.Picks (T.f j x) a b u → Minima.Picks (T.f j y) a' b' u'

variable {T}

theorem Triple.rows (h : Triple T x y) (j : ℕ) (hj : j ≤ q) (i : ℕ) :
    Match T x y ((T.row j hj).val i x) ((T.row j hj).val i y) := by
  obtain ⟨a,b,_,hl,hr,_⟩ := h (-1) 1 0
  rw [hl.lower.mp rfl] at hl
  rw [hr.upper.mp rfl] at hr
  induction j generalizing i with
  | zero =>
    rcases i with _|i
    · rwa [Levels.left,Levels.left]
    rwa [Levels.right _ _ (by omega),Levels.right _ _ (by omega)]
  | succ j ih =>
    rcases i with _|i
    · rwa [Levels.left,Levels.left]
    have hj' : j ≤ q := Nat.le_of_succ_le hj
    let A := T.row j hj'
    let B := T.row (j+1) hj
    obtain ⟨a,b,u,ha,hb,hu,hp⟩ := h (A.val i x) (A.val (i+1) x) (B.val (i+1) x)
    have hh (k : ℕ) {v : ℝ} (he : Match T x y (A.val k x) v) : A.val k y = v :=
      ((ih hj' k).symm.trans he).unique (A.mem k y) (special T y j hj' k)
    have hq := hp _ hj (T.interlaces hj i x)
    rw [← hh i ha,← hh (i+1) hb] at hq
    have he : u = B.val (i+1) y := hq.unique (T.interlaces hj i y)
      ((T.continuous _).comp (continuous_const.prodMk continuous_id)).continuousOn
      (A.next_injective (T.rows j hj').property (T.continuous _) (T.deriv j hj) i y)
    exact he ▸ hu

theorem Triple.reads (h : Triple T x y) (i : ℕ) {u v : ℝ} (he : Match T x y u v) :
    T.levels.val i x = u ↔ T.levels.val i y = v := by
  have hh := h.rows q le_rfl i
  constructor
  · rintro rfl
    exact (hh.symm.trans he).unique (T.levels.mem i y) (special T y q le_rfl i)
  rintro rfl
  exact (hh.trans he.symm).unique (T.levels.mem i x) (special T x q le_rfl i)

end Jet

end Picks

end
end SharpPeriods.Elementary
