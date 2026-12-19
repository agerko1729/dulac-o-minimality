module

public import SharpPfaffian.Chain.Data
public import SharpPfaffian.Smooth.ContactTest

@[expose] public section

/-!
# Substituting the preceding functions into a partial rule

The variable for the current scalar state is free. Earlier values
are read from their graphs. Later values can be filled arbitrarily
because of the prefix condition. No image of a solution is assumed
definable in the starting base.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Contact SmoothSA

namespace Chain

variable {p n a : ℕ} {σ : Type}

theorem read_eq (s : Fin a → Fin p ⊕ Fin n) (X : Fin p → σ) (Y : Fin n → σ) (z : σ → ℝ) :
    read s (z ∘ X) (z ∘ Y) = z ∘ (Sum.elim X Y ∘ s) := by
  funext j
  unfold read
  simp only [Function.comp_apply]
  cases s j <;> rfl

namespace Data

variable (g : Data p n) {i : Fin n} (r : Rule p n i)

/-- All earlier values, encoded by a conjunction of scalar graphs. -/
def history (s : ℕ) (x : RealSpace p) (y : RealSpace n) :=
  x ∈ g.domain ∧ ∀ j, j.val < s → y j = g.f x j

theorem history_all (x : RealSpace p) (y : RealSpace n) :
    g.history n x y ↔ x ∈ g.domain ∧ y = g.f x := by
  exact and_congr_right fun _ => ⟨fun h => funext (fun j => h j j.isLt), fun he j _ => congrFun he j⟩

def fill (i : Fin n) (x : RealSpace p) (t : ℝ) (j : Fin n) : ℝ :=
  if j.val < i.val then g.f x j else t

theorem fill_args {x : RealSpace p} {t : ℝ} {y : RealSpace n}
    (h : g.history i.val x y) (hi : y i = t) :
    r.args x (g.fill i x t) = r.args x y := by
  apply r.agree
  intro j hj
  rcases lt_or_eq_of_le hj with hj | hj
  · rw [fill, ite_eq_left hj, h.2 j hj]
  · have he := Fin.ext hj
    subst j
    simp [fill, hi]

def scalarArgs (z : RealSpace (p+1)) :=
  r.args (Fin.init z) (g.fill i (Fin.init z) (z (Fin.last p)))

def scalarDomain : Set (RealSpace (p+1)) := {z | Fin.init z ∈ g.domain ∧ g.scalarArgs r z ∈ r.domain}

def scalarRule := r.value ∘ g.scalarArgs r

theorem attained {x : RealSpace p} (hx : x ∈ g.domain) :
    g.scalarArgs r (Fin.snoc x (g.f x i)) = r.args x (g.f x) := by
  simp only [scalarArgs, Fin.init_snoc, Fin.snoc_last]
  exact g.fill_args r ⟨hx, fun _ _ => rfl⟩ rfl

theorem scalar_spec (z : RealSpace (p+1)) (b : ℝ) :
    (z ∈ g.scalarDomain r ∧ b = g.scalarRule r z) ↔
    ∃ y, g.history i.val (Fin.init z) y ∧ y i = z (Fin.last p) ∧
      r.args (Fin.init z) y ∈ r.domain ∧ b = r.value (r.args (Fin.init z) y) := by
  constructor
  · rintro ⟨⟨hx, hu⟩, hb⟩
    refine ⟨g.fill i (Fin.init z) (z (Fin.last p)), ⟨hx, ?_⟩, by simp [fill], hu, hb⟩
    exact fun j hj => ite_eq_left hj
  · rintro ⟨y, hy, hi, hu, hb⟩
    have he : g.scalarArgs r z = r.args (Fin.init z) y := g.fill_args r hy hi
    exact ⟨⟨hy.1, he.symm ▸ hu⟩, hb.trans (congrArg r.value he.symm)⟩

variable {A : Assignment} {F D s : ℕ}

def budget (A : Assignment) (s F D : ℕ) :=
  Cost A p g.domain F D ∧ ∀ i : Fin n, i.val < s → Cost A (p+1) (g.coordGraph i) F D

theorem history_test (hb : g.budget A s F D) (hn : p+n ≤ F)
    (x : Fin p → σ) (y : Fin n → σ) :
    Test A F D (2+n*2) (fun z => g.history s (z ∘ x) (z ∘ y)) := by
  have ht (j : Fin n) : Test A F D 2
      (fun z => j.val < s → z ∘ x ∈ g.domain ∧ z (y j) = g.f (z ∘ x) j) := by
    by_cases hj : j.val < s
    · have h : GraphTest A F D 2 g.domain (g.coord j) :=
        graphTest (hb.2 j hj) (by have := j.isLt; omega)
      simpa [hj, coord] using h x (y j)
    · simpa [hj] using (Test.const (A := A) (F := F) (D := D) (σ := σ) True).mono (Nat.zero_le 2)
  have hh := (Test.atom hb.1 (by omega) x).both (Test.all ht)
  rw [Fintype.card_fin] at hh
  apply hh.congr
  intro z
  exact ⟨fun h => ⟨h.1, fun j hj => (h.2 j hj).2⟩, fun h => ⟨h.1, fun j hj => ⟨h.1, h.2 j hj⟩⟩⟩

end Data
end Chain

end SharpLN.Extension
