module

public import PeriodPsi
public import SharpLN.ArityCosts
public import SharpLN.Regrading

@[expose] public section

/-!
# The polynomial change of degree scale in §4.7

This implication starts from an expression bound for each generator.
The geometric construction establishing that bound for general period
branches is a separate problem.
-/

set_option autoImplicit false

open SharpLN SharpLN.Filtration

namespace SharpPeriods.Boxes

def cadExponent (r : ℕ) := 1000 ^ (r + 2)

def degreeExponent (F : ℕ) := 4 * (F + 3) * (cadExponent F + 2)

def degreeScale (F D : ℕ) := (3 * D) ^ degreeExponent F

theorem degreeExponent_primrec : Primrec degreeExponent := by
  have hp : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h : Primrec cadExponent := hp.comp (.const _) (Primrec.nat_add.comp .id (.const _))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const _) (Primrec.nat_add.comp .id (.const _)))
    (Primrec.nat_add.comp h (.const _))

theorem degreeExponent_mono : Monotone degreeExponent := by
  intro F F' h
  unfold degreeExponent cadExponent
  gcongr

private theorem degreeExponent_pos (F : ℕ) : 0 < degreeExponent F := by
  unfold degreeExponent
  positivity

private theorem degree_mono {F D F' D' : ℕ} (hf : F ≤ F') (hd : D ≤ D') :
    degreeScale F D ≤ degreeScale F' D' := by
  unfold degreeScale
  by_cases h : D = 0
  · simp [h, (degreeExponent_pos F).ne']
  exact (Nat.pow_le_pow_right (by omega) (degreeExponent_mono hf)).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem degree_keep (F D : ℕ) : D ≤ degreeScale F D := by
  by_cases h : D = 0
  · simp [h]
  refine (show D ≤ (3 * D) ^ 1 by simp; omega).trans ?_
  exact Nat.pow_le_pow_right (by omega) (degreeExponent_pos F)

private theorem degree_sum (F G d e : ℕ) :
    degreeScale F d + degreeScale G e ≤ degreeScale (max F G) (d + e) := by
  refine (add_le_add (degree_mono (le_max_left F G) le_rfl)
    (degree_mono (le_max_right F G) le_rfl)).trans ?_
  unfold degreeScale
  rw [mul_add]
  exact pow_add_pow_le (by omega) (by omega) (degreeExponent_pos _).ne'

/-- Both the plain and the quantified bounds fit the same scale.
For quantified input take `F = max A r` where `r` counts all variables. -/
theorem degree_budget {A D F r : ℕ} (hd : 1 ≤ D) (ha : A ≤ F) (hr : r ≤ F) :
    (A + 3) * (D + A + 2) ^ cadExponent r ≤ degreeScale F D := by
  have hc : cadExponent r ≤ cadExponent F := by unfold cadExponent; gcongr
  have hu : F + 3 ≤ (3 * D) ^ (F + 2) :=
    Presentation.Arity.index_le_power (by omega) (F + 2)
  have hv : D + A + 2 ≤ (3 * D) ^ (F + 3) := by
    rw [pow_succ (3 * D) (F + 2)]
    exact (show D + A + 2 ≤ (F + 3) * (3 * D) by nlinarith).trans
      (Nat.mul_le_mul_right _ hu)
  calc
    _ ≤ (3 * D) ^ (F + 2) * ((3 * D) ^ (F + 3)) ^ cadExponent F :=
      Nat.mul_le_mul ((by omega : A + 3 ≤ F + 3).trans hu)
        ((Nat.pow_le_pow_right (by omega) hc).trans (Nat.pow_le_pow_left hv _))
    _ = (3 * D) ^ (F + 2 + (F + 3) * cadExponent F) := by rw [← pow_mul, ← pow_add]
    _ ≤ degreeScale F D := by
      unfold degreeScale degreeExponent
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- Superadditivity prevents losses from accumulating with formula depth.
Degree zero is preserved throughout. -/
theorem degree_transfer {L A : Assignment}
    (h : ∀ n X F D, L n X F D → Cost A n X F (degreeScale F D))
    {n F D : ℕ} {X : Set (LN.RealSpace n)} (hx : Cost L n X F D) :
    Cost A n X F (degreeScale F D) := by
  induction hx with
  | atom hX => exact h _ _ _ _ hX
  | poly p => exact (Cost.poly p).enlarge le_rfl (degree_keep _ _)
  | enlarge _ hf hd ih => exact ih.enlarge hf (degree_mono hf hd)
  | compl _ ih => exact ih.compl
  | project _ ih => exact ih.project
  | first _ ih => exact ih.first.enlarge le_rfl (degree_mono (Nat.le_succ _) le_rfl)
  | last _ ih => exact ih.last.enlarge le_rfl (degree_mono (Nat.le_succ _) le_rfl)
  | union _ _ hs ht => exact (hs.union ht).enlarge le_rfl (degree_sum _ _ _ _)
  | inter _ _ hs ht => exact (hs.inter ht).enlarge le_rfl (degree_sum _ _ _ _)

/-- Bound both cell counts and component counts with the same exponent. -/
private theorem scaled_cells (N F D e : ℕ) :
    (N + degreeScale F D + 2) ^ e ≤ (N + D + 2) ^ ((2 * degreeExponent F + 2) * e) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  let B := N + D + 2
  have hB : 2 ≤ B := by unfold B; omega
  have h : degreeScale F D ≤ B ^ (2 * degreeExponent F) := by
    rw [degreeScale, pow_mul]
    exact Nat.pow_le_pow_left (le_trans (by nlinarith : 3 * D ≤ (D + 2) ^ 2)
      (Nat.pow_le_pow_left (by unfold B; omega) _)) _
  rw [pow_add]
  let M := B ^ (2 * degreeExponent F)
  have hM : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hsq : N + 3 ≤ B ^ 2 := by have := (show N + 2 ≤ B by unfold B; omega); nlinarith
  have hmul : N + 2 ≤ M * (N + 2) := Nat.le_mul_of_pos_left _ hM
  exact (show N + degreeScale F D + 2 ≤ M * (N + 3) by change _ ≤ M at h; nlinarith).trans
    (Nat.mul_le_mul_left _ hsq)

theorem scaled_components (F D e : ℕ) :
    (degreeScale F D + 2) ^ e ≤ (D + 2) ^ ((2 * degreeExponent F + 2) * e) := by
  simpa only [zero_add] using scaled_cells 0 F D e

/-- Change the degree scale while preserving the format. -/
def regrade (A : Assignment) : Assignment := fun n X F D => A n X F (degreeScale F D)

theorem regrade_keep {A : Assignment} (ha : Rules A 0) {n F D : ℕ} {X : Set (LN.RealSpace n)}
    (h : A n X F D) : regrade A n X F D :=
  ha.closed _ _ _ _ ((Cost.atom h).enlarge le_rfl (degree_keep _ _))

theorem regrade_rules {A : Assignment} (ha : Rules A 0) : Rules (regrade A) 0 where
  arity _ _ _ _ h := ha.arity _ _ _ _ h
  closed _ _ _ _ h := ha.closed _ _ _ _
    (degree_transfer (fun _ _ _ _ hx => Cost.atom hx) h)
  definable _ _ _ _ h := ha.definable _ _ _ _ h
  generators _ _ _ _ h := regrade_keep ha (ha.generators _ _ _ _ h)

def newExponent (E : ℕ → ℕ) (F : ℕ) := (2 * degreeExponent F + 2) * E F

theorem newExponent_primrec {E : ℕ → ℕ} (he : Primrec E) : Primrec (newExponent E) :=
  Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) degreeExponent_primrec) (.const _)) he

theorem newExponent_mono {E : ℕ → ℕ} (he : Monotone E) : Monotone (newExponent E) :=
  fun _ _ h => Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ (degreeExponent_mono h)) _)
    (he h)

theorem regrade_cells {A : Assignment} {E U : ℕ → ℕ} (ha : Rules A 0) (hc : CellBounds A E U) :
    CellBounds (regrade A) (newExponent E) U := by
  intro n N F D X hN hX
  obtain ⟨m, hm, P, hp⟩ := hc n N F (degreeScale F D) X hN hX
  refine ⟨m, hm.trans (scaled_cells ..), P, fun i => regrade_keep ha ?_⟩
  exact ha.closed _ _ _ _ ((Cost.atom (hp i)).enlarge le_rfl (scaled_components ..))

end SharpPeriods.Boxes
