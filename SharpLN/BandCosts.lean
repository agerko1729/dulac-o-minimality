module

public import SharpLN.VerticalCells
public import SharpLN.FormulaCopy
public import SharpLN.FormulaSigns

@[expose] public section

/-!
# Exact costs for definable bands (§9.3)

Introduce a single fresh height for each comparison with a
section. The bounds on the resulting open band depend only on
its own base and two walls, even in a large partition.
-/

namespace SharpLN.Filtration

open LN Set MvPolynomial

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {A : Assignment} {B : Set (RealSpace n)} {f : RealSpace n → ℝ}

private def argsWall (n : ℕ) : Fin (n+1) → Formula.Arg (n+1+1) :=
  Fin.snoc (fun i => .inl i.castSucc.castSucc) (.inl (Fin.last _))

private theorem argsWall_eq (y : RealSpace (n+1)) (t : ℝ) :
    Formula.args (argsWall n) (Fin.snoc y t) = Fin.snoc (Fin.init y) t := by
  refine funext (Fin.lastCases ?_ (fun i => ?_))
  · simp [Formula.args, argsWall]
  · simp [Formula.args, argsWall, Fin.init]

private def less (i j : Fin n) : Set (RealSpace n) := {x | x i < x j}

private theorem less_cost (i j : Fin n) : Cost A n (less i j) (n+1) 3 := by
  let p : MvPolynomial (Fin n) ℝ := X j - X i
  have hd : p.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
  have he : less i j = {x | 0 < eval x p} := by ext; simp [less, p]
  rw [he]
  exact (Formula.positive_cost p).enlarge le_rfl (by omega)

private def side (B : Set (RealSpace n)) (lo : Bool) (w : Wall n) : Set (RealSpace (n+1)) :=
  {y | Fin.init y ∈ B ∧ ∀ f ∈ w, if lo then f (Fin.init y) < y (Fin.last n)
    else y (Fin.last n) < f (Fin.init y)}

private def orderTest (n : ℕ) (lo : Bool) : Set (RealSpace (n+1+1)) :=
  if lo then less (Fin.last (n+1)) (Fin.last n).castSucc
  else less (Fin.last n).castSucc (Fin.last (n+1))

private theorem side_eq (lo : Bool) :
    side B lo (some f) = Formula.existsLast
      (Formula.args (argsWall n) ⁻¹' sectionGraph B f ∩ orderTest n lo) := by
  ext y
  cases lo <;>
    simp [side, Formula.existsLast, sectionGraph, orderTest, less, argsWall_eq, and_assoc]

private theorem side_cost (lo : Bool) (w : Wall n) (hn : n+1 ≤ F) (hb : Cost A n B F D)
    (hw : ∀ f ∈ w, Cost A (n+1) (sectionGraph B f) F D) :
    Cost A (n+1) (side B lo w) (F+n+3) (D+5) := by
  cases w with
  | none =>
    have he : side B lo none = Fin.init ⁻¹' B := by ext; simp [side]
    rw [he]
    exact hb.last.enlarge (by omega) (by omega)
  | some f =>
    have h₁ := Formula.pullback (hw f rfl) hn (argsWall n)
    have h₂ : Cost A (n+1+1) (orderTest n lo) (n+1+1+1) 3 := by
      cases lo <;> exact less_cost _ _
    rw [side_eq]
    exact (Formula.existsLast_cost (h₁.inter h₂)).enlarge (by omega) (by omega)

theorem band_cost {lo hi : Wall n} (hn : n+1 ≤ F) (hb : Cost A n B F D)
    (hl : ∀ f ∈ lo, Cost A (n+1) (sectionGraph B f) F D)
    (hu : ∀ g ∈ hi, Cost A (n+1) (sectionGraph B g) F D) :
    Cost A (n+1) (band B lo hi) (F+n+3) (2*(D+5)) := by
  have he : band B lo hi = side B true lo ∩ side B false hi := by
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
  rw [he]
  exact ((side_cost true lo hn hb hl).inter (side_cost false hi hn hb hu)).enlarge (by omega) (by omega)

private theorem wall_budget (w : Wall n) (h : ∀ f ∈ w, SectionOn B f) :
    ∃ F D, ∀ f ∈ w, Cost (Atoms 0) (n+1) (sectionGraph B f) F D := by
  cases w with
  | none => exact ⟨0, 0, by simp⟩
  | some f =>
    obtain ⟨F,D,hd⟩ := (h f rfl).2
    exact ⟨F, D, by simpa using hd⟩

theorem IsCell.definable {n : ℕ} {S : Set (RealSpace n)} (h : IsCell S) : Definable S := by
  induction h with
  | start =>
    have he : (univ : Set (RealSpace 0)) = Filtration.zeros (0 : MvPolynomial (Fin 0) ℝ) := by
      ext; simp [Filtration.zeros]
    rw [he]
    exact ⟨_, _, Cost.poly _⟩
  | graph _ hf _ => exact hf.2
  | @between n B lo hi _ hl hu _ ih =>
    obtain ⟨F, D, hb⟩ := ih
    obtain ⟨G, c, hl⟩ := wall_budget lo hl
    obtain ⟨H, d, hu⟩ := wall_budget hi hu
    have hh := band_cost (F := F+G+H+n+1) (D := D+c+d) (by omega)
      (hb.enlarge (by omega) (by omega)) (fun f hf => (hl f hf).enlarge (by omega) (by omega))
      (fun g hg => (hu g hg).enlarge (by omega) (by omega))
    exact ⟨_, _, hh⟩

end

end SharpLN.Filtration
