module

public import SharpPfaffian.Chain.Substitution
public import SharpPfaffian.Tower.System

@[expose] public section

/-!
# Bounds for a chain of partial coefficient substitutions

One step increases format by a quantity linear in the original
format and multiplies the degree by that same quantity. In
particular the degree remains linear in the original degree,
uniformly for all systems at the specified format.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Tower Contact Triangular

namespace Chain

def jump (F : ℕ) := 8*(F+2)
def format (F k : ℕ) := F + k*jump F
def degree (F D k : ℕ) := D*(jump F)^k

theorem format_next (F k : ℕ) : format F (k+1) = format F k + jump F := by
  unfold format; ring

theorem degree_next (F D k : ℕ) : degree F D (k+1) = degree F D k * jump F := by
  rw [degree, pow_succ, degree, mul_assoc]

theorem format_ge (F k : ℕ) : F ≤ format F k := Nat.le_add_right _ _

theorem degree_ge (F D k : ℕ) : D ≤ degree F D k :=
  Nat.le_mul_of_pos_right _ (pow_pos (by unfold jump; omega) _)

variable {p n F D : ℕ} {A : Assignment} (T : System A)

theorem charge_test {a w k : ℕ} {X : Set (RealSpace a)}
    (hd : 0 < D) (ha : a ≤ F+2) (hw : w ≤ 3*F+5)
    (h : Test A (format F k) (degree F D k) w (fun z => z ∈ X)) :
    Cost A a X (format F (k+1)) (degree F D (k+1)) := by
  rw [format_next, degree_next]
  have hp := degree_ge F D k
  let d := degree F D k
  have he : (d+1)*w ≤ d*jump F := by
    calc
      _ ≤ (d*2)*w := Nat.mul_le_mul_right _ (by unfold d; omega)
      _ = d*(2*w) := (mul_assoc _ _ _)
      _ ≤ _ := Nat.mul_le_mul_left _ (by unfold jump; omega)
  exact h.cost.enlarge (by unfold jump; omega) he

namespace Data

variable {g : Data p n} (hg : g.Charged A F D)

include hg

/-- The cost of the next coordinate in the next scalar stage. -/
theorem coordinate (i : Fin n)
    (hb : g.budget (T.atom i.val) i.val (format F i.val) (degree F D i.val)) :
    Cost (T.atom (i.val+1)) (p+1) (g.coordGraph i) (format F (i.val+1)) (degree F D (i.val+1)) := by
  let U := fun j : Fin p => g.scalarDomain (g.rule i j)
  let Q := fun j : Fin p => g.scalarRule (g.rule i j)
  have hn := hg.arity
  have hf := format_ge F (i.val+1)
  have hd := hg.positive.trans_le (degree_ge F D (i.val+1))
  have h : Scalar (T.atom i.val) g.domain (g.coord i) U Q (format F (i.val+1))
      (degree F D (i.val+1)) := by
    refine ⟨by have := i.isLt; omega, hd, g.open_set, fun x hx => contDiffAt_pi.mp (g.solution x hx) i,
      (T.base i.val hg.domain).enlarge hf (degree_ge _ _ _), ?_, ?_, ?_⟩
    · intro j
      have hc := (T.base i.val (hg.rule i j)).enlarge (format_ge F i.val) (degree_ge F D i.val)
      have hs : GraphTest (T.atom i.val) (format F i.val) (degree F D i.val)
          (2+n*2+(1+2)+n) (U j) (Q j) :=
        g.scalar_test _ hb (hn.trans (format_ge _ _)) hc ((T.sharp _).arity _ _ _ _ hc)
      exact charge_test hg.positive (by omega) (by omega) (hs Fin.castSucc (Fin.last (p+1)))
    · intro j z hz
      refine ⟨hz.1, ?_⟩
      have he : z = Fin.snoc (Fin.init z) (g.f (Fin.init z) i) := by
        simpa [hz.2, coord] using (Fin.snoc_init_self z).symm
      rw [he, g.attained _ hz.1]
      exact g.defined _ _ _ hz.1
    · intro x hx u
      change fderiv ℝ (fun y => g.f y i) x u = _
      rw [g.equation i x hx u]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Q, scalarRule, Function.comp_apply, coord, g.attained _ hx]
  exact T.scalar (.graph h)

/-- After k stages all earlier coordinates are available together. -/
theorem stages (k : ℕ) :
    g.budget (T.atom k) k (format F k) (degree F D k) := by
  have ha (k : ℕ) := (T.base k hg.domain).enlarge (format_ge F k) (degree_ge F D k)
  induction k with
  | zero => exact ⟨ha 0, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    refine ⟨ha _, fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · have ht := T.retain (Nat.le_succ k) (ih.2 i hi)
      rw [format_next, degree_next]
      exact ht.enlarge (by omega) (Nat.le_mul_of_pos_right _ (by unfold jump; omega))
    · exact coordinate T hg i ih

theorem joint_cost :
    Cost (T.atom n) (p+n) g.graph (format F (n+1)) (degree F D (n+1)) := by
  have hn := hg.arity
  have h := g.graph_test (stages T hg n) (hn.trans (format_ge _ _))
  exact charge_test hg.positive (by omega) (by omega) h

theorem output_cost {a r : ℕ} (s : Fin a → Fin (p+r) ⊕ Fin n) (B : Set (RealSpace a))
    (hr : p+r ≤ F) (hc : Cost A a B F D) :
    Cost (T.atom n) (p+r) (g.test s B) (format F (n+1)) (degree F D (n+1)) := by
  have hn := hg.arity
  have hb := (T.base n hc).enlarge (format_ge F n) (degree_ge F D n)
  have h := g.output_test s B (stages T hg n) (hn.trans (format_ge _ _)) hb
    ((T.sharp n).arity _ _ _ _ hb)
  exact charge_test hg.positive (by omega) (by omega) h

end Data
end Chain

end SharpLN.Extension
