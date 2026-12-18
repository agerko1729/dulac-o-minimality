module

public import SharpLN.MorseBox
public import SharpLN.RealOutputs
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# Counting real components on normalized product charts

The level with exactly `r` active tests pulls back to an equation
and a strict inequality. The cost of making the inequality vanish
on the compact barrier is at most twice the base dimension in degree.
Only regular square systems in the original normalized chain are used.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular

open Morse MvPolynomial Set Function FiberDescent
open scoped Topology

noncomputable section

variable {n m B d e N D q : ℕ} {l : ℝ} {A : Product (Fin n)}
  {G : Chain A l m B} {a b : R n}

theorem Output.continuousOn {U : Set (R n)} (ho : IsOpen U) (hK : ∀ x ∈ U, complexify x ∈ A.K 1)
    {f : R n → ℝ} (hf : Output G U d f) : ContinuousOn f U := by
  obtain ⟨H, _, he⟩ := hf
  exact fun _ hx => (G.real_output_diff U ho hK f H he hx).continuousAt.continuousWithinAt

/-- One equation and one strict inequality. The equation is a nonnegative function. -/
theorem level_count (hK : ∀ x ∈ box a b, complexify x ∈ A.K 1)
    {f g : R n → ℝ} (hf : Output G (box a b) d f) (hg : Output G (box a b) d g)
    (hn : ∀ x ∈ box a b, 0 ≤ f x)
    (hb : ∀ M, RegularCounts n A.euler.card B (d + 2*n + B) M → M ≤ N) :
    ENat.card (ConnectedComponents {x : box a b | f x.val = 0 ∧ 0 < g x.val}) ≤ (N : ℕ∞) := by
  classical
  let U := box a b
  have hU := box_open a b
  let S := {x : U | f x.val = 0 ∧ 0 < g x.val}
  apply ENat.forall_natCast_le_iff_le.mp
  intro k hk
  change (k : ℕ∞) ≤ ENat.card (ConnectedComponents S) at hk
  rw [← encard_univ] at hk
  obtain ⟨u, _, hu⟩ := (le_encard_iff_exists_fin_injective _ k).mp hk
  choose x hx using fun i => ConnectedComponents.surjective_coe (u i)
  have hi : Injective (fun i => ConnectedComponents.mk (x i)) :=
    fun i j he => hu ((hx i).symm.trans (he.trans (hx j)))
  obtain ⟨K, p, hc, hd, hr, hy⟩ := barrier (fun i => (x i).val)
  let g' := fun y => g y * eval y p
  have hg' : Output G U (d + 2*n) g' := hg.mul (Output.polynomial p hd)
  have ht (t : ℝ) : Output G U (d + 2*n) (tilt f g' t) :=
    (hf.mono (Nat.le_add_right _ _)).tilted hg' t
  apply Nat.cast_le.mpr
  refine Morse.level_sample hU hc x hi f g' (hf.continuousOn hU hK)
    (hg'.continuousOn hU hK) hn ?_ ?_ ?_ ?_
  · exact fun i => ⟨(hr i).1, (x i).prop.1, mul_pos (x i).prop.2 (hr i).2⟩
  · intro y hmem hf₀ hp
    have h := pos_of_mul_pos_left hp (hy y hmem).1
    exact ⟨⟨hf₀, h⟩, (hy y hmem).2 (pos_of_mul_pos_right hp h.le)⟩
  · intro t _ y hy'
    obtain ⟨H, _, he⟩ := ht t
    exact ⟨G.real_output_diff U hU hK _ H he hy', G.jet_diff U hU hK _ H he hy'⟩
  · intro t _ c
    obtain ⟨H, hD, he⟩ := ht t
    exact G.jet_bound U hU hK _ H hD he c _ hb

/-- The set can be a continuous image or a graph. Complexity is
charged to the pulled-back condition. -/
theorem Chain.sign_count {X : Type*} [TopologicalSpace X]
    {w : box a b → X} {S : Set X} (hw : Continuous w) (hs : S ⊆ range w)
    (hK : ∀ x ∈ box a b, complexify x ∈ A.K 1)
    {v : R n → R q} (hv : ∀ i, Output G (box a b) e (fun x => v x i))
    (h : SignBudget (fun x : box a b => v x.val) (w ⁻¹' S) D)
    (hb : ∀ M, RegularCounts n A.euler.card B (2*D^2*e + 2*n + B) M → M ≤ N) :
    ENat.card (ConnectedComponents S) ≤ (((D+1)*N : ℕ) : ℕ∞) := by
  have hc : Continuous (fun x : box a b => v x.val) :=
    continuous_pi fun i => ((hv i).continuousOn (box_open a b) hK).domRestrict
  apply SignBudget.of_levels hw hs h hc
  intro p Q hp hQ hpos
  exact level_count hK (Output.compose hv p hp) (Output.compose hv Q hQ)
    (fun y _ => hpos (v y)) hb

def signExponent (E : ℕ → ℕ) (B : ℕ) := (B + 3)*E B + 1

theorem signExponent_primrec {E : ℕ → ℕ} (hE : Primrec E) : Primrec (signExponent E) :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp .id (.const 3)) hE)

private theorem absorb (D B : ℕ) : 2*D^2*B + 2*B + B + 2 ≤ (D+2)^(B+3) := by
  have h : ∀ k : ℕ, 2*k + 2 ≤ (D+2)^(k+1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (show 2*(k+1)+2 ≤ (2*k+2)*2 by omega).trans
        (Nat.mul_le_mul ih (by omega))
  calc
    _ ≤ (2*B+2)*(D+2)^2 := by nlinarith [Nat.zero_le (D*B)]
    _ ≤ (D+2)^(B+1) * (D+2)^2 := Nat.mul_le_mul_right _ (h B)
    _ = _ := by rw [← pow_add]

/-- Polynomial in the sign budget. The exponent uses only the
normalized chain format and the regular-zero exponent. -/
theorem Chain.sign_bound {X : Type*} [TopologicalSpace X]
    {w : box a b → X} {S : Set X} (hw : Continuous w) (hs : S ⊆ range w)
    (hK : ∀ x ∈ box a b, complexify x ∈ A.K 1)
    {v : R n → R q} (hv : ∀ i, Output G (box a b) B (fun x => v x i))
    (h : SignBudget (fun x : box a b => v x.val) (w ⁻¹' S) D)
    {E : ℕ → ℕ} (hb : ∀ d M, RegularCounts n A.euler.card B d M → M ≤ ((d : ℝ) + 2)^E B) :
    ENat.card (ConnectedComponents S) ≤ ((D+2)^signExponent E B : ℕ) := by
  let d := 2*D^2*B + 2*n + B
  have hn : n ≤ B := by simpa using G.dim_le
  have hh : d + 2 ≤ (D+2)^(B+3) := (show d + 2 ≤ 2*D^2*B + 2*B + B + 2 by
    dsimp [d]; omega).trans (absorb D B)
  have hr (M : ℝ) (hM : RegularCounts n A.euler.card B d M) : M ≤ (↑((d+2)^E B) : ℝ) := by
    simpa using hb _ _ hM
  refine (Chain.sign_count hw hs hK hv h hr).trans (Nat.cast_le.mpr ?_)
  rw [signExponent, pow_succ, pow_mul, mul_comm (D+1)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hh _) (by omega)

end
end SharpLN.Annular
