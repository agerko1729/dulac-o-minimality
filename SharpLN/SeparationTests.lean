module

public import SharpLN.PatchSeparation
public import SharpLN.SmoothPalette
public import SharpLN.PolynomialPatches

/-!
# Counting simultaneous tangent tests

The tests range over ordered collections of distinct cuts, earlier
palette choices and a single new ray. There is no factor exponential
in the number of cuts. All ray data enter as real coefficients.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent Ordinary FlagDirections

noncomputable section

variable {m q k D d n : ℕ} {p : Piece m k} {b η : ℝ}
    (c : Presentation q b η D p) (P : Patch m D) {ι : Type}
    (f : ι → Pol m) (hc : P.Crossing f) (hd : ∀ i, (f i).totalDegree ≤ d)

def projectedPower (m : ℕ) := Delineation.power (m+1)

theorem project_tests : Eliminate (sharp projectedPower) := Delineation.eliminate

abbrev Tuple (ι : Type) (j : ℕ) := {u : Fin j → ι // Injective u}

def slice (a : Tuple ι (n+1)) : Patch m (D+(n+1+d)) :=
  P.cut (f ∘ a.val) (hc.pullback a.property) (fun _ => hd _)

theorem compact_slice {K : Set (Space m)} (hK : IsCompact K) (hi : K ⊆ P.source)
    (a : Tuple ι (n+1)) : IsCompact (K ∩ (slice P f hc hd a).source) := by
  have he : K ∩ (slice P f hc hd a).source = K ∩ {x | equations (f ∘ a.val) x = 0} := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hi h.1,h.2⟩⟩
  rw [he]
  exact hK.inter_right (isClosed_eq (smooth_equations _).continuous continuous_const)

abbrev Past (C : ℕ → Finset (E k)) (n : ℕ) := (i : Fin n) → ↥(C i.val)

def past {C : ℕ → Finset (E k)} (u : Past C n) : Fin n → E k := fun i => (u i).val

abbrev Tests (ι : Type) (C : ℕ → Finset (E k)) (n : ℕ) :=
  Tuple ι (n+1) × Option (Past C n × ↥(C n))

def test {C : ℕ → Finset (E k)} (x : Space m) (t : Tests ι C n) : Prop :=
  match t.2 with
  | none => x ∈ (slice P f hc hd t.1).source
  | some (u,v) => x ∈ strong c (slice P f hc hd t.1) (past u) v.val

def testSize (m q D d n : ℕ) :=
  let e := D+(n+1+d)
  e+(e+2)^matrixPower projectedPower m q

theorem test_cost (hr : P.r+k=m) (hs : P.sourceE ⊆ p.source) (hn : n < k)
    {C : ℕ → Finset (E k)} (t : Tests ι C n) :
    SignBudget id {x | test c P f hc hd x t} (testSize m q D d n) := by
  obtain ⟨a, t⟩ := t
  let Q := slice P f hc hd a
  have hr' : Q.r ≤ m := by change P.r+(n+1) ≤ m; omega
  have hi : Q.source ⊆ point ⁻¹' c.K := fun _ hx => c.included (hs hx.1)
  cases t with
  | none => exact budget_mono Q.cost (Nat.le_add_right _ _)
  | some z =>
    obtain ⟨u,v⟩ := z
    let R := project (past u)
    have h := project_tests.clearance_test (R.comp c.L) c.rule_cost
      (show D ≤ D+(n+1+d) by omega) Q hr' hi (R v.val)
      (show 0 ≤ (3/2 : ℝ) * gap k n from mul_nonneg (by norm_num) (gap_pos _ _).le)
    exact budget_mono h (Nat.le_add_left _ _)

def testCount (k n d : ℕ) := d^(n+1) * (width k n * capacity k (width k n) + 1)

theorem test_count [Fintype ι] [DecidableEq ι] {C : ℕ → Finset (E k)}
    (hD : Fintype.card ι ≤ d) (hC : ∀ j, (C j).card ≤ capacity k (width k j)) :
    Fintype.card (Tests ι C n) ≤ testCount k n d := by
  classical
  have h₁ : Fintype.card (Tuple ι (n+1)) ≤ d^(n+1) := by
    calc
      _ ≤ Fintype.card (Fin (n+1) → ι) := Fintype.card_subtype_le _
      _ ≤ _ := by simp only [Fintype.card_fun,Fintype.card_fin]; gcongr
  have h₂ : Fintype.card (Past C n) ≤ width k n := by
    simp only [Past,Fintype.card_pi,Fintype.card_coe]
    rw [width_prod]
    exact Finset.prod_le_prod (fun i _ => hC i.val)
  simp only [Tests,Fintype.card_prod,Fintype.card_option,Fintype.card_coe,testCount]
  exact Nat.mul_le_mul h₁ (Nat.add_le_add_right (Nat.mul_le_mul h₂ (hC n)) 1)

end
end SharpLN.SmoothSA.Flags
