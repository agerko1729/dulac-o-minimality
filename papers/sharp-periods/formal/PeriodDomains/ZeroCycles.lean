module

public import PeriodDomains.Sheets
public import PeriodDomains.Transport

@[expose] public section

/-!
# Transported zero-cycles with finite value fibers

The input is a relation on slots and values. At each used slot
there are finitely many values. Continuous lifts of the summands
may have monodromy, provided their weighted endpoint sum gives
the specified branch on every admissible path. This geometric
condition makes no reference to expression costs.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Delineation
open SharpLN.SmoothSA (Pol)
open scoped unitInterval

namespace SharpPeriods.Boxes

variable {a b m q n N A D T d : ℕ} {ι : Type*}

/-- An arbitrary finite linear combination of continuously
transported values realizes the scalar branch. There is no
bound on the number of terms in the initial cycle. -/
def ZeroContinuation (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (R : Set (RealSpace (a+q))) (P : RealSpace (b+a) → RealSpace m) : Prop :=
  ∀ y ∈ U, ∃ k : ℕ, ∃ M : Fin k → Fin m → Fin q → ℝ, ∃ v : Fin k → RealSpace q,
    (∀ i, v i ∈ valueFiber R (suffix y)) ∧
    ∀ z (γ : Path y z), Admissible U l γ →
      ∃ f : Fin k → I → RealSpace q,
        (∀ i, Continuous (f i) ∧ f i 0 = v i ∧ ∀ t, f i t ∈ valueFiber R (suffix (γ t))) ∧
        P z = weighted M (fun i => f i 1)

/-- A smaller format for zero-cycles. T bounds the total cost of
the cylindrical decomposition of the form-value incidence. -/
def zeroPrice (b a m q T : ℕ) :=
  b + a + 3 + (q+a+1) + (m+a+T*q) + T*(T+2) + 2

theorem zeroPrice_large (b a m q T : ℕ) : b+a+3 ≤ zeroPrice b a m q T ∧ T ≤ zeroPrice b a m q T := by
  have h : T ≤ T*(T+2) := Nat.le_mul_of_pos_right _ (by omega)
  unfold zeroPrice
  omega

/-- In each slot cell, collect the coefficients of evaluations
on the same sheet. The resulting expression charges only the
number of distinct sheets, uniformly in the transported class. -/
theorem ZeroContinuation.pathwise {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
    {R : Set (RealSpace (a+q))} {P : RealSpace (b+a) → RealSpace m}
    (h : ZeroContinuation U l R P) (hfin : ∀ y ∈ U, (valueFiber R (suffix y)).Finite)
    (S : SignTower n) (hn : a+q ≤ n) (hs : 2*S.total ≤ T) (hR : Invariant (S.tests (a+q)) R)
    (hA : zeroPrice b a m q T ≤ A) :
    Pathwise A U l (S.tests a) (fun z v => v = P z) := by
  classical
  intro y hy
  let K := branchPiece U l (S.tests a) y
  let B := suffix '' K
  have hB : B ⊆ region (S.tests a) (suffix y) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2.2
  have hf : ∀ c ∈ B, (valueFiber R c).Finite := by
    rintro _ ⟨z, hz, rfl⟩
    exact hfin z hz.1
  obtain ⟨G⟩ := S.sheets hn hs hR (suffix y) hB hf
  have hy' : suffix y ∈ B := ⟨y, ⟨hy, rfl, reg_refl _ _⟩, rfl⟩
  obtain ⟨k, M, v, hv, hγ⟩ := h y hy
  rw [← G.cover _ hy'] at hv
  choose index hindex using hv
  obtain ⟨W, hW⟩ := compress_weights M index
  have hc := weighted_cost W G.value G.graph
  simp only [Fintype.card_fin] at hc
  have hq := Nat.mul_le_mul_right q G.bound
  have hd := Nat.mul_le_mul_right (T+2) G.bound
  unfold zeroPrice at hA
  obtain ⟨E, hE, he⟩ := hc.enlarge (F' := A-b) (D' := A) (by omega) (by omega)
  refine ⟨E, hE, fun z hj u => ?_⟩
  have hz : suffix z ∈ B := mem_image_of_mem _ hj.target_mem
  obtain ⟨γ, hpiece⟩ := hj
  have hadm : Admissible U l γ := fun t => ⟨(hpiece t).1, (hpiece t).2.1⟩
  obtain ⟨f, hcont, heq⟩ := hγ z γ hadm
  let c : I → RealSpace a := fun t => suffix (γ t)
  have hc' : Continuous c := continuous_suffix.comp γ.continuous
  have hm (t) : c t ∈ B := mem_image_of_mem _ (hpiece t)
  have he' (i) : f i 1 = G.value (index i) (suffix z) := by
    have h₀ : f i 0 = G.value (index i) (c 0) := by
      simpa [c] using (hcont i).2.1.trans (hindex i).symm
    simpa [c] using G.transport c hc' hm (f i) (hcont i).1 (hcont i).2.2 (index i) h₀ 1
  have hv' : P z = weighted W (fun j => G.value j (suffix z)) := by
    rw [heq, funext he']
    exact hW (fun j => G.value j (suffix z))
  change u = P z ↔ _
  rw [he _ hz, hv']

/-- A semialgebraic template and finite value fibers suffice
for the exact graph bound of §4.7. The bound on A involves
only the template, never the branch-domain degree D. -/
theorem zero_cost {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
    {s : Finset (Pol N)} (hk : b+a ≤ N) (hs : ListBound s D) (hU : CutDomain s U l)
    (f : SignFormula n (a+q)) (hn : a+q ≤ n) (hd : ListBound f.tests d)
    {P : RealSpace (b+a) → RealSpace m} (hm : m ≤ 2)
    (hfin : ∀ y ∈ U, (valueFiber f.realize (suffix y)).Finite) (h : ZeroContinuation U l f.realize P)
    (hA : zeroPrice b a m q ((d+2)^cadExponent n) ≤ A) :
    Psi (b+m) (branchGraph U (fun z v => v = P z)) A
      ((A+3) * (D+A+2)^cadExponent N) := by
  obtain ⟨S, ht, hb, hi⟩ := common_elimination f.tests hd
  have hp := zeroPrice_large b a m q ((d+2)^cadExponent n)
  have hle := S.level_le (show a ≤ n by omega)
  have hslot := (listBound_of_budget (S.tests a)).mono (testBudget_le_levelCost (S.tests a))
  exact branch_cost hk hs (hslot.mono (by omega)) hm (by omega) hU
    (h.pathwise hfin S hn hb (S.invariant f ht) hA)

end SharpPeriods.Boxes
