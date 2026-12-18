module

public import SharpLN.RealChainCosts
public import SharpLN.OriginalCost

@[expose] public section

/-!
# Tuples of chains in the original real-valued formats

The nominal cell is real. Chains need only be analytic within
the extension. No intermediate rounding of cell presentations
is assumed. Even an infimum bound on the cell format suffices.
-/

namespace SharpLN.LN.OriginalCost

open Set

set_option autoImplicit false

noncomputable section

variable {n r k : ℕ} {C : Cell n} {δ : ℝ}

def CellAtMost (C : Cell n) (k : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ c, cell C c ∧ c ≤ (k : ℝ)+ε

theorem cellAtMost_of_cell {c : ℝ} (h : cell C c) (hk : c ≤ (k : ℝ)) : CellAtMost C k :=
  fun _ he => ⟨c,h,hk.trans (le_add_of_nonneg_right he.le)⟩

structure Chains (C : Cell n) (δ : ℝ) (r k : ℕ) where
  pos : 0 < δ
  lt : δ < 1
  ordered : C.orderedOnExtension δ
  real : C.real
  domain : CellAtMost (C.extend δ) k
  gap : 1/(1-δ) ≤ k
  count : r ≤ k
  size : Fin r → ℕ
  G : ∀ j, Family (C.extend δ) (size j)
  weight : ∀ j, (G j).weight ≤ k

namespace Chains

variable (T : Chains C δ r k)

def total := Fintype.card (Σ j, Fin (T.size j))

def entry (i : Fin T.total) : Space n → ℂ :=
  let j := (Fintype.equivFin (Σ j, Fin (T.size j))).symm i
  fun x => (T.G j.1).value x j.2

def price (n k : ℕ) := Individual.bound (max n k+1)

theorem le_price : k ≤ price n k := by
  unfold price Individual.bound
  omega

private theorem enlarge {a b : ℕ} (h : C.budget a) (hab : a ≤ b) : C.budget b := by
  cases C with
  | nil => exact le_trans h hab
  | snoc C F =>
    obtain ⟨ho,u,v,hu,hv,hh⟩ := h
    exact ⟨ho,u,v,hu,hv,hh.trans hab⟩

include T in
theorem domain_budget : (C.extend δ).budget (price n k) := by
  let F := max n k+1
  obtain ⟨c,h,hh⟩ := T.domain 1 zero_lt_one
  have hs : Individual.cell (C.extend δ) (k+1) :=
    cell_individual h (by simpa only [Nat.cast_add,Nat.cast_one] using hh)
  have hu := Individual.cell_budget hs (F := F) (by omega) (by omega)
  have hm : Individual.total n F ≤ Individual.total F F := Individual.total_mono (by omega) le_rfl
  refine enlarge hu (hm.trans ?_)
  change Individual.total F F ≤ Individual.total F F + Individual.price F + F
  omega

def bounded : BoundedChains C δ r (price n k) where
  pos := T.pos
  small := T.lt
  ordered := T.ordered
  domainReal := Cell.real_propagates T.pos T.lt.le T.ordered T.domain_budget T.real
  cost := T.domain_budget
  gap := T.gap.trans (Nat.cast_le.mpr le_price)
  count := T.count.trans le_price
  size := T.size
  G j := Chain.ofWithin (T.G j).value (T.G j).rule (T.G j).supBound (T.G j).sup_nonneg
    T.domain_budget (T.G j).bounded (T.G j).analytic (T.G j).eqn
  weight j := (T.weight j).trans (Nat.cast_le.mpr le_price)

theorem bounded_entry (i : Fin T.total) {x : RealSpace n} (hx : x ∈ C.realDomain) :
    T.bounded.entry i (liftReal x) = T.entry i (liftReal x) := by
  let j := (Fintype.equivFin (Σ j, Fin (T.size j))).symm i
  have hs := C.domain_subset_extend T.pos T.lt.le (real_mem_domain C hx)
  exact congrFun (congrArg (T.G j.1).value (Cell.freeze_eq hs)) j.2

end Chains

end

end SharpLN.LN.OriginalCost
