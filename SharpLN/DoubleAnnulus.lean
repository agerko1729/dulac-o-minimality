module

public import SharpLN.DoubleCount
public import SharpLN.MultiAnnular

@[expose] public section

/-!
# A double zero on the boundary of the counting annulus

Both radii at counting size one are one, so the locus
is a single circle. The ambient polynomial has only
one zero there, of multiplicity two.
-/

namespace SharpLN.Annular.Multiplicity.Double

open Set Function MvPolynomial

noncomputable section

set_option autoImplicit false

def circle : Product (Fin 1) where
  euler := Finset.univ
  inner _ := 1
  nonneg _ _ := zero_le_one
  le_one _ _ := le_rfl

def emptyChain : Chain circle 2 0 2 where
  format_ge := le_rfl
  dim_le := by simp
  length_le := by decide
  enlarged := one_lt_two
  gap_le := by norm_num
  val := fun _ => 0
  rule _ i := i.elim0
  holomorphic _ _ := differentiableAt_const _
  bounded _ _ i := i.elim0
  degree_le _ i := i.elim0
  norm_le _ i := i.elim0
  ode _ _ _ i := i.elim0

def polynomial : Tests (Fin 1) 0 2 where
  test i := (X (.inl i) - C 1)^2
  degree_le i := by
    let p : Poly (Fin 1) 0 := X (.inl i) - C 1
    have hp : p.totalDegree ≤ 1 := (totalDegree_sub_C_le _ _).trans (by simp)
    have h := totalDegree_pow p 2
    change (p^2).totalDegree ≤ 2
    omega

theorem system : emptyChain.system polynomial = F := by
  funext z i
  simp [Chain.system,onGraph,polynomial,F]

theorem locus (x : Line) : x ∈ circle.K 1 ↔ ‖x 0‖=1 := by
  constructor
  · intro h
    exact le_antisymm (h.1 0) (by simpa [circle] using (h.2 0 (Finset.mem_univ _)).2)
  · intro h
    have he (i : Fin 1) : ‖x i‖ = 1 := by rwa [Fin.eq_zero i]
    exact ⟨fun i => (he i).le,fun i _ => ⟨norm_pos_iff.mp (by rw [he]; exact zero_lt_one),
      by simp [circle,he]⟩⟩

/-- Both the regular count and the geometric count differ
from the sum of multiplicities in this example. -/
theorem boundary_double_zero :
    {x | emptyChain.IsIsolatedZero polynomial x} = {(1 : Line)} ∧
    {x | emptyChain.IsRegularZero polynomial x} = ∅ ∧
    (1 : Line) ∈ circle.K 1 ∧ (1 : Line) ∉ circle.P 1 ∧
    mult (emptyChain.system polynomial) 1 = 2 := by
  have hc : (1 : Line) ∈ circle.K 1 := (locus _).mpr (by simp)
  have hi : emptyChain.IsIsolatedZero polynomial 1 :=
    ⟨hc,by rw [system,unique],univ,Filter.univ_mem,fun z _ hz => (unique z).mp (system ▸ hz)⟩
  refine ⟨?_,?_,hc,fun hh => ?_,by rw [system,counted]⟩
  · ext x
    exact ⟨fun hx => (unique x).mp (system ▸ hx.2.1),fun h => h ▸ hi⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have he := (unique x).mp (system ▸ hx.2.1)
    subst x
    exact singular (system ▸ hx.2.2.1)
  · simpa using hh.1 0

end
end SharpLN.Annular.Multiplicity.Double
