module

public import PeriodTemplates.Encoding
public import PeriodDomains.Consequences

@[expose] public section

/-!
# A semialgebraic integral after a coefficient substitution

The coefficient relation may include every branch restriction.
There is no bound on its degree in terms of the template size.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Templates

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Volumes Set Counts

variable {b a m N r : ℕ}

structure Family (b a m N r : ℕ) where
  dimension : b+a+2 ≤ N
  fiber : RealSpace a → Set (RealSpace m)
  density : RealSpace a → RealSpace m → ℝ
  template : Code N (familyGraph fiber density)
  domain : Set (RealSpace (b+a))
  tests : Finset (RPoly (b+a+r))
  cut : CutDomain tests domain (fun _ => ())

namespace Family

variable (Z : Family b a m N r)

def degree := testBudget Z.tests

def admissible := Z.domain ∩ suffix ⁻¹' convergence Z.fiber Z.density

def output (z : RealSpace (b+a)) : RealSpace 1 := fun _ => Volumes.value Z.fiber Z.density (suffix z)

def graph := branchGraph Z.admissible (fun z v => v = Z.output z)

def locus := initial '' Z.admissible

def relation (z : RealSpace (b+a)) (v : RealSpace 1) : Prop :=
  suffix z ∈ convergence Z.fiber Z.density ∧ v 0 = Volumes.value Z.fiber Z.density (suffix z)

theorem graph_eq : Z.graph = branchGraph Z.domain Z.relation := by
  ext x
  apply exists_congr
  intro y
  simp only [admissible,mem_inter_iff,mem_preimage,relation,funext_iff,output,Fin.forall_fin_one,and_assoc]

theorem locus_eq : Z.locus = initial '' Z.graph := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨Fin.append (initial z) (Z.output z),⟨suffix z,?_⟩,initial_append _ _⟩
    rw [initial_append,suffix_append,append_split]
    exact ⟨hz,rfl⟩
  · rintro ⟨z,⟨c,hc,_⟩,rfl⟩
    exact ⟨Fin.append (initial z) c,hc,initial_append _ _⟩

theorem pathwise {A : ℕ} (hb : upper 254 N+1+a+b ≤ A) (hd : upper 254 N+2 ≤ A) :
    Pathwise A Z.domain (fun _ => ()) ∅ Z.relation := by
  let i : Fin (1+a) := (0 : Fin 1).castAdd a
  have hc := graph_copy Z.template.integral.1 (Copy.right 1 a) i
  refine fun _ _ => ⟨_,hc.enlarge (by omega) hd,fun z _ v => ?_⟩
  change Z.relation z v ↔ suffix (Fin.append v (suffix z)) ∈ convergence Z.fiber Z.density ∧
    Fin.append v (suffix z) i = Volumes.value Z.fiber Z.density (suffix (Fin.append v (suffix z)))
  rw [suffix_append,show i = (0 : Fin 1).castAdd a from rfl,Fin.append_left]
  rfl

end Family

end SharpPeriods.Templates
