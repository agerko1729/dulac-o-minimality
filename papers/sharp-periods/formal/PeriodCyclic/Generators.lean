module

public import PeriodCyclic.Pairing
public import PeriodStokes.Periods

@[expose] public section

/-!
# Real parts of the transported projective periods as generators
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Recording the transported period as a differential input
-/

section Given

open SharpLN.LN Boxes Cycles Volumes Stokes.Description
open Cycles.Chains
open scoped Classical

variable {k n d : ℕ}

theorem lower_graph (k n : ℕ) (i : Fin 2) : ∃ D,
    Signs (mapGraph univ (Cycles.coefficients (0 : RealSpace (k+ambient n) → Form n.pred (ambient n) ℂ) (coord i))) D := by
  apply scalar_graph
  intro j
  change Converse.Scalar (fun _ : RealSpace (k+ambient n) => coord i 0)
  rw [map_zero]
  exact Converse.Scalar.const 0

namespace Data

variable (S : Data k n d)

/-- A finite complexity witness. No bounds in the reverse
direction of the first-order reduct comparison are needed. -/
def cost := k+k+2+ambient n+n+S.incidence.choose+S.empty_incidence.choose+S.domain.choose+
  ∑ i : Fin 2, ((S.coefficients i).choose + (lower_graph k n i).choose)

theorem cost_dimension : k+k+2 ≤ S.cost := by unfold cost; omega

theorem cost_forms (i : Fin 2) : (S.coefficients i).choose ≤ S.cost ∧ (lower_graph k n i).choose ≤ S.cost := by
  have hh := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : Fin 2 => (S.coefficients i).choose + (lower_graph k n i).choose) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold cost; omega

theorem regular : Triangulating.Regular (frame n) S.good S.bundle.locus S.form S.cost := by
  refine ⟨fun t ht => ?_,fun i => ⟨univ,(S.coefficients i).choose_spec.mono (S.cost_forms i).1,fun _ _ _ _ => mem_univ _⟩⟩
  simp only [form_at]
  rintro y ⟨x,hx,rfl⟩
  exact ((S.fiber t).omega_smooth (S.clean ht) hx).continuousAt.continuousWithinAt

theorem relative : Triangulating.Regular (frame n) S.good (Triangulating.boundaryOn S.bundle)
    (0 : RealSpace (k+ambient n) → Form n.pred (ambient n) ℂ) S.cost :=
  ⟨fun _ _ => continuousOn_const,fun i => ⟨univ,(lower_graph k n i).choose_spec.mono (S.cost_forms i).2,
    fun _ _ _ _ => mem_univ _⟩⟩

def differential : Stokes.Differential k (Ambient n) S.cost where
  bundle := S.bundle
  ambient := ambient n
  dimension := n
  size := by unfold cost; omega
  degree := by unfold cost; omega
  frame := frame n
  locus := S.incidence.choose_spec.mono (by unfold cost; omega)
  boundary := S.empty_incidence.choose_spec.mono (by unfold cost; omega)
  valid := S.good
  guard := S.domain.choose_spec.mono (by unfold cost; omega)
  closed t _ := by rw [relative_empty]; exact isClosed_empty
  top := S.form
  lower := 0
  regular := S.regular
  relative _ := S.relative
  identities t ht := by
    simp only [form_at,relative_empty]
    exact (S.fiber t).closed_pair _ (S.clean ht) (fun x => x.property)

theorem pairing_eq : S.pairing = S.differential.pairing := by
  have he : S.pairing.value = S.differential.pairing.value := by
    funext t
    by_cases ht : t ∈ S.good
    · refine (S.unique_pairing ht).unique (S.computes ht) ?_
      have hh := S.differential.evaluates ht
      change Evaluates (Stokes.relativePart S.bundle t) ((frame n).fiber S.bundle t)
        (fun y => S.form (Fin.append t y)) 0 (S.differential.pairing.value t) at hh
      simpa only [form_at] using hh
    · simp [Stokes.Differential.pairing,differential,ht]
  exact congrArg (Pairing.mk S.bundle n) he

end Data

end Given

/-!
## Real parts of the transported projective periods as generators
-/

section Branch

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes Stokes.Description
open Converse (Def Included)
open scoped Classical

variable {k n d : ℕ}

namespace Data

variable (S : Data k n d)

def diagonal := {z : RealSpace (k+k) | initial z = suffix z ∧ suffix z ∈ S.good}

theorem cuts : ∃ s : Finset (RPoly (k+k)), CutDomain s S.diagonal (fun _ => ()) := by
  have hs : Described (· ∈ S.diagonal) := ((Tuple.copy (Copy.left k k)).eqv (Tuple.copy (Copy.right k k))).both
    (S.domain.pull (Tuple.copy (Copy.right k k)))
  obtain ⟨s,_,_,hi⟩ := Tests.budget hs.choose_spec
  exact ⟨s,CutDomain.of_signs hi (fun _ _ _ _ => rfl)⟩

def presentation : Branch k k 1 S.cost 0 where
  dimension := S.cost_dimension
  coordinates := by decide
  Label := Unit
  label := fun _ => ()
  domain := S.diagonal
  tests := S.cuts.choose
  cuts := S.cuts.choose_spec
  slots := ∅
  subdivision := ⟨by simp,by simp⟩
  Space := Ambient n
  pairing := S.pairing
  out := fun _ => Complex.reCLM
  scalar := fun z => S.integral (suffix z)
  continued := S.continue_on _ _ (fun _ h => h.2)

theorem given : Stokes.Given S.presentation := ⟨S.differential,S.pairing_eq,fun _ h => h.2⟩

theorem graph_eq : S.presentation.graph = S.periodGraph := by
  ext x
  have hx : initial x = Fin.init x := rfl
  have hy : suffix x 0 = x (Fin.last k) := by rw [suffix_apply]; rfl
  change (∃ y, Fin.append (initial x) y ∈ S.diagonal ∧
    suffix x = fun _ : Fin 1 => (S.integral (suffix (Fin.append (initial x) y))).re) ↔ _
  simp only [diagonal,mem_ofPred_eq,initial_append,suffix_append,hx,
    periodGraph,Volumes.graph,realPeriod]
  constructor
  · rintro ⟨y,⟨rfl,ht⟩,he⟩
    exact ⟨ht,hy.symm.trans (congrFun he 0)⟩
  · rintro ⟨ht,he⟩
    refine ⟨_,⟨rfl,ht⟩,?_⟩
    funext i
    rw [Subsingleton.elim i 0,hy]
    exact he

end Data

/-- Only absolute periods of explicit smooth projective hypersurfaces,
on their real regular parameter domains. -/
inductive Absolute : DataClass
  | mk {k n d : ℕ} (S : Data k n d) (hn : 0 < n) : Absolute S.presentation

variable {a b m N r : ℕ} {Z : Branch b a m N r}

theorem Absolute.given (h : Absolute Z) : Stokes.Given Z := by
  cases h with | mk S _ => exact S.given

abbrev Generated (K : ℕ → ℕ) := Periods Absolute K

theorem generated (K : ℕ → ℕ) (L : Assignment) : Included (Generated K) L ↔ Projective L := by
  constructor
  · intro h k n d hn S
    rw [← S.graph_eq]
    exact h.atom (Periods.graph S.presentation (Absolute.mk S hn))
  intro h
  apply Converse.periods_included
  intro _ _ _ _ _ _ hz
  cases hz with
  | mk S hn => rw [S.graph_eq]; exact h _ _ _ hn S

theorem period_language (K : ℕ → ℕ) (L : Assignment) : Included (Generated K) L ↔ Converse.Integrals L :=
  (generated K L).trans ((projective_iff L).trans (equivalent L))

theorem all_integrals (K : ℕ → ℕ) : Converse.Integrals (Generated K) :=
  (period_language K _).mp (fun _ _ h => h)

theorem between {C : DataClass} (K : ℕ → ℕ) (L : Assignment)
    (lo : ∀ b a m N r (Z : Branch b a m N r), Absolute Z → C Z)
    (hi : ∀ b a m N r (Z : Branch b a m N r), C Z → Triangulating.Embedded Z) :
    Included (Periods C K) L ↔ Converse.Integrals L := by
  constructor
  · intro h
    apply (period_language K L).mp
    exact Converse.periods_included K (fun _ _ _ _ _ Z hz => h.atom (Periods.graph Z (lo _ _ _ _ _ Z hz)))
  intro h
  exact Converse.periods_included K (fun _ _ _ _ _ _ hz => h.embedded (hi _ _ _ _ _ _ hz))

theorem differential_language (K : ℕ → ℕ) (L : Assignment) :
    Included (Periods Stokes.Given K) L ↔ Converse.Integrals L :=
  between K L (fun _ _ _ _ _ _ h => h.given) (fun _ _ _ _ _ _ h => h.embedded)

end Branch

end
end SharpPeriods.Cyclic
