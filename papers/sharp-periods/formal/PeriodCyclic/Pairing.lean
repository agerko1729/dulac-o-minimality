module

public import PeriodCyclic.Closed
public import PeriodCyclic.Integral
public import PeriodCyclic.Language

@[expose] public section

/-!
# Transport over the whole open set of regular parameters
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The absolute homology pairing and its sphere period
-/

section Pair

open SharpLN.LN Boxes Cycles Volumes MeasureTheory
open Cycles.Chains
open scoped Classical

variable {k n d : ℕ}

theorem functional_zero {X : Type} [TopologicalSpace X] {m : ℕ} (f : C(X,RealSpace m))
    (ω : RealSpace m → Form n m ℂ) : functional f ω 0 = extend (fun σ => integrate (f.comp σ) ω) := by
  have he : extend (fun σ : Simp X n.pred => integrate (f.comp σ) 0) = 0 := by
    ext σ
    exact (extend_atom _ _).trans (Stokes.integral_zero (f.comp σ))
  rw [functional,pairing,he,LinearMap.zero_comp,sub_zero]

namespace Data

variable (S : Data k n d)

theorem relative_empty (t : RealSpace k) : Stokes.relativePart S.bundle t = ∅ := rfl

theorem unique_pairing {t : RealSpace k} (ht : t ∈ S.good) :
    ∃! L, Evaluates (Stokes.relativePart S.bundle t) ((frame n).fiber S.bundle t) (S.fiber t).omega 0 L := by
  obtain ⟨D,hD⟩ := S.incidence
  obtain ⟨E,hE⟩ := S.empty_incidence
  apply Stokes.integration_pairing (hD.mono (le_max_left D E)) (hE.mono (le_max_right D E))
  · rw [relative_empty]; exact isClosed_empty
  · rw [relative_empty]
    exact (S.fiber t).closed_pair _ (S.clean ht) (fun x => x.property)

abbrev pairing : Pairing k (Ambient n) where
  bundle := S.bundle
  dimension := n
  value t := if h : t ∈ S.good then (S.unique_pairing h).exists.choose else 0

theorem computes {t : RealSpace k} (ht : t ∈ S.good) :
    Evaluates (Stokes.relativePart S.bundle t) ((frame n).fiber S.bundle t) (S.fiber t).omega 0 (S.pairing.value t) := by
  simp only [dite_eq_left ht]
  exact (S.unique_pairing ht).exists.choose_spec

def homology (t : S.good) := S.lift.classAt t (Sphere.signedClass n)

theorem evaluates (t : S.good) :
    S.pairing.value t.val (S.homology t) = (2^(n+1)*S.value t.val : ℝ) := by
  have he := S.computes t.property (S.cycle t) (S.tame_cycle t)
    (Stokes.full_tame (S.tame_cycle t)) _ (S.lift.represents t)
  refine he.trans ?_
  rw [functional_zero,cycle_eq,map_sum]
  have ht (s : Sphere.Orthant n) : (Sphere.orientation s : ℂ) * ↑(Sphere.orientation s * S.value t.val) =
      (S.value t.val : ℂ) := by
    rw [← Complex.ofReal_mul,← mul_assoc,← pow_two,Sphere.orientation_sq,one_mul]
  simp only [map_smul,extend_atom,smul_eq_mul,orthant_integral,ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp [Sphere.Orthant,Complex.ofReal_mul]

end Data

end Pair

/-!
## Transport over the whole open set of regular parameters
-/

section Cont

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes
open Cycles.Chains
open scoped Classical

variable {k n d : ℕ}

namespace Data

variable (S : Data k n d)

/-- The literal period of the unscaled integral sphere cycle. -/
def integral (t : RealSpace k) :=
  if ht : t ∈ S.good then S.pairing.value t (S.homology ⟨t,ht⟩) else 0

theorem integral_eq {t : RealSpace k} (ht : t ∈ S.good) :
    S.integral t = (2^(n+1) * S.value t : ℝ) := by
  rw [integral,dite_eq_left ht]
  exact S.evaluates ⟨t,ht⟩

theorem travel {s t : RealSpace k} (γ : Path s t) (hγ : ∀ i, γ i ∈ S.good)
    (hs : s ∈ S.good) (ht : t ∈ S.good) :
    S.bundle.Travels γ (Transport.singular n) (S.homology ⟨s,hs⟩) (S.homology ⟨t,ht⟩) :=
  S.lift.transport γ hγ hs ht (Sphere.signedClass n)

theorem continue_on {b : ℕ} {I : Type*} (U : Set (RealSpace (b+k))) (l : RealSpace (b+k) → I)
    (hU : ∀ z ∈ U, suffix z ∈ S.good) : S.pairing.Continuation U l (fun z => S.integral (suffix z)) := by
  intro y hy
  refine ⟨S.homology ⟨_,hU y hy⟩,fun z γ hγ => ?_⟩
  have hz : suffix z ∈ S.good := hU z (γ.target ▸ (hγ 1).1)
  refine ⟨S.homology ⟨_,hz⟩,?_,?_⟩
  · exact S.travel (γ.map continuous_suffix) (fun i => hU _ (hγ i).1) _ _
  · change S.pairing.value (suffix z) (S.homology ⟨_,hz⟩) = S.integral (suffix z)
    rw [integral,dite_eq_left hz]

def realPeriod (t : RealSpace k) := (S.integral t).re

def periodGraph := Volumes.graph S.good S.realPeriod

theorem graph_iff (L : Assignment) :
    Converse.Def L S.periodGraph ↔ Converse.Def L (Volumes.graph S.good S.value) := by
  have he : EqOn S.realPeriod (fun t => 2^(n+1)*S.value t) S.good := by
    intro t ht; rw [realPeriod,S.integral_eq ht]; rfl
  have hp : (2 : ℝ)^(n+1) ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro h
    apply restrict_graph (Converse.Def.times (f := S.realPeriod) h ((2 : ℝ)^(n+1))⁻¹)
      (Converse.Def.signs L S.domain.choose_spec) Subset.rfl
    intro t ht
    change ((2 : ℝ)^(n+1))⁻¹*S.realPeriod t = S.value t
    rw [he ht,inv_mul_cancel_left₀ hp]
  · intro h
    exact restrict_graph (h.times (2^(n+1))) h.graph_domain Subset.rfl he.symm

end Data

/-- First-order definability of periods of actual compact projective
hypersurfaces with their transported signed sphere classes. -/
def Projective (L : Assignment) : Prop :=
  ∀ k n d, 0 < n → ∀ S : Data k n d, Converse.Def L S.periodGraph

theorem projective_iff (L : Assignment) : Projective L ↔ Values L :=
  ⟨fun h k n d hn S => (S.graph_iff L).mp (h k n d hn S),fun h k n d hn S => (S.graph_iff L).mpr (h k n d hn S)⟩

theorem projective_language (K : ℕ → ℕ) (L : Assignment) :
    Converse.Included (Templates.Integrals K) L ↔ Projective L :=
  (integral_language K L).trans (projective_iff L).symm

end Cont

end
end SharpPeriods.Cyclic
