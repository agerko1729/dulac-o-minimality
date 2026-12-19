module

public import PeriodWitness.Data
public import PeriodKatz.DominantAction

@[expose] public section

/-!
# Algebraic compatibility and local dominance on a ball domain
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart MvPolynomial Horizontal Metric Set

open scoped Topology

namespace Source

variable {n a j r l : ℕ} (W : Source n a j) (V : Neighborhood n a)

theorem dominant_iff :
    W.dominant V ↔ ∀ y ∈ W.good V, ∀ U ∈ 𝓝 y,
      (interior (point W.map '' (U ∩ W.good V))).Nonempty := by
  constructor
  · intro h y hy U hU
    obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨z,δ,hδ,hz⟩ := h y hy ε hε
    refine ⟨z,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ,hδ,?_⟩)⟩
    intro w hw
    obtain ⟨t,ht,hg,he⟩ := hz w hw
    exact ⟨t,⟨hs ht,hg⟩,he⟩
  · intro h y hy ε he
    obtain ⟨z,hz⟩ := h y hy _ (ball_mem_nhds y he)
    obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    refine ⟨z,δ,hδ,fun w hw => ?_⟩
    obtain ⟨t,⟨ht,hg⟩,he⟩ := hs hw
    exact ⟨t,ht,hg,he⟩

variable {A : Affine n a} {B : Ordinary j r} {P : CPoly j} {C : Ordinary.Numerators j r}
  {G : Gauge n a r l} {y : Space (n+a)}

theorem row_eq (he : A.eqs = W.eqs) (hr : ∀ t q, (G.rows t q).regular y) (i : Fin n) :
    W.rowDerivative G i y = A.rowDerivative G.rows i y := by
  ext t q
  unfold rowDerivative Affine.rowDerivative
  rw [← he,logarithmic_eq A i _ (hr t q)]

theorem connection_eq (he : A.eqs = W.eqs) (hB : B.OnPrincipal P C)
    (hm : ∀ i, (W.map i).regular y) (hy : eval (point W.map y) P ≠ 0) (i : Fin n) :
    W.connection P C i y = A.action B W.map i y := by
  ext t q
  rw [Affine.action,combine_apply]
  unfold connection
  apply Finset.sum_congr rfl
  intro u _
  rw [← he,logarithmic_eq A i _ (hm u),hB.eqn _ hy]

variable {W V}

def affine (h : W.valid G V P C) : Affine n a where
  eqs := W.eqs
  domain := V.domain
  isOpen := isOpen_ball
  nonsingular y hy := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h.1 y hy))

def model (h : W.valid G V P C) (hb : B.OnPrincipal P C) : (affine h).Model B l where
  map := W.map
  rows := G.rows
  left := G.left
  recover := G.recover
  map_regular y hy := (h.2.2 y hy).1
  into _ hy := hb.into (h.2.2 _ hy).2.1
  row_regular y hy := (h.2.2 y hy).2.2.1
  identity y hy := (h.2.2 y hy).2.2.2.1
  left_regular := h.2.1
  compatible y hy i := by
    obtain ⟨hm,hp,hr,_,hh⟩ := h.2.2 y hy
    rw [← W.row_eq (A := affine h) rfl hr,← W.connection_eq (A := affine h) rfl hb hm hp]
    exact hh i

end Source

end SharpPeriods.Witness
