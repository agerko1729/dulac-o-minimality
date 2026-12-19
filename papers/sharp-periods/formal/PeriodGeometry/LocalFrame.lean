module

public import PeriodGeometry.BoundaryLattice
public import PeriodGeometry.RealizeRows

@[expose] public section

/-!
# Local affine models from the differential lattice

Realize the generators of the stable hull as rational
rows. After restricting to an open neighborhood the
equations, recovery and regularity hold simultaneously.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine

variable {n a j r : ℕ} (A : Affine n a)

def cut (U : Set (Space (n+a))) (hu : IsOpen U) : Affine n a :=
  ⟨A.eqs,A.domain ∩ U,A.isOpen.inter hu,fun _ hx => A.nonsingular _ hx.1⟩

variable {A} {U : Set (Space (n+a))} {hu : IsOpen U}

theorem cut_part {x : Space (n+a)} : x ∈ (A.cut U hu).part ↔ x ∈ A.part ∧ x ∈ U :=
  ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem cut_good {x : Space (n+a)} : x ∈ (A.cut U hu).good ↔ x ∈ A.good ∧ x ∈ U :=
  ⟨fun h => ⟨⟨(cut_part.mp h.1).1,h.2⟩,(cut_part.mp h.1).2⟩,
   fun h => ⟨cut_part.mpr ⟨h.1.1,h.2⟩,h.1.2⟩⟩

def widen (D : (A.cut U hu).Disc) : A.Disc :=
  ⟨D.center,(cut_part.mp D.inside).1,D.R,D.ρ,D.radius,D.scale,D.s,D.axes,D.order,D.first,
    fun _ h => (D.sub h).1,D.safe,D.select⟩

theorem widen_lift (D : (A.cut U hu).Disc) : (widen D).lift = D.lift := rfl

namespace Disc

open Coordinates.PullData

variable (D : A.Disc) {B : Ordinary j r} {π : Fin j → Fraction (n+a)}
    {c : D.Ring} {V : D.Actions r}

theorem local_model (hp : ∀ x ∈ A.good, ∀ i, (π i).regular x)
    (hi : MapsTo (point π) A.good B.base)
    (hc : D.Support c) (hl : D.Linked B π c V) (hb : D.BoundaryLattices V) :
    ∃ (U : Set (Space (n+a))) (hu : IsOpen U), D.center ∈ U ∧
      ∃ l, ∃ M : (A.cut U hu).Model B l, M.map = π := by
  obtain ⟨G,m,hG⟩ := D.gauge hc hl hb
  let S := fun p t => Classical.choice (realization hc (hG p t))
  let F := fun p t => (S p t).q
  let L := fun i p t => D.repr (G.left i p t)
  have hL : ∀ᶠ x in 𝓝 D.center, ∀ i p t, (L i p t).regular x := by
    simp only [eventually_all]
    exact fun i p t => Fraction.regular_near (D.repr_regular _)
  have hR : ∀ᶠ x in 𝓝[A.good] D.center, ∀ p t, (F p t).regular x := by
    simp only [eventually_all]
    exact fun p t => (S p t).regular
  have hI : ∀ᶠ x in 𝓝[A.good] D.center, restrict r G.extra * values F x = 1 := by
    have hh : ∀ᶠ x in 𝓝[A.good] D.center, ∀ i t : Fin r,
        (F (i.castAdd G.extra) t).value x = if i = t then 1 else 0 := by
      simp only [eventually_all]
      intro i t
      by_cases he : i = t
      · subst t
        simp only [↓reduceIte]
        exact (S (i.castAdd G.extra) i).value.observe Link.one hc (by rw [G.identity,Pi.single_eq_same])
      · simp only [he,↓reduceIte]
        exact (S (i.castAdd G.extra) t).value.observe Link.zero hc (by rw [G.identity,Pi.single_eq_of_ne (Ne.symm he)])
    filter_upwards [hh] with x hx
    ext i t
    rw [Coordinates.PullData.restrict_apply,one_apply]
    exact hx i t
  have hC : ∀ᶠ x in 𝓝[A.good] D.center, ∀ i, A.rowDerivative F i x + values F x * A.action B π i x =
      values (L i) x * values F x := by
    have hh : ∀ᶠ x in 𝓝[A.good] D.center, ∀ i p t,
        A.logDeriv i (F p t).value x + ∑ b, (F p b).value x * A.action B π i x b t =
          ∑ b, (L i p b).value x * (F b t).value x := by
      simp only [eventually_all]
      intro i p t
      have h₁ := ((S p t).log i).add (Link.sum Finset.univ fun b _ => (S p b).value.mul (hl i b t))
      have h₂ := Link.sum Finset.univ fun b _ => (Link.scalar (G.left i p b)).mul (S b t).value
      apply h₁.observe h₂ hc
      have he := congrFun (G.equation i p) t
      change D.calculus.diff i (G.rows p t) + ∑ b, G.rows p b * V i b t =
        (∑ b, G.left i p b • G.rows b) t at he
      simp only [Finset.sum_apply,Pi.smul_apply] at he
      simp only [Algebra.smul_def] at he
      exact he
    filter_upwards [hh] with x hx i
    ext p t
    exact hx i p t
  obtain ⟨U,hU,hu,hD⟩ := mem_nhds_iff.mp (hL.and (eventually_nhdsWithin_iff.mp (hR.and (hI.and hC))))
  let M : (A.cut U hu).Model B (r+G.extra) :=
    { map := π
      rows := F
      left := L
      recover := restrict r G.extra
      map_regular := fun x hx => hp x (cut_good.mp hx).1
      into := fun _ hx => hi (cut_good.mp hx).1
      row_regular := fun _ hx => ((hU (cut_good.mp hx).2).2 (cut_good.mp hx).1).1
      identity := fun _ hx => ((hU (cut_good.mp hx).2).2 (cut_good.mp hx).1).2.1
      left_regular := fun _ hx => (hU (cut_part.mp hx).2).1
      compatible := fun _ hx => ((hU (cut_good.mp hx).2).2 (cut_good.mp hx).1).2.2 }
  exact ⟨U,hu,hD,r+G.extra,M,rfl⟩

end Disc

end SharpPeriods.AlgebraicChart.Affine