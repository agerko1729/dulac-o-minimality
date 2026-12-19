module

public import PeriodGauges.GaugeRate

@[expose] public section

/-!
# Rational rows off the marked axes

A supported denominator is invertible on the good
locus near the center. A regular denominator can
be used with any supported denominator.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a r k : ℕ} {A : Affine n a} {D : A.Disc} {d c : D.Ring}
    {t : D.Field} {f : Space (n+a) → ℂ}

theorem Link.enlarge (h : D.Link c t f) (hd : c ∣ d) : D.Link d t f := by
  obtain ⟨e,rfl⟩ := hd
  obtain ⟨i,p,hp,hq⟩ := h
  refine ⟨i,p*e^i,?_,?_⟩
  · rw [map_mul,hp,mul_pow,map_mul,mul_right_comm]
  · rw [map_mul,hq,mul_pow,map_mul,mul_right_comm]

theorem Support.regular {q : CPoly (n+a)} (h : D.Support (D.pol q)) :
    ∀ᶠ x in 𝓝[A.good] D.center, eval x q ≠ 0 := by
  apply (D.trace_unit_iff _).mp
  rw [← (D.eval_poly q).puncture D]
  exact h.unit

theorem Link.regular (h : D.Support c) {p : Fraction (n+a)} (hp : p.regular D.center) :
    D.Link c (D.rat p) p.value := by
  exact Link.quotient h (D.eval_poly _) (D.eval_poly _) (isUnit_iff_dvd_one.mp (D.unit_pol.mpr hp) |>.trans (one_dvd _))

namespace RegularGauge

variable {V : D.Actions r} (G : D.RegularGauge V k)

def fraction (p : Fin (r+G.extra)) (t : Fin r) : Fraction (n+a) := ⟨G.rows p t,G.den⟩

theorem degree_fraction (p t) : (G.fraction p t).Degrees k := ⟨G.degree p t,G.bound⟩

theorem row_link {d : D.Ring} (hd : D.Support d) (h : D.pol G.den ∣ d) (p t) :
    D.Link d (D.packed G.den (G.rows p) t) (G.fraction p t).value :=
  Link.quotient hd (D.eval_poly _) (D.eval_poly _) h

theorem log_link {d : D.Ring} (hd : D.Support d) (h : D.pol G.den ∣ d) (p t i) :
    D.Link d (D.calculus.diff i (D.packed G.den (G.rows p) t)) (A.logDeriv i (G.fraction p t).value) :=
  Link.log_quotient hd (D.eval_poly _) (D.eval_poly _) (eval_analytic _ _) (eval_analytic _ _) h i

end RegularGauge

end SharpPeriods.AlgebraicChart.Affine.Disc

end

/-!
## Local models of bounded width and degree

Realize the field identities of a bounded gauge
simultaneously on a ball inside the affine chart.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc.RegularGauge

open Coordinates.PullData

variable {n a j r k : ℕ} {A : Affine n a} {D : A.Disc} {B : Ordinary j r}
    {π : Fin j → Fraction (n+a)} {c : D.Ring} {V : D.Actions r} (G : D.RegularGauge V k)

include G in
theorem model (hp : ∀ x ∈ A.good, ∀ i, (π i).regular x)
    (hi : MapsTo (point π) A.good B.base) (hc : D.Support c) (hl : D.Linked B π c V) :
    ∃ R > 0, Metric.ball D.center R ⊆ A.domain ∧ ∃ l ≤ k,
      ∃ M : (A.cut (Metric.ball D.center R) Metric.isOpen_ball).Model B l,
        M.map = π ∧ (∀ t q, (M.rows t q).Degrees k) ∧ (∀ i t q, (M.left i t q).Degrees k) := by
  let F := G.fraction
  let L := G.left
  let d := c * D.pol G.den
  have hd : D.Support d := hc.mul G.support
  have hd' : D.pol G.den ∣ d := dvd_mul_left ..
  have hf p t := G.row_link hd hd' p t
  have hL : ∀ᶠ x in 𝓝 D.center, ∀ i p t, (L i p t).regular x := by
    simp only [eventually_all]
    exact fun i p t => Fraction.regular_near (G.regular i p t)
  have hR : ∀ᶠ x in 𝓝[A.good] D.center, ∀ p t, (F p t).regular x :=
    G.support.regular.mono fun _ hx _ _ => hx
  have hI : ∀ᶠ x in 𝓝[A.good] D.center, restrict r G.extra * values F x = 1 := by
    have hh : ∀ᶠ x in 𝓝[A.good] D.center, ∀ i t : Fin r,
        (F (i.castAdd G.extra) t).value x = if i = t then 1 else 0 := by
      simp only [eventually_all]
      intro i t
      by_cases he : i = t
      · subst t
        simp only [↓reduceIte]
        exact (hf (i.castAdd G.extra) i).observe Link.one hd (by rw [G.identity,Pi.single_eq_same])
      · simp only [he,↓reduceIte]
        exact (hf (i.castAdd G.extra) t).observe Link.zero hd (by rw [G.identity,Pi.single_eq_of_ne (Ne.symm he)])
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
      have h₁ := (G.log_link hd hd' p t i).add (Link.sum Finset.univ fun b _ =>
        (hf p b).mul ((hl i b t).enlarge (dvd_mul_right ..)))
      have h₂ := Link.sum Finset.univ fun b _ => (Link.regular hd (G.regular i p b)).mul (hf b t)
      exact h₁.observe h₂ hd (G.equation i p t)
    filter_upwards [hh] with x hx i
    ext p t
    exact hx i p t
  have hA : ∀ᶠ x in 𝓝 D.center, x ∈ A.domain := A.isOpen.mem_nhds D.inside.1
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp ((hL.and (eventually_nhdsWithin_iff.mp (hR.and (hI.and hC)))).and hA)
  let M : (A.cut (Metric.ball D.center R) Metric.isOpen_ball).Model B (r+G.extra) :=
    { map := π
      rows := F
      left := L
      recover := restrict r G.extra
      map_regular := fun x hx => hp x (cut_good.mp hx).1
      into := fun _ hx => hi (cut_good.mp hx).1
      row_regular := fun _ hx => ((h (cut_good.mp hx).2).1.2 (cut_good.mp hx).1).1
      identity := fun _ hx => ((h (cut_good.mp hx).2).1.2 (cut_good.mp hx).1).2.1
      left_regular := fun _ hx => (h (cut_part.mp hx).2).1.1
      compatible := fun _ hx => ((h (cut_good.mp hx).2).1.2 (cut_good.mp hx).1).2.2 }
  exact ⟨R,hR,fun _ hx => (h hx).2,r+G.extra,G.small,M,rfl,G.degree_fraction,G.low⟩

end SharpPeriods.AlgebraicChart.Affine.Disc.RegularGauge