module

public import PeriodBridge.Arithmetic
public import PeriodCounts.Integral
public import PeriodGaps.Cost
public import PeriodGauges.Credit
public import PeriodGauges.WindowBound

@[expose] public section

/-!
# Bounded coverings for the certified volume system
-/

namespace SharpPeriods.Counts

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Uniformly bounded algebraic data for every logarithmic chart
-/

section qNil

open Height Boxes Horizontal Packing

variable {n r k s : ℕ} {P : CPoly n} {C : Ordinary.Numerators n r} {B : Ordinary n r}

/-- Only the numerical bound for the common lift radius and the
analytic estimates is still unspecified. -/
def Configuration (B : Ordinary n r) (s : ℕ) : Prop :=
  ∃ t ≤ s, ∃ W : Fin t → RawChart n, (∀ i, (W i).Small s) ∧
    ∀ᶠ T : ℕ in atTop, CoversBy W B (fun _ v => v.Shape s) T

attribute [local irreducible] levelZero

theorem configuration (hP : P ≠ 0) (hc : B.OnPrincipal P C) (N : Principal.NilModel P C)
    (hi : ∀ x ∈ B.base, MvPolynomial.eval x P ≠ 0)
    (hs : 32 ≤ s) (hn : n ≤ s) (hr : r ≤ s) (hp : P.totalDegree ≤ s)
    (hC : ∀ i t q, (C i t q).totalDegree ≤ s) :
    Configuration B (levelZero^[83] s) := by
  obtain ⟨A,hA⟩ := Alteration.Gaps.bounded_atlas hP hs hn hp
  let a := levelZero^[53] s
  let b := levelZero^[83] s
  have h₀ : s ≤ a := levelZero_iterate s (Nat.zero_le _)
  have h₁ : a ≤ b := levelZero_iterate s (show 53 ≤ 83 by decide)
  have h₂ : Hermann.modelRate a ≤ b := Hermann.model_within (by omega : 4 ≤ s)
    (show Within s 53 a from le_rfl)
  refine ⟨A.count,hA.count.trans h₁,sources A,fun i => (source_bound (hA.window i)).mono h₁,?_⟩
  apply projective_covers hi
  intro i x hx
  obtain ⟨v,hv,hx⟩ := (A.W i).shaped hP hc N (hA.window i) (hA.power i) (hr.trans h₀) (hp.trans h₀)
    (fun i t q => (hC i t q).trans h₀) hx
  exact ⟨v,hv.mono h₂,hx⟩

theorem configuration_level (hP : P ≠ 0) (hc : B.OnPrincipal P C) (N : Principal.NilModel P C)
    (hi : ∀ x ∈ B.base, MvPolynomial.eval x P ≠ 0)
    (hn : n ≤ upper k s) (hr : r ≤ upper k s) (hp : P.totalDegree ≤ upper k s)
    (hC : ∀ i t q, (C i t q).totalDegree ≤ upper k s) :
    Configuration B (upper (k+83) s) := by
  rw [Nat.add_comm k 83,upper,Function.iterate_add_apply]
  exact configuration hP hc N hi ((by decide : 32 ≤ 1000).trans (lower k s)) hn hr hp hC

end qNil

/-!
## Bounded coverings for the certified volume system
-/

section qCertified

open Height Boxes Horizontal Packing Flat.Volume Volumes AlgebraicChart

variable {N n r m d l k : ℕ}

attribute [local irreducible] levelZero

theorem volume_configuration (hd : 0 < d) (hm : m ≤ N) (hd' : d ≤ N) (hl : l ≤ N) :
    arity m d l ≤ Height.price N ∧ rank m d l ≤ Height.price N ∧
    ∃ (D : Sys m d l) (u : Finset (J m d l)) (L : Values m d l) (h : GKZ.Certificate D u L),
      Height.Bounded N _ D.den ∧ (∀ i j q, Height.Bounded N _ (D.num i j q)) ∧
      (∀ i, Height.Bounded N _ (L i)) ∧ Nonempty (Principal.NilModel (Nil.den D) (Nil.num D)) ∧
      Configuration (Bridge.ordinary D h.laws.flat) (upper 100 N) := by
  obtain ⟨_,ha,hr,D,u,L,h,hD,hC,hL⟩ := GKZ.bounded_volume N m d l hd hm hd' hl
  obtain ⟨A⟩ := Nil.of_gkz h.laws
  refine ⟨ha,hr,D,u,L,h,hD,hC,hL,⟨A⟩,?_⟩
  apply configuration_level (k := 17) (Bridge.den_nonzero D) (Bridge.principal D h.laws.flat)
    A (fun _ hx => hx) ha hr
  · rw [Nil.den,Bridge.extend_degree]
    exact hD.1
  intro i j q
  rw [Nil.num,Bridge.extend_degree]
  exact (hC i j q).1

/-- A bound on the scalar estimates may use an entirely new set of
source labels. All that carries over is the ordinary system. -/
def LiftBound (B : Ordinary n r) (s : ℕ) : Prop :=
  ∃ (t T : ℕ) (W : Fin t → RawChart n), Covers W B T ∧ (∀ i, degreeBound (W i).map s) ∧
    t ≤ s ∧ 0 < T ∧ T ≤ s

def ScaleBound (k : ℕ) : Prop :=
  ∀ N n r, n ≤ Height.price N → r ≤ Height.price N → ∀ (D : Bridge.Data n r) (h : D.ZeroCurvature),
    Height.Bounded N _ D.den → (∀ i j q, Height.Bounded N _ (D.num i j q)) →
    Nonempty (Principal.NilModel (Nil.den D) (Nil.num D)) →
    Configuration (Bridge.ordinary D h) (upper 100 N) → LiftBound (Bridge.ordinary D h) (upper k N)

theorem model_bound (h : ScaleBound k) : ModelBound k := by
  intro N m d l _ hd hn
  obtain ⟨ha,hr,D,u,L,c,hD,hC,_,hA,hB⟩ := volume_configuration (N := N) (m := m) (l := l)
    hd (by omega) (by omega) (by omega)
  exact ⟨D,u,L,c.integral.data,h N _ _ ha hr D c.laws.flat hD hC hA hB⟩

theorem scale_integral (h : ScaleBound k) : IntegralBound (upper (k+133)) :=
  model_integral (model_bound h)

attribute [local irreducible] upper

theorem scale_period (h : ScaleBound k) (hk : k+133 ≤ 2^20) : IntegralBound periodFormat :=
  period_integral (model_bound h) hk

end qCertified

end
end SharpPeriods.Counts
