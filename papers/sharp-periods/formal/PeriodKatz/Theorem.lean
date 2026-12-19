module

public import PeriodKatz.DominantAction
public import PeriodKatz.NilRegular
public import PeriodSplit.Rational

@[expose] public section

/-!
# Regular singularities, quasi-unipotence and graph bounds

A flat rational system with an arithmetic model
of nilpotent coordinate curvatures satisfies a
bounded-order Fuchs relation at every marked prime.
Every locally dominant rational model has
quasi-unipotent transverse monodromy. The graph
bound is uniform in the section and pairing.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpLN SharpLN.LN SharpPeriods.Arithmetic SharpPeriods.Lattice
open SharpPeriods.Horizontal SharpPeriods.Boxes SharpPeriods.AlgebraicChart SharpPeriods.Exponential

namespace SharpPeriods.Arithmetic

variable (F : Type) [Field F] [CharZero F]

theorem manyPrimes : ManyPrimes F := fun _ h _ hz => Split.specialize_large h hz

theorem rationalPrimes : RationalPrimes F := fun _ h _ hf => Split.rational h hf

end SharpPeriods.Arithmetic

namespace SharpPeriods.AlgebraicChart.Affine.Disc.Projection

variable {n a j r : ℕ} {A : Affine n a} {D : A.Disc} {P : CPoly j} {C : Ordinary.Numerators j r}
    (W : D.Projection P C) {B : Ordinary j r} (hp : P ≠ 0) (h : B.OnPrincipal P C) (N : Principal.NilModel P C)

include hp h N in
theorem fuchs_bound (i : Fin n) (hi : i.val < D.s) (b : Fin r) :
    ∃ q : List ℚ, q.length ≤ r ∧
      (D.axisEuler i W.action hi).run q (Pi.single b 1) ∈
        lower ((D.axisEuler i W.action hi).cyclic q (Pi.single b 1)) (D.generator i) :=
  D.arithmetic_fuchs W.action i hi (W.commuting hp h) (manyPrimes _) (rationalPrimes _)
    (W.spreads i hp h N) b

include hp h N in
theorem fuchs : D.Fuchs W.action := by
  intro i hi b
  obtain ⟨q,_,he⟩ := W.fuchs_bound hp h N i hi b
  exact ⟨q,he⟩

include hp h N in
theorem tame : D.TameAxes W.action := D.tame_of_fuchs W.action (W.commuting hp h) (W.fuchs hp h N)

end SharpPeriods.AlgebraicChart.Affine.Disc.Projection

namespace SharpPeriods.AlgebraicChart.Affine.Model

variable {n a j r l : ℕ} {A : Affine n a} {B : Ordinary j r} (M : A.Model B l)
  {P : CPoly j} {C : Ordinary.Numerators j r} (hp : P ≠ 0) (h : B.OnPrincipal P C)
  (N : Principal.NilModel P C) (hg : MapsTo (point M.map) A.good {x | eval x P ≠ 0}) (hd : A.Dominant M.map)

include hp h N hg hd in
theorem quasi_of_nil (D : A.Disc) (k : Fin D.s) : QuasiUnipotent ((M.chart D).system.monodromy k) := by
  let W := D.projection M.map M.map_regular hd P C
  let i := D.idx k
  have hi : i.val < D.s := k.isLt
  obtain ⟨F,hF⟩ := Disc.sheet_of_tame hi (W.commuting hp h) (W.tame hp h N i hi)
  exact Disc.quasi_of_sheet (D := D) (M.chart D).system k F (M.mer_pulled hp h hg hd D k) hF

include hp h N hg hd in
theorem circles_of_nil : M.Circles := fun D k => (M.quasi_of_nil hp h N hg hd D k).circle

end SharpPeriods.AlgebraicChart.Affine.Model

namespace SharpPeriods.Alteration.Projective.Atlas

variable {n r : ℕ} {P : CPoly n} {C : Ordinary.Numerators n r} (T : Atlas P)
    {B : Ordinary n r} (hp : P ≠ 0) (h : B.OnPrincipal P C) (N : Principal.NilModel P C)

include hp h N in
theorem fuchs_of_nil : T.Fuchs C := fun i D => ((T.W i).projection D C).fuchs hp h N

include hp h N in
theorem tame_of_nil : T.Tame C := T.tame_of_fuchs C hp h (T.fuchs_of_nil hp h N)

end SharpPeriods.Alteration.Projective.Atlas

namespace SharpPeriods.Horizontal.Principal

variable {n r : ℕ} {P : CPoly n} {C : Ordinary.Numerators n r}
    {B : Ordinary n r} (hp : P ≠ 0) (h : B.OnPrincipal P C) (N : NilModel P C)

include hp h N in
theorem cover_of_nil : ∃ b₀, ∀ b ≥ b₀, Nonempty (PrincipalCover B P b) := by
  obtain ⟨T⟩ := Alteration.Projective.atlas hp
  exact T.tame_cover C hp h (T.tame_of_nil hp h N)

include hp h N in
theorem graph_of_nil (k d b v e : ℕ) :
    ∃ J : ℕ, ∀ (I : Input k n d b), MapsTo (baseMap I.map) I.source {x | eval x P ≠ 0} →
      ∀ (Q : Pairing k r v e) (X : RealSpace k → Horizontal.Vector r),
        Q.regular I.source → B.RealSolution I.source (baseMap I.map) X →
        Psi ((v+v)+k) (valueGraph I.source (Q.value X)) (Family.formatCap J) (Family.degreeCap J) :=
  graph_of_cover (cover_of_nil hp h N) k d b v e

end SharpPeriods.Horizontal.Principal