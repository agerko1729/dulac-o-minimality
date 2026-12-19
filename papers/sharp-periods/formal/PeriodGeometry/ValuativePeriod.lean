module

public import PeriodGeometry.AxisEuler
public import PeriodGeometry.ResiduePlace
public import PeriodGeometry.ProjectivePeriod
public import PeriodGeometry.FuchsTest

@[expose] public section

/-!
# A local logarithmic sheet from one transverse lattice

In a common basis all logarithmic coefficients are
regular. The other parameters are units at this prime.
Only the transverse coefficient needs a residual
annihilator.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN.LN SharpPeriods.Lattice SharpPeriods.HolomorphicGerm

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a r l : ℕ} {A : Affine n a} (D : A.Disc) (i : Fin n)

theorem parameter_off {j : Fin n} (h : i ≠ j) : D.normalized j ∉ D.prime i := by
  change D.normalized j ∉ Ideal.span {D.params.param i}
  rw [← D.params.kernel]
  intro hn
  change restrictValue i (D.normalized j).val = 0 at hn
  rw [D.normalized_coord,HolomorphicGerm.coord,restrict_germ,germ_zero] at hn
  apply coord_ne j
  apply (germ_zero _).mpr
  exact hn.mono fun x hx => by simpa only [Function.comp_apply,erase_apply,ite_eq_right h] using hx

theorem marked_unit {j : Fin n} (h : j ≠ D.order.symm i) : IsUnit (D.baseMap i (D.marked j)) := by
  by_cases he : A.u D.center j ≠ 0
  · exact ((local_unit D.germ_analytic _).mpr (by rwa [D.mark_value])).map _
  rw [D.marked_rule,not_ne_iff.mp he,map_zero,zero_add,map_mul]
  refine (D.scale_unit.map _).mul ((IsLocalization.AtPrime.isUnit_to_map_iff (D.At i) (D.prime i) _).mpr ?_)
  exact D.parameter_off i (fun he => h (D.order.eq_symm_apply.mpr he.symm))

def divisor (j : Fin n) := D.mapRing (D.marked j)

theorem divisor_ne (j : Fin n) : D.divisor j ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (D.marked_detected j).1

theorem log_divisor (j k : Fin n) :
    D.calculus.diff j (D.divisor k) / D.divisor k = if j=k then 1 else 0 := by
  have he : D.calculus.diff j (D.divisor k) = D.mapRing (D.δ j (D.marked k)) := (D.calculus.base_eq ..).symm
  rw [he,D.δ_marked]
  split
  · exact div_self (D.divisor_ne _)
  · rw [map_zero,zero_div]

theorem div_regular {v : D.Field} (hv : InRing (D.At i) v) {j : Fin n} (hj : j ≠ D.order.symm i) :
    InRing (D.At i) (v / D.divisor j) := by
  apply InRing.of_unit_mul (D.marked_unit i hj)
  rw [show algebraMap (D.At i) D.Field (D.baseMap i (D.marked j)) = D.divisor j from D.tower _ _,
    div_mul_cancel₀ _ (D.divisor_ne _)]
  exact hv

theorem div_generator (hi : i.val < D.s) {v : D.At i} (hv : D.generator i ∣ v) :
    InRing (D.At i) (D.incl i v / D.divisor (D.order.symm i)) := by
  have he : A.u D.center (D.order.symm i) = 0 := (D.first _).mp (by simpa using hi)
  obtain ⟨u,rfl⟩ := hv
  rw [divisor,D.marked_rule,he,map_zero,zero_add,Equiv.apply_symm_apply,map_mul,map_mul]
  change InRing (D.At i) (_ * D.incl i u / (D.embed _ * D.parameter i))
  rw [show D.incl i (D.generator i) = D.parameter i from (D.parameter_eq i).symm,
    mul_comm (D.parameter i),mul_div_mul_right _ _ (D.parameter_ne i)]
  exact ⟨u * D.axisScalar i (D.ρ:ℂ)⁻¹,by
    rw [map_mul,show algebraMap _ _ _ = _ from D.scalar_tower i _,map_inv₀,div_eq_mul_inv]
    rfl⟩

theorem map_packet (M : Matrix (Fin l) (Fin l) (D.At i)) (q : List ℚ) :
    (packet (D.axisRat i) M q).map (D.incl i) = factors D.embed (M.map (D.incl i)) q := by
  induction q with
  | nil => exact Matrix.map_one _ (map_zero _) (map_one _)
  | cons b q ih =>
    rw [packet,factors,Matrix.map_mul,ih]
    congr 1
    ext t k
    simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
      map_sub,map_mul,D.rat_tower]
    split <;> simp

variable {D i} {V : D.Actions r} {q : List ℚ}
    (F : Framing (D.axisOps i V) (D.generator i) (D.axisRat i) (D.order.symm i) q)

def tameSheet : D.LocalSheet i V where
  size := F.size
  count := n
  rows := F.rows
  recover := F.recover
  identity := F.identity
  param := D.divisor
  valid := D.divisor_ne
  into j := ⟨D.baseMap i (D.marked j),D.tower i _⟩
  coefficient j := (F.left j).map (D.incl i)
  regular _ _ _ := InRing.map _
  equation j a b := by
    simp only [D.log_divisor,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
    have he := congrFun (F.equation j a) b
    simp only [mix,Finset.sum_apply,Pi.smul_apply] at he
    simp only [Algebra.smul_def] at he
    exact he

theorem tame_residues (hi : i.val < D.s) : (tameSheet F).Residues D.embed := by
  constructor
  · intro j
    change Fin n at j
    by_cases hj : j = D.order.symm i
    · subst j
      refine ⟨q,fun t k => ?_⟩
      change Fin F.size at t k
      change InRing (D.At i) (factors D.embed ((F.left _).map (D.incl i)) q t k / D.divisor (D.order.symm i))
      rw [← D.map_packet,Matrix.map_apply]
      exact D.div_generator i hi (F.spectrum t k)
    refine ⟨[],fun t k => ?_⟩
    change Fin F.size at t k
    apply D.div_regular i _ hj
    change InRing (D.At i) ((1 : Matrix (Fin F.size) (Fin F.size) D.Field) t k)
    rw [Matrix.one_apply]
    split
    · exact ⟨1,map_one _⟩
    · exact InRing.zero
  · intro j k a b
    change Fin n at j k
    change Fin F.size at a b
    let H := fun j => (F.left j).map (D.incl i)
    let x := (H j * H k) a b - (H k * H j) a b
    have hx : InRing (D.At i) x := by
      unfold x H
      rw [← Matrix.map_mul,← Matrix.map_mul,Matrix.map_apply,Matrix.map_apply,← map_sub]
      exact InRing.map _
    change ∃ u, InRing (D.At i) u ∧ ∃ v, InRing (D.At i) v ∧ x = D.divisor j * u + D.divisor k * v
    by_cases hj : j = D.order.symm i
    · by_cases hk : k = D.order.symm i
      · exact ⟨0,InRing.zero,0,InRing.zero,by simp [x,hj,hk]⟩
      exact ⟨0,InRing.zero,_,D.div_regular i hx hk,by rw [mul_zero,zero_add,mul_div_cancel₀ _ (D.divisor_ne _)]⟩
    exact ⟨_,D.div_regular i hx hj,0,InRing.zero,by rw [mul_zero,add_zero,mul_div_cancel₀ _ (D.divisor_ne _)]⟩

theorem sheet_of_tame (hi : i.val < D.s) (h : D.calculus.CommutingRows V) (ht : D.Tame i V hi) :
    ∃ G : D.LocalSheet i V, G.Residues D.embed := by
  obtain ⟨q,⟨G⟩⟩ := D.tame_framing i V hi h ht
  exact ⟨tameSheet G,tame_residues G hi⟩

end SharpPeriods.AlgebraicChart.Affine.Disc

end

/-!
## The period graph bound from one-dimensional valuation tests

At a marked divisor it suffices to test its single
transverse Euler derivative. The proof derives the
common lattice, its residual congruences, the local
monodromies and the compact family of gauges. One
criterion uses a scalar Fuchs relation for each
original row.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice SharpPeriods.Exponential SharpPeriods.AlgebraicChart

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a r : ℕ} {A : Affine n a} (D : A.Disc) (V : D.Actions r)

def TameAxes := ∀ (i : Fin n) (hi : i.val < D.s), D.Tame i V hi

theorem lattices_of_tame (h : D.calculus.CommutingRows V) (ht : D.TameAxes V) : D.BoundaryLattices V := by
  rintro p _ _ hp ⟨j,hj⟩
  obtain ⟨he,rfl⟩ := D.resolve_place j p hp hj
  obtain ⟨F,_⟩ := sheet_of_tame he h (ht _ he)
  exact ⟨F.frame⟩

def Fuchs := ∀ (i : Fin n) (hi : i.val < D.s) (a : Fin r),
    (D.axisEuler i V hi).Fuchs (Pi.single a 1)

theorem tame_of_fuchs (h : D.calculus.CommutingRows V) (hf : D.Fuchs V) : D.TameAxes V := by
  intro i hi
  obtain ⟨N,q,hN,hs,hq⟩ := (D.compatible i V hi h).fuchs_lattice Finset.univ (fun j => Pi.single j 1)
    (fun j _ => hf i hi j)
  refine ⟨N,q,hN,?_,hq⟩
  have he : standards D.Field r ⊆ N := by
    rintro _ ⟨j,rfl⟩
    exact hs j (Finset.mem_univ _)
  apply top_unique
  refine le_trans ?_ (Submodule.span_mono he)
  rw [span_standards]
  exact fun x _ j => ⟨_,rfl⟩

end SharpPeriods.AlgebraicChart.Affine.Disc

namespace SharpPeriods.Alteration.Projective

variable {n r : ℕ} {P : CPoly n} {B : Ordinary n r} (C : Ordinary.Numerators n r)

namespace Window

variable (W : Window P)

def Tame := ∀ D : W.V.Disc, D.TameAxes (W.action D C)

theorem models_of_tame (hp : P ≠ 0) (h : B.OnPrincipal P C) (ht : W.Tame C) :
    W.V.LocalModels B W.map W.K := by
  intro x hx
  obtain ⟨E,rfl⟩ := W.V.disc_exists (W.B.part hx)
  have hb := E.lattices_of_tame _ (W.commuting E C h hp) (ht E)
  obtain ⟨U,hu,hx',l,M,hM⟩ := W.local_model E C h hb
  refine ⟨U,hu,hx',l,M,hM,fun X j => ?_⟩
  let D := Affine.widen X
  let i := D.idx j
  have hi : i.val < D.s := j.isLt
  obtain ⟨F,hF⟩ := Affine.Disc.sheet_of_tame hi (W.commuting D C h hp) (ht D i hi)
  exact (Affine.Disc.quasi_of_sheet (D := D) (M.chart X).system j F (W.mer_action C M h hM X j) hF).circle

end Window

namespace Atlas

variable (T : Atlas P)

def Tame := ∀ i, (T.W i).Tame C

def Fuchs := ∀ i (D : (T.W i).V.Disc), D.Fuchs ((T.W i).action D C)

theorem tame_of_fuchs (hp : P ≠ 0) (h : B.OnPrincipal P C) (hf : T.Fuchs C) : T.Tame C :=
  fun i D => D.tame_of_fuchs _ ((T.W i).commuting D C h hp) (hf i D)

theorem tame_cover (hp : P ≠ 0) (h : B.OnPrincipal P C) (ht : T.Tame C) :
    ∃ b₀, ∀ b ≥ b₀, Nonempty (PrincipalCover B P b) :=
  ⟨T.degrees,fun _ h' => T.principal_cover B (fun i => (T.W i).models_of_tame C hp h (ht i)) h'⟩

theorem graph_of_fuchs (hp : P ≠ 0) (h : B.OnPrincipal P C) (hf : T.Fuchs C)
    (k d b v e : ℕ) :
    ∃ J : ℕ, ∀ (I : Input k n d b), MapsTo (baseMap I.map) I.source {x | eval x P ≠ 0} →
      ∀ (Q : Pairing k r v e) (X : RealSpace k → Horizontal.Vector r),
        Q.regular I.source → B.RealSolution I.source (baseMap I.map) X →
        Psi ((v+v)+k) (valueGraph I.source (Q.value X)) (Family.formatCap J) (Family.degreeCap J) :=
  Principal.graph_of_cover (T.tame_cover C hp h (T.tame_of_fuchs C hp h hf)) k d b v e

end Atlas

end SharpPeriods.Alteration.Projective