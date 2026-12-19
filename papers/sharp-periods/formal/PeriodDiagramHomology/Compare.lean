module

public import PeriodDiagramHomology.Coordinates

@[expose] public section

/-!
# Linear homology of the total complex

The quotient module has exactly the same classes
as the cycle equivalence relation used in transport.
The identification sends a cycle to itself.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Chains
open scoped Classical

namespace SharpPeriods.Diagram.System

variable {G : Shape} (D : System G) (k : ℕ)

section Quotients

variable (R V : Type) [Ring R] [AddCommGroup V] [Module R V] (U W : Submodule R V)

def Classes := ↥U ⧸ W.comap U.subtype

namespace Classes

instance : AddCommGroup (Classes R V U W) := inferInstanceAs (AddCommGroup (↥U ⧸ W.comap U.subtype))

instance : Module R (Classes R V U W) := inferInstanceAs (Module R (↥U ⧸ W.comap U.subtype))

def mk : U →ₗ[R] Classes R V U W := (W.comap U.subtype).mkQ

theorem mk_eq {x y : U} : mk R V U W x = mk R V U W y ↔ x.val-y.val ∈ W := Submodule.Quotient.eq _

theorem mk_zero {x : U} : mk R V U W x = 0 ↔ x.val ∈ W := Submodule.Quotient.mk_eq_zero _

theorem onto : Function.Surjective (mk R V U W) := (W.comap U.subtype).mkQ_surjective

def lift {M : Type} [AddCommGroup M] [Module R M] (f : U →ₗ[R] M) (h : W.comap U.subtype ≤ f.ker) :
    Classes R V U W →ₗ[R] M := (W.comap U.subtype).liftQ f h

end Classes

end Quotients

instance {V : Type} [AddCommGroup V] [Module ℚ V] [Module ℂ V] [IsScalarTower ℚ ℂ V]
    (U W : Submodule ℂ V) : Module ℚ (Classes ℂ V U W) := inferInstanceAs (Module ℚ (↥U ⧸ W.comap U.subtype))

instance {V : Type} [AddCommGroup V] [Module ℚ V] [Module ℂ V] [IsScalarTower ℚ ℂ V]
    (U W : Submodule ℂ V) : IsScalarTower ℚ ℂ (Classes ℂ V U W) :=
  inferInstanceAs (IsScalarTower ℚ ℂ (↥U ⧸ W.comap U.subtype))

def nullCycles := (D.boundaries k).comap (D.cycles k).subtype

abbrev Betti := Classes ℂ D.Total (D.cycles k) (D.boundaries k)

def classOf : D.cycles k →ₗ[ℂ] D.Betti k := Classes.mk ℂ D.Total (D.cycles k) (D.boundaries k)

theorem same_class {x y : D.cycles k} : D.classOf k x = D.classOf k y ↔ D.same k x y :=
  Classes.mk_eq ℂ D.Total (D.cycles k) (D.boundaries k)

theorem class_zero {x : D.cycles k} : D.classOf k x = 0 ↔ x.val ∈ D.boundaries k :=
  Classes.mk_zero ℂ D.Total (D.cycles k) (D.boundaries k)

def identify : D.H k ≃ D.Betti k :=
  Equiv.ofBijective (Quotient.lift (D.classOf k) (fun _ _ h => (D.same_class k).mpr h)) (by
    constructor
    · intro x y h
      obtain ⟨u,rfl⟩ := D.project_surjective k x
      obtain ⟨v,rfl⟩ := D.project_surjective k y
      exact (D.class_eq k).mpr ((D.same_class k).mp h)
    · intro x
      obtain ⟨u,hu⟩ := Classes.onto ℂ D.Total (D.cycles k) (D.boundaries k) x
      exact ⟨D.project k u,hu⟩)

theorem identify_project (z : D.cycles k) : D.identify k (D.project k z) = D.classOf k z := rfl

namespace Supported

variable {D} (S : D.Supported) (k : ℕ)

def qChains : Submodule ℚ D.Total :=
  (D.grade k).restrictScalars ℚ ⊓ (S.all.restrictScalars ℚ ⊓ D.rational)

def qCycles : Submodule ℚ D.Total :=
  (D.cycles k).restrictScalars ℚ ⊓ (S.all.restrictScalars ℚ ⊓ D.rational)

def qBoundaries : Submodule ℚ D.Total := (S.qChains (k+1)).map (D.diff.restrictScalars ℚ)

def qNull := (S.qBoundaries k).comap (S.qCycles k).subtype

abbrev QBetti := Classes ℚ D.Total (S.qCycles k) (S.qBoundaries k)

def qClass : S.qCycles k →ₗ[ℚ] S.QBetti k := Classes.mk ℚ D.Total (S.qCycles k) (S.qBoundaries k)

theorem q_zero {x : S.qCycles k} : S.qClass k x = 0 ↔ x.val ∈ S.qBoundaries k :=
  Classes.mk_zero ℚ D.Total (S.qCycles k) (S.qBoundaries k)

def includeCycle : S.qCycles k →ₗ[ℚ] D.cycles k where
  toFun x := ⟨x.val,x.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def includeClass : S.QBetti k →ₗ[ℚ] D.Betti k :=
  Classes.lift ℚ D.Total (S.qCycles k) (S.qBoundaries k) (((D.classOf k).restrictScalars ℚ).comp (S.includeCycle k)) (by
    rintro x ⟨w,hw,he⟩
    exact (D.class_zero k).mpr ⟨w,hw.1,he⟩)

theorem include_qClass (x : S.qCycles k) :
    S.includeClass k (S.qClass k x) = D.classOf k (S.includeCycle k x) := rfl

end Supported

end SharpPeriods.Diagram.System

end

/-!
## The canonical complexification map

The scalar factor comes first. It multiplies
the complex class of the given rational cycle.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Chains
open scoped Classical TensorProduct

namespace SharpPeriods.Diagram.Coeff

variable {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module ℂ W] [IsScalarTower ℚ ℂ W]

def multiply (u : V →ₗ[ℚ] W) : ℂ ⊗[ℚ] V →ₗ[ℂ] W :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℂ _ u)

theorem multiply_tmul (u : V →ₗ[ℚ] W) (c : ℂ) (z : V) : multiply u (c ⊗ₜ[ℚ] z) = c • u z := rfl

theorem tensor_coordinates (x : ℂ ⊗[ℚ] V) :
    ∃ (s : Finset Index) (v : Index → V), x = ∑ i ∈ s, B i ⊗ₜ[ℚ] v i := by
  suffices H : ∃ s : Finset Index, ∀ t : Finset Index, s ⊆ t → ∃ v : Index → V,
      x = ∑ i ∈ t, B i ⊗ₜ[ℚ] v i by
    obtain ⟨s,hs⟩ := H
    exact ⟨s,hs s (by rfl)⟩
  induction x using TensorProduct.inductionOn with
  | tmul c z =>
    refine ⟨(B.repr c).support,fun t ht => ⟨fun i => B.repr c i • z,?_⟩⟩
    calc
      c ⊗ₜ[ℚ] z = (∑ i ∈ t, B.repr c i • B i) ⊗ₜ[ℚ] z := by rw [sum ht]
      _ = _ := by rw [TensorProduct.sum_tmul]; simp only [TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨r,hr⟩ := hy
    refine ⟨s ∪ r, fun t ht => ?_⟩
    obtain ⟨u,hu⟩ := hs t (Finset.subset_union_left.trans ht)
    obtain ⟨v,hv⟩ := hr t (Finset.subset_union_right.trans ht)
    exact ⟨fun i => u i + v i,by simp only [hu,hv,TensorProduct.tmul_add,Finset.sum_add_distrib]⟩

end SharpPeriods.Diagram.Coeff

namespace SharpPeriods.Diagram.System.Supported

variable {G : Shape} {D : System G} (S : D.Supported) (k : ℕ)

def compare : ℂ ⊗[ℚ] (S.QBetti k) →ₗ[ℂ] D.Betti k :=
  Coeff.multiply (S.includeClass k)

theorem compare_tmul (c : ℂ) (x : S.qCycles k) :
    S.compare k (c ⊗ₜ[ℚ] S.qClass k x) = c • D.classOf k (S.includeCycle k x) := rfl

variable (h : G.Rational) (hg : S.Generated) (hc : D.Cancel) (P : S.Shift)

include h hg hc P in
theorem rational_fill {z : D.Total} (hz : z ∈ S.all) (hr : z ∈ D.rational) :
    z ∈ S.qBoundaries k ↔ z ∈ D.boundaries k := by
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨w,hw.1,he⟩
  · intro hd
    obtain ⟨w,hw,hs,he⟩ := S.filling hc P hd hz
    obtain ⟨u,hu,hu1⟩ := Coeff.split
    refine ⟨D.change u w,⟨D.change_grade u hw,hg.stable u hs,D.change_rational u hu w⟩,?_⟩
    change D.diff (D.change u w) = z
    rw [← D.change_diff u h,he,D.change_fixed u hr hu1]

end SharpPeriods.Diagram.System.Supported

end

/-!
## Complexifying rational diagram homology

A basis expansion of a supported cycle proves
surjectivity. Projection onto each field coordinate
of a bounding relation and rational filling prove
injectivity.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Chains
open scoped Classical TensorProduct

namespace SharpPeriods.Diagram.System.Supported

variable {G : Shape} {D : System G} (S : D.Supported) (k : ℕ)
    (s : Finset Coeff.Index) (v : Coeff.Index → S.qCycles k)

def assemble : D.cycles k := ∑ i ∈ s, Coeff.B i • S.includeCycle k (v i)

theorem assemble_total : (S.assemble k s v).val = ∑ i ∈ s, Coeff.B i • (v i).val := by
  change (D.cycles k).subtype (S.assemble k s v) = _
  simp only [assemble,map_sum,map_smul]
  rfl

theorem assemble_class :
    D.classOf k (S.assemble k s v) = S.compare k (∑ i ∈ s, Coeff.B i ⊗ₜ[ℚ] S.qClass k (v i)) := by
  simp only [assemble,map_sum,map_smul,compare_tmul]

theorem assemble_coord {i : Coeff.Index} (hi : i ∈ s) :
    D.change (Coeff.coord i) (S.assemble k s v).val = (v i).val := by
  rw [assemble_total,map_sum,Finset.sum_eq_single i]
  · rw [D.change_scalar _ (v i).2.2.2,Coeff.read,ite_eq_left rfl,one_smul]
  · intro j _ hj
    rw [D.change_scalar _ (v j).2.2.2,Coeff.read,ite_eq_right hj,zero_smul]
  · exact fun h => (h hi).elim

variable (h : G.Rational) (hg : S.Generated) (hc : D.Cancel) (P : S.Shift)

include h hg hc P in
theorem compare_injective : Function.Injective (S.compare k) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨t,u,hu⟩ := Coeff.tensor_coordinates x
  have hv (i : Coeff.Index) : ∃ z, S.qClass k z = u i := Classes.onto ℚ D.Total (S.qCycles k) (S.qBoundaries k) (u i)
  choose w hw using hv
  simp only [← hw] at hu
  rw [hu,← assemble_class,D.class_zero] at hx
  rw [hu]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hb := D.change_boundary (Coeff.coord i) h hx
  rw [S.assemble_coord k t w hi] at hb
  have hr := (S.rational_fill k h hg hc P (w i).2.2.1 (w i).2.2.2).mpr hb
  rw [(S.q_zero k).mpr hr,TensorProduct.tmul_zero]

include h hg hc P in
theorem compare_surjective : Function.Surjective (S.compare k) := by
  intro x
  obtain ⟨v,hv⟩ := Classes.onto ℂ D.Total (D.cycles k) (D.boundaries k) x
  obtain ⟨z,hz,hs,he⟩ := S.representative hc P v.2
  obtain ⟨t,ht⟩ := D.coordinates hz.1
  let w (i : Coeff.Index) : S.qCycles k :=
    ⟨D.change (Coeff.coord i) z,D.change_cycle _ h hz,hg.stable _ hs,D.change_rational _ (Coeff.inR i) z⟩
  have hf : (S.assemble k t w).val = z := (S.assemble_total k t w).trans ht.symm
  refine ⟨_,(S.assemble_class k t w).symm.trans ((D.same_class k).mpr ?_ |>.trans hv)⟩
  rw [hf]
  exact he.symm

def complexification : ℂ ⊗[ℚ] (S.QBetti k) ≃ₗ[ℂ] D.Betti k :=
  LinearEquiv.ofBijective (S.compare k) ⟨S.compare_injective k h hg hc P,S.compare_surjective k h hg hc P⟩

end SharpPeriods.Diagram.System.Supported