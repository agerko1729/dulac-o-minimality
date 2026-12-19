module

public import PeriodSphere.Parameters
public import PeriodSphere.Jacobian

@[expose] public section

/-!
# Identification of the complex fibers of the relative coordinate ring
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

namespace System

open MvPolynomial Equations

variable {a n q : ℕ} (P : System a n q) {s : CSpace a} {f g : P.CoverRing →+* ℂ}

theorem values_mem (h : Over s f) : P.system s (P.values f) = 1 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have he : (∑ i, yGen a n i ^ 2) = 1 := (sphere_solution _).mp (generators (sphereRel (SlotRing a) n))
    have hh := congrArg (P.restrictBase f) he
    simp only [map_sum,map_pow,map_one] at hh
    simpa only [system,Fin.cons_zero,Pi.one_apply,Y_values,Function.comp_apply] using hh
  have he : P.zGen j ^ 2 * algebraMap P.OpenRing P.CoverRing (P.den j) = 1 :=
    (diagonal_solution P.den _).mp (generators (Equations.diagonal P.den)) j
  have hh := congrArg f he
  simp only [map_mul,map_pow,map_one] at hh
  change (f (P.zGen j))^2 * P.restrictBase f (P.baseDen j) = 1 at hh
  rw [P.eval_baseDen ((P.restrict_iff _ _).mpr h)] at hh
  simpa only [system,Fin.cons_succ,Pi.one_apply,Y_values,Z_values,Function.comp_apply] using hh

theorem values_unique (hf : Over s f) (hg : Over s g) (h : P.values f = P.values g) : f = g := by
  have hy := congrArg Y h
  have hz := congrArg Z h
  rw [Y_values,Y_values] at hy
  rw [Z_values,Z_values] at hz
  have hb : P.restrictBase f = P.restrictBase g :=
    ring_unique (sphereRel (SlotRing a) n) (((P.restrict_iff _ _).mpr hf).trans ((P.restrict_iff _ _).mpr hg).symm)
      (congrFun hy)
  have ho : P.restrictOpen f = P.restrictOpen g := IsLocalization.ringHom_ext (Submonoid.powers P.productDen) hb
  exact ring_unique (Equations.diagonal P.den) ho (congrFun hz)

theorem exists_point {x : Point n q} (h : P.system s x = 1) :
    ∃ f : P.CoverRing →+* ℂ, Over s f ∧ P.values f = x := by
  obtain ⟨hy,hz⟩ := P.equations h
  obtain ⟨g,hg,hv⟩ := sphere_exists (eval s) hy
  have he : g ∘ yGen a n = Y x := funext hv
  have hd (j) : g (P.baseDen j) = P.denom s (Y x) j := by rw [P.eval_baseDen hg,he]
  have hu : IsUnit (g P.productDen) := by
    rw [productDen,map_prod]
    apply IsUnit.prod_iff.mpr
    intro j _
    rw [hd]
    exact isUnit_iff_ne_zero.mpr (P.nonzero h j).1
  let t : P.OpenRing →+* ℂ := IsLocalization.Away.lift P.productDen hu
  have ht : t.comp (algebraMap (SphereRing a n) P.OpenRing) = g :=
    RingHom.ext (IsLocalization.Away.lift_eq P.productDen hu)
  have hw (j) : Z x j ^ 2 * t (P.den j) = 1 := by
    rw [show t (P.den j) = g (P.baseDen j) from DFunLike.congr_fun ht _,hd]
    exact hz j
  obtain ⟨f,hf,hv'⟩ := extension_exists P.den t hw
  have hbase : P.restrictBase f = g := by rw [restrictBase,restrictOpen,hf,ht]
  refine ⟨f,(P.restrict_iff _ _).mp (hbase.symm ▸ hg),?_⟩
  rw [values,hbase,he,show f ∘ P.zGen = Z x from funext hv',recover]

/-- The points of the affine cover over s are exactly the solutions
used for the singular homology and differential form. -/
theorem complex_points (s : CSpace a) (x : Point n q) :
    P.system s x = 1 ↔ ∃! f : P.CoverRing →+* ℂ, Over s f ∧ P.values f = x := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := P.exists_point h
    exact ⟨f,⟨hf,he⟩,fun g hg => P.values_unique hg.1 hf (hg.2.trans he.symm)⟩
  rintro ⟨f,⟨hf,rfl⟩,_⟩
  exact P.values_mem hf

end System
end SharpPeriods.Sphere
