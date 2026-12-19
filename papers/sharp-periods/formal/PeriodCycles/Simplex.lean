module

public import PeriodCycles.Forms
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

@[expose] public section

/-!
# Integration in independent simplex coordinates

Omit the barycentric coordinate of the first vertex. The
oriented edges from this vertex give the positive frame.
An extension outside the closed simplex has no effect on
the integral.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Volumes Filter
open scoped Topology

variable {n m d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bary (x : RealSpace n) : RealSpace (n+1) := Fin.cons (1-∑ i, x i) x

def weights (n : ℕ) : Set (RealSpace n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem weights_eq (n : ℕ) :
    weights n = range (fun x : Convexity.StdSimplex ℝ (Fin n) => (x.weights : RealSpace n)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext x
  simp [weights]

def simplex (n : ℕ) : Set (RealSpace n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem bary_mem (x : RealSpace n) : bary x ∈ weights (n+1) ↔ x ∈ simplex n := by
  simp only [weights,simplex,mem_ofPred_eq,bary,Fin.forall_fin_succ,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,sub_add_cancel,true_and,sub_nonneg,and_comm]

theorem bary_tail {x : RealSpace (n+1)} (h : x ∈ weights (n+1)) :
    bary (Fin.tail x) = x := by
  have he := h.2
  rw [Fin.sum_univ_succ] at he
  have hm : 1-∑ i, Fin.tail x i = x 0 := sub_eq_iff_eq_add.mpr he.symm
  rw [bary,hm,Fin.cons_self_tail]

theorem simplex_image (n : ℕ) :
    simplex n = (rows (Fin.succ : Fin n → Fin (n+1))) '' weights (n+1) := by
  ext x
  constructor
  · intro hx
    refine ⟨bary x,(bary_mem x).mpr hx,?_⟩
    ext i
    change bary x i.succ = x i
    simp only [bary,Fin.cons_succ]
  · rintro ⟨y,hy,rfl⟩
    apply (bary_mem (Fin.tail y)).mp
    rwa [bary_tail hy]

theorem compact_simplex (n : ℕ) : IsCompact (simplex n) := by
  rw [simplex_image,weights_eq]
  exact (isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous).image
    (rows _).continuous

theorem convex_simplex (n : ℕ) : Convex ℝ (simplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)).trans
      (by simp [hab])

theorem interior_simplex_ae (n : ℕ) : interior (simplex n) =ᵐ[volume] simplex n :=
  interior_ae_eq_of_null_frontier ((convex_simplex n).addHaar_frontier volume)

def simplexIntegral (g : RealSpace n → RealSpace m) (ω : RealSpace m → Form n m E) :=
  ∫ x in simplex n, density g ω x

theorem density_pullback (g : RealSpace n → RealSpace m) (ω : RealSpace m → Form n m E) (x) :
    density g ω x = (ω (g x)).compContinuousLinearMap (fderiv ℝ g x) (frame n) := rfl

theorem simplex_integrable {g : RealSpace n → RealSpace m} {ω : RealSpace m → Form n m E}
    (hg : Signs (mapGraph (simplex n) g) d) (hc : ContinuousOn g (simplex n))
    (hω : ContinuousOn ω (g '' simplex n)) : IntegrableOn (density g ω) (simplex n) :=
  density_integrable hg (compact_simplex n) hc hω

theorem simplex_congr {g g' : RealSpace n → RealSpace m} {ω ω' : RealSpace m → Form n m E}
    (he : EqOn g g' (simplex n)) (hf : EqOn ω ω' (g '' simplex n)) :
    simplexIntegral g ω = simplexIntegral g' ω' := by
  unfold simplexIntegral
  rw [setIntegral_congr_set (interior_simplex_ae n).symm,
    setIntegral_congr_set (interior_simplex_ae n).symm]
  apply setIntegral_congr_fun isOpen_interior.measurableSet
  intro x hx
  have hx' := interior_subset hx
  have h : g =ᶠ[𝓝 x] g' := Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) he
  rw [density,density,h.fderiv_eq,hf (mem_image_of_mem _ hx'),he hx']

theorem integral_zero_simplex [CompleteSpace E] (f : RealSpace 0 → E) :
    ∫ x in simplex 0, f x = f 0 := by
  have he : simplex 0 = univ := by ext; simp [simplex]
  have hm : (volume : Measure (RealSpace 0)).real univ = 1 := by
    simp [Measure.real,volume_pi,Measure.pi_empty_univ]
  rw [he,setIntegral_univ,integral_unique,hm,one_smul]
  exact congrArg f (Subsingleton.elim _ _)

theorem simplexIntegral_zero [CompleteSpace E] (g : RealSpace 0 → RealSpace m)
    (ω : RealSpace m → Form 0 m E) : simplexIntegral g ω = ω (g 0) 0 := by
  unfold simplexIntegral
  rw [integral_zero_simplex,density,Subsingleton.elim (columns (fderiv ℝ g 0)) 0]


end SharpPeriods.Cycles
