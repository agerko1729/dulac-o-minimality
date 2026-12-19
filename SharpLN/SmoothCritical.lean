module

public import SharpLN.SmoothResidual
public import SharpLN.SmoothFiniteRange
import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

/-!
# Critical values of linear projections

Suppose a coordinate direction is missing from the projected
tangent space. Hold all other projected coordinates fixed
and decompose the resulting slice. On each subpiece the last
coordinate is locally constant, so its image is finite.
-/

namespace SharpLN.SmoothSA.Patch

open Set Function Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m k d : ℕ} (P : Patch m d) (L : Space m →L[ℝ] Space k) (i : Fin k)
  {a : ℕ → ℕ}

def missing := {x | x ∈ P.source ∧ ¬∃ v ∈ P.plane x, L v = Pi.single i 1}

theorem missing_sa (h : QE) : SA (· ∈ P.missing L i) := by
  have hs : SA (· ∈ P.source) := ⟨d,P.cost⟩
  refine hs.and (SA.not (h.ex ?_))
  exact (P.plane_sa exprs_left exprs_right).and
    (((exprs_linear L).comp exprs_right).eq (fun _ => Expr.const _))

def held (y : Space k) := {x | ∀ j, j ≠ i → L x j = y j}

theorem held_sa (y : Space k) : SA (· ∈ held L i y) :=
  SA.all fun j => (SA.const (j ≠ i)).imp ((exprs_linear L j).eq (Expr.const (y j)))

theorem fixed_linear (f : Space m →L[ℝ] ℝ) (c : ℝ) (h : ∀ y ∈ P.source, f y = c)
    {x v : Space m} (hx : x ∈ P.source) (hv : v ∈ P.plane x) : f v = 0 := by
  have hd := (f.hasFDerivAt (x := x)).sub_const c
  have he := P.annihilates hx hv hd.differentiableAt fun _ hy => sub_eq_zero.mpr (h _ hy)
  rwa [hd.fderiv] at he

theorem missing_on_slice {D : ℕ} {y : Space k} (T : Patch m D)
    (h : T.source ⊆ P.missing L i ∩ held L i y) :
    ((fun x => L x i) '' T.source).Finite := by
  let l (j : Fin k) := (ContinuousLinearMap.proj j).comp L
  refine T.finite_image (f := l i) (fun _ _ => (l i).differentiableAt) (fun x hx v hv => ?_)
  rw [(l i).fderiv]
  change L v i = 0
  have hs : T.source ⊆ P.source := fun _ hy => (h hy).1.1
  have hu := T.plane_mono P hs hx hv
  by_contra he
  apply (h hx).1.2
  refine ⟨_,(P.plane x).smul_mem (L v i)⁻¹ hu,?_⟩
  rw [map_smul]
  funext j
  by_cases hj : j = i
  · subst j
    simpa using inv_mul_cancel₀ he
  · have hz : L v j = 0 := T.fixed_linear (l j) _ (fun _ hy => (h hy).2 j hj) hx hv
    simp [hz,hj]

theorem missing_projection (ha : SmoothCover a) (hq : QE) : interior (L '' P.missing L i) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  let S := P.missing L i ∩ held L i y
  have hs : SA (· ∈ S) := (P.missing_sa L i hq).and (held_sa L i y)
  obtain ⟨D,n,c,hc⟩ := hs.patches ha
  let f := fun x => L x i
  have hh : (f '' S).Finite := by
    rw [hc,image_iUnion]
    exact finite_iUnion fun j => P.missing_on_slice L i (c j) (hc.symm ▸ subset_iUnion _ j)
  let g := fun t => update y i t
  have hg : Continuous g := by
    apply continuous_pi
    intro j
    by_cases hji : j = i
    · simpa [g,hji] using (continuous_id' : Continuous (fun a : ℝ => a))
    · simpa [g,hji] using (continuous_const : Continuous (fun _ : ℝ => y j))
  let U := g ⁻¹' interior (L '' P.missing L i)
  have hU : IsOpen U := isOpen_interior.preimage hg
  have hn : U.Nonempty := ⟨y i,by simpa [U,g] using hy⟩
  obtain ⟨t,ht,ht'⟩ := (hh.countable.dense_compl ℝ).exists_mem_open hU hn
  obtain ⟨x,hx,he⟩ := interior_subset ht'
  exact ht ⟨x,⟨hx,fun j hj => by simp [he,g,hj]⟩,by simp [f,he,g]⟩

theorem regular_projection (ha : SmoothCover a) (hq : QE) :
    ∀ᵇ y, ∀ x ∈ P.source, L x = y → Surjective (L.comp (P.plane x).subtypeL) := by
  have he (i : Fin k) := ((P.missing_sa L i hq).image_exprs hq (exprs_linear L)).residual_avoid ha
    (P.missing_projection L i ha hq)
  filter_upwards [eventually_all.mpr he] with y hy x hx hxy
  have hv (i : Fin k) : ∃ v ∈ P.plane x, L v = Pi.single i 1 := by
    by_contra hn
    exact hy i ⟨x,⟨hx,hn⟩,hxy⟩
  choose v hv hv' using hv
  intro w
  refine ⟨⟨∑ i, w i • v i,Submodule.sum_mem _ fun i _ => (P.plane x).smul_mem _ (hv i)⟩,?_⟩
  change L (∑ i, w i • v i) = _
  simp only [map_sum,map_smul,hv',← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]

end
end SharpLN.SmoothSA.Patch
