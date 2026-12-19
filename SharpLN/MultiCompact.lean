module

public import SharpLN.MultiLines
public import SharpLN.MultiBranchCount
import all SharpLN.RayPerturbation

@[expose] public section

/-!
# Compact localization for perturbed zeros

Remember the perturbation matrix in the target.
Projection to the matrix is proper on the product
of a compact localization and the matrix space.
-/

namespace SharpLN.Annular.Multiplicity

open Set Filter Function Ray
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {F : V ι → V ι} {K : Set (V ι)}

def joint (F : V ι → V ι) (p : Param ι) : Param ι := (F p.1 + lin p.2 p.1, p.2)

theorem joint_diff {p : Param ι} (hf : ContDiffAt ℂ 1 F p.1) : ContDiffAt ℂ 1 (joint F) p :=
  Ray.lift_diff hf

def raw (u : K × Mat ι) : Param ι := (u.1.val,u.2)

omit [Fintype ι] in
theorem raw_continuous : Continuous (raw (K := K)) :=
  (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

def compactMap (F : V ι → V ι) (K : Set (V ι)) := joint F ∘ raw (K := K)

theorem proper (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℂ 1 F x) :
    IsProperMap (compactMap F K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (compactMap F K) := continuous_iff_continuousAt.mpr fun u =>
    (joint_diff (p := raw u) (hf _ u.1.prop)).continuousAt.comp raw_continuous.continuousAt
  exact isProperMap_of_comp_of_t2 hc continuous_snd isProperMap_snd_of_compactSpace

theorem compact_iff (u : K × Mat ι) (p : Param ι) :
    compactMap F K u = p ↔ u.1.val ∈ roots F K p ∧ u.2 = p.2 := by
  constructor
  · rintro rfl
    exact ⟨⟨u.1.prop,sub_self _⟩,rfl⟩
  · rintro ⟨⟨_,hz⟩,hm⟩
    refine Prod.ext ?_ hm
    change F u.1.val + lin u.2 u.1.val = p.1
    rw [hm]
    exact sub_eq_zero.mp hz

theorem roots_eq (p : Param ι) :
    roots F K p = (fun u : K × Mat ι => u.1.val) '' (compactMap F K ⁻¹' {p}) := by
  ext x
  constructor
  · intro hx
    exact ⟨(⟨x,hx.1⟩,p.2),(compact_iff _ _).mpr ⟨hx,rfl⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ((compact_iff u p).mp hu).1

theorem roots_ncard (p : Param ι) : (roots F K p).ncard = (compactMap F K ⁻¹' {p}).ncard := by
  have hi : InjOn (fun u : K × Mat ι => u.1.val) (compactMap F K ⁻¹' {p}) := by
    intro u hu v hv he
    have h := congrArg Prod.snd (hu.trans hv.symm)
    exact Prod.ext (Subtype.ext he) h
  rw [roots_eq,hi.ncard_image]

theorem roots_inside (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℂ 1 F x) {p : Param ι}
    {U : Set (V ι)} (ho : IsOpen U) (hs : roots F K p ⊆ U) : ∀ᶠ q in 𝓝 p, roots F K q ⊆ U := by
  let W := {u : K × Mat ι | u.1.val ∉ U}
  have hc : IsClosed W := ho.isClosed_compl.preimage (continuous_subtype_val.comp continuous_fst)
  have hn : p ∉ compactMap F K '' W := by
    rintro ⟨t,ht,he⟩
    exact ht (hs ((compact_iff _ _).mp he).1)
  filter_upwards [((proper hK hf).isClosedMap _ hc).isOpen_compl.mem_nhds hn] with q hq x hx
  by_contra h
  exact hq ⟨(⟨x,hx.1⟩,q.2),h,(compact_iff _ _).mpr ⟨hx,rfl⟩⟩

end
end SharpLN.Annular.Multiplicity
