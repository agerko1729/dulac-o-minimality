module

public import PeriodCycles.Stars
public import PeriodCycles.Subdivision

@[expose] public section

/-!
# Full and open subcomplexes

Containment of supports expresses the incidence
relation between faces. A closed union of open
faces is a geometric simplicial complex.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {V : Type} [Fintype V] {K : Set (Vector V)} {x y : Vector V}

def Saturated (S : Set (Vector V)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ std V, support y = support x → y ∈ S

def faces (S : Set (Vector V)) : Set (Face V) := {F | ∃ x ∈ S, support x = F.val}

theorem std_nonzero (hx : x ∈ std V) : x ≠ 0 := by rintro rfl; simpa using hx.2

theorem Saturated.faces_eq (h : Saturated K) (hk : K ⊆ std V) : unionFaces (faces K) = K := by
  ext x
  constructor
  · rintro ⟨hx,_,⟨y,hy,he⟩,hf⟩
    exact h y hy x hx (hf.trans he.symm)
  · intro hx
    let F : Face V := ⟨support x,support_nonempty (std_nonzero (hk hx))⟩
    exact ⟨hk hx,F,⟨x,hx,rfl⟩,rfl⟩

theorem saturated_downward (h : Downward K) : Saturated K :=
  fun x hx y hy he => h x hx y hy he.subset

theorem support_transfer (h : support y ⊆ support x) {i : V} (hi : y i ≠ 0) : x i ≠ 0 :=
  (mem_support i).mp (h ((mem_support i).mpr hi))

theorem support_same (h : support x = support y) (i : V) : x i ≠ 0 ↔ y i ≠ 0 :=
  ⟨support_transfer h.subset,support_transfer h.symm.subset⟩

theorem support_of_std (hx : x ∈ std V) (hy : y ∈ std V) (h : support y ⊆ support x) :
    y ∈ closure {z ∈ std V | support z = support x} := by
  let f (t : ℝ) := (1-t) • y + t • x
  have hf : Continuous f := by fun_prop
  have he : MapsTo f (Ioc 0 1) {z ∈ std V | support z = support x} := by
    intro t ht
    refine ⟨mix_mem ⟨t,ht.1.le,ht.2⟩ hy hx,?_⟩
    ext i
    simp only [mem_support,f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hi : x i = 0
    · have hj : y i = 0 := by_contra (fun hj => support_transfer h hj hi)
      simp [hi,hj]
    · have hp := mul_pos ht.1 (lt_of_le_of_ne' (hx.1 i) hi)
      have hn := mul_nonneg (sub_nonneg.mpr ht.2) (hy.1 i)
      exact iff_of_true (add_pos_of_nonneg_of_pos hn hp).ne' hi
  have hz : (0 : ℝ) ∈ closure (Ioc 0 1) := by rw [closure_Ioc zero_ne_one]; simp
  simpa only [f,sub_zero,one_smul,zero_smul,add_zero] using he.closure hf hz

theorem Saturated.downward (h : Saturated K) (hs : K ⊆ std V) (hc : IsClosed K) : Downward K := by
  intro x hx y hy he
  exact closure_minimal (fun z hz => h x hx z hz.1 hz.2) hc (support_of_std (hs hx) hy he)

theorem compact_downward (h : Downward K) (hs : K ⊆ std V) : IsCompact K := by
  let A (F : faces K) : Set (Vector V) := std V ∩ ⋂ i ∉ F.val.val, {x | x i = 0}
  have hc (F : faces K) : IsCompact (A F) :=
    (compact_std _).inter_right (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)
  have he : K = ⋃ F, A F := by
    ext z
    simp only [mem_iUnion,A,mem_inter_iff,mem_iInter,mem_ofPred_eq]
    constructor
    · intro hz
      let F : Face V := ⟨support z,support_nonempty (std_nonzero (hs hz))⟩
      exact ⟨⟨F,z,hz,rfl⟩,hs hz,fun i hi => by_contra (fun h' => hi ((mem_support _).mpr h'))⟩
    · rintro ⟨F,hz,hm⟩
      obtain ⟨x,hx,hh⟩ := F.2
      exact h x hx z hz (fun i hi => hh.symm ▸ by_contra (fun hn => (mem_support _).mp hi (hm i hn)))
  rw [he]
  exact isCompact_iUnion hc

theorem center_support (F : Face V) : support (center F) = F.val := by
  ext i
  by_cases h : i ∈ F.val <;> simp [Cycles.Transport.Flags.center,h,(card_pos F).ne']

theorem centers (h : Downward K) (F : Face V) (hF : F ∈ faces K) : center F ∈ K := by
  obtain ⟨x,hx,he⟩ := hF
  exact h x hx _ (center_std F) ((center_support F).trans he.symm).subset

theorem core_inside_eq (h : Downward K) : core (faces K) = inside (faces K) := by
  refine Subset.antisymm (core_subset _) ?_
  rintro x ⟨hx,ho,F,hF,hm⟩
  refine ⟨hx,ho,fun i hi => ?_⟩
  have he : support (center i) ⊆ support (center F) := by
    rw [center_support,center_support]
    exact hm.2 i hi
  exact ⟨center i,h _ (centers h F hF) _ (center_std i) he,center_support i⟩

def subdivide (h : Downward K) (hs : K ⊆ std V) : ↥(core (faces K)) ≃ₜ K :=
  ((Homeomorph.setCongr (core_inside_eq h)).trans (onFaces (faces K))).trans
    (Homeomorph.setCongr ((saturated_downward h).faces_eq hs))

theorem subdivide_val (h : Downward K) (hs : K ⊆ std V) (z : core (faces K)) :
    ((subdivide h hs) z).val = blend z.val := rfl


end SharpPeriods.Triangulating
