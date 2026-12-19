module

public import PeriodGeometry.Saturation
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section

/-!
# Local lattice saturation

Reduction of a finite free module is computed in a basis.
A determinant argument lifts generation from the residue
space. Combining this with simultaneous stabilization
gives the rank-minus-one bound over a local ring.
-/

noncomputable section

set_option autoImplicit false

open Set Module IsLocalRing Matrix

namespace SharpPeriods.Lattice

variable {R E ι : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup E] [Module R E]
  {n : ℕ} (b : Basis (Fin n) R E)

def reduce : E →ₛₗ[residue R] (Fin n → ResidueField R) where
  toFun x i := residue R (b.equivFun x i)
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp [smul_eq_mul]

theorem reduce_surj : Function.Surjective (reduce b) := by
  intro y
  choose x hx using fun i => residue_surjective (R := R) (y i)
  refine ⟨b.equivFun.symm x,?_⟩
  funext i
  change residue R (b.equivFun (b.equivFun.symm x) i) = _
  rw [LinearEquiv.apply_symm_apply,hx]

theorem lift_top {M : Submodule R E} (hm : M.map (reduce b) = ⊤) : M = ⊤ := by
  classical
  have h (j : Fin n) : ∃ x ∈ M, reduce b x = (1 : Matrix (Fin n) (Fin n) (ResidueField R)).col j := by
    change _ ∈ M.map (reduce b)
    rw [hm]
    exact Submodule.mem_top
  choose v hv he using h
  let A : Matrix (Fin n) (Fin n) R := fun i j => b.equivFun (v j) i
  have hA : (residue R).mapMatrix A = 1 := by
    ext i j
    exact congrFun (he j) i
  have hu : IsUnit A.det := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det,hA,det_one]
    exact one_ne_zero
  refine top_unique fun x _ => ?_
  let y := A⁻¹ *ᵥ b.equivFun x
  have hx : A *ᵥ y = b.equivFun x := by
    rw [show y = A⁻¹ *ᵥ b.equivFun x from rfl,mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  have hh : ∑ j, y j • v j = x := by
    apply b.equivFun.injective
    rw [← hx,map_sum]
    funext i
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,A,mul_comm]
  rw [← hh]
  exact M.sum_mem (fun j _ => M.smul_mem _ (hv j))

namespace Operators

variable (D : Operators R E ι)

def Local : Prop := ∀ i, MapsTo (D.δ i) (maximalIdeal R) (maximalIdeal R)

theorem local_kernel (hD : D.Local) : D.Stable (LinearMap.ker (reduce b)) := by
  intro i x hx
  have h (j : Fin n) : residue R (b.repr x j) = 0 := by
    rw [← Basis.equivFun_apply]
    exact congrFun hx j
  have hd (j : Fin n) : residue R (D.δ i (b.repr x j)) = 0 :=
    (residue_eq_zero_iff _).mpr (hD i ((residue_eq_zero_iff _).mp (h j)))
  change reduce b (D.op i x) = 0
  rw [← b.sum_repr x,map_sum,map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [D.leibniz,map_add,map_smulₛₗ,map_smulₛₗ,h,hd,zero_smul,zero_smul,add_zero]

theorem local_generation (hD : D.Local) {S : Set E} (hg : D.generated S = ⊤)
    (b : Basis (Fin n) R E) : D.layer S (n-1) = ⊤ := by
  have ht : (D.generated S).map (reduce b) = ⊤ := by
    rw [hg,Submodule.map_top,LinearMap.range_eq_top]
    exact reduce_surj b
  apply lift_top b
  simpa using D.short_reduction S (reduce b) (D.local_kernel b hD) ht

end Operators

end SharpPeriods.Lattice

end

/-!
## Covariant derivatives inside a finite common lattice

The smallest stable module lies in the given common lattice.
Over a local principal ideal domain it is finite free. Its
rank is bounded by the dimension of the rational row space.
No basis of the common lattice is needed as input.
-/

noncomputable section

set_option autoImplicit false

open Set Module IsLocalRing

namespace SharpPeriods.Lattice.Operators

variable {R E ι : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  (D : Operators R E ι) {M : Submodule R E}

def restrict (h : D.Stable M) : Operators R M ι where
  op i :=
    { toFun := fun x => ⟨D.op i x.val,h i x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  δ := D.δ
  leibniz i a x := Subtype.ext (D.leibniz i a x.val)

theorem word_restrict (h : D.Stable M) (w : List ι) (x : M) :
    ((D.restrict h).word w x).val = D.word w x.val := by
  induction w with
  | nil => rfl
  | cons i w ih => exact congrArg (D.op i) ih

theorem layer_restrict (h : D.Stable M) (S : Set E) (t : ℕ) :
    (D.restrict h).layer (M.subtype ⁻¹' S) t ≤ (D.layer S t).comap M.subtype := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,w,hw,rfl⟩
  change ((D.restrict h).word w x).val ∈ D.layer S t
  rw [word_restrict]
  exact Submodule.subset_span ⟨x.val,hx,w,hw,rfl⟩

theorem generated_restrict (S : Set E) :
    (D.restrict (D.stable_generated S)).generated ((D.generated S).subtype ⁻¹' S) = ⊤ := by
  let M := D.generated S
  let D' := D.restrict (D.stable_generated S)
  let W := D'.generated (M.subtype ⁻¹' S)
  have hs : S ⊆ M := fun _ hx => D.layer_le S 0 (D.start S 0 hx)
  have h : M ≤ W.map M.subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,w,rfl⟩
    let y : M := ⟨x,hs hx⟩
    exact ⟨D'.word w y,Submodule.subset_span ⟨y,hx,w,rfl⟩,D.word_restrict _ w y⟩
  refine top_unique fun x _ => ?_
  obtain ⟨y,hy,he⟩ := h x.property
  rwa [Subtype.ext he] at hy

theorem layer_eq_of_free [IsLocalRing R] {S : Set E} (hd : D.Local) {n r : ℕ} (hn : n ≤ r)
    (b : Basis (Fin n) R (D.generated S)) : D.layer S (r-1) = D.generated S := by
  let M := D.generated S
  let D' := D.restrict (D.stable_generated S)
  have hg := D'.local_generation hd (D.generated_restrict S) b
  refine le_antisymm (D.layer_le S _) (?_ : M ≤ _)
  have he := D.layer_restrict (D.stable_generated S) S (n-1)
  change D'.layer _ _ ≤ _ at he
  rw [hg] at he
  exact (Submodule.comap_subtype_eq_top.mp (top_unique he)).trans (D.layer_mono S (Nat.sub_le_sub_right hn _))

section Rational

variable {O K : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [IsPrincipalIdealRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}

omit [IsDomain O] [IsLocalRing O] [IsPrincipalIdealRing O] in
theorem rank_bound {M : Submodule O (Fin r → K)} {n : ℕ} (b : Basis (Fin n) O M) : n ≤ r := by
  have h : LinearIndependent O (M.subtype ∘ b) := b.linearIndependent.map' M.subtype M.ker_subtype
  have hk : LinearIndependent K (M.subtype ∘ b) := h.localization K (nonZeroDivisors O)
  simpa using hk.fintype_card_le_finrank

/-- Applies in particular at a height-one discrete valuation
ring. Only containment of the starting rows and stability
of some finite module are required. -/
theorem stable_lattice (D : Operators O (Fin r → K) ι) (S : Set (Fin r → K)) (hD : D.Local)
    {N : Submodule O (Fin r → K)} (hN : N.FG) (hsub : S ⊆ N) (hstable : D.Stable N) :
    D.layer S (r-1) = D.generated S ∧ D.Stable (D.layer S (r-1)) := by
  let M := D.generated S
  have hg : M.FG := hN.of_le (D.minimal S hsub hstable)
  have : Module.Finite O M := Module.Finite.of_fg hg
  let b := Module.finBasis O M
  have h := D.layer_eq_of_free hD (rank_bound b) b
  exact ⟨h,by rw [h]; exact D.stable_generated S⟩

end Rational

end SharpPeriods.Lattice.Operators