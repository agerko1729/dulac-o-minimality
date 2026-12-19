module

public import PeriodGeometry.LogarithmicCover

@[expose] public section

/-!
# Rational residues in a projective logarithmic extension

On a boundary component a product of rational linear
factors annihilates its residue. On pairwise intersections
the residues commute. These are congruences in the sheet's
coordinate ring and persist under pullback.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice

variable {K L : Type*} [Field K] [Field L] {n m r : ℕ}

def factors (γ : ℂ →+* K) (A : Matrix (Fin r) (Fin r) K) : List ℚ → Matrix (Fin r) (Fin r) K
  | [] => 1
  | t::q => (A - γ (t : ℂ) • 1) * factors γ A q

theorem map_factors (γ : ℂ →+* K) (f : K →+* L) (A : Matrix (Fin r) (Fin r) K) (q : List ℚ) :
    (factors γ A q).map f = factors (f.comp γ) (A.map f) q := by
  induction q with
  | nil => exact Matrix.map_one _ (map_zero f) (map_one f)
  | cons t q ih =>
    simp only [factors,Matrix.map_mul,ih]
    congr 1
    ext i j
    simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      smul_eq_mul,map_sub,map_mul,RingHom.comp_apply]
    split <;> simp

namespace Sheet

variable {D : Calculus K (Fin n)} {A : Fin n → Matrix (Fin r) (Fin r) K} {S : Subring K}
    (F : Sheet D A S) (γ : ℂ →+* K)

structure Residues : Prop where
  spectrum : ∀ i, ∃ q : List ℚ, ∀ a b, (factors γ (F.coefficient i) q) a b / F.param i ∈ S
  commute : ∀ i j a b, ∃ x ∈ S, ∃ y ∈ S, (F.coefficient i * F.coefficient j) a b -
    (F.coefficient j * F.coefficient i) a b = F.param i * x + F.param j * y

variable {E : Calculus L (Fin m)} {B : Fin m → Matrix (Fin r) (Fin r) L}
    {f : K →+* L} (H : PullAction D A E B f) {T : Subring L}

theorem residues_pull (hr : F.Residues γ) (h : S ≤ T.comap f) :
    (F.pull H h).Residues (f.comp γ) := by
  constructor
  · intro i
    change Fin F.count at i
    obtain ⟨q,hq⟩ := hr.spectrum i
    refine ⟨q,fun a b => ?_⟩
    change Fin F.size at a b
    change (factors (f.comp γ) ((F.coefficient i).map f) q) a b / f (F.param i) ∈ T
    rw [← map_factors,Matrix.map_apply,← map_div₀]
    exact h (hq _ _)
  · intro i j a b
    change Fin F.count at i j
    change Fin F.size at a b
    obtain ⟨x,hx,y,hy,he⟩ := hr.commute i j a b
    refine ⟨f x,h hx,f y,h hy,?_⟩
    change ((F.coefficient i).map f * (F.coefficient j).map f) a b -
      ((F.coefficient j).map f * (F.coefficient i).map f) a b = f (F.param i)*f x + f (F.param j)*f y
    rw [← Matrix.map_mul,← Matrix.map_mul,Matrix.map_apply,Matrix.map_apply,← map_sub,he,map_add,map_mul,map_mul]

end Sheet

namespace ProjectiveExtension

variable {D : Calculus K (Fin n)} {A : Fin n → Matrix (Fin r) (Fin r) K}
    {γ : ℂ →+* K} (Y : ProjectiveExtension γ D A)

def Residues : Prop := ∀ i hi j hj, (Y.frame i hi j hj).Residues γ

variable {R : Type*} [CommRing R] [Algebra R L] [IsDomain R] [IsFractionRing R L] [IsDiscreteValuationRing R]
    {E : Calculus L (Fin m)} {B : Fin m → Matrix (Fin r) (Fin r) L}
    {f : K →+* L} (H : PullAction D A E B f)

include H in
theorem centered (hr : Y.Residues) (hc : ∀ z, InRing R (f (γ z))) :
    ∃ Z : Sheet E B (algebraMap R L).range, Z.Residues (f.comp γ) := by
  obtain ⟨i,hi,j,hj,h⟩ := Y.cover.center f hc
  exact ⟨(Y.frame i hi j hj).pull H h,(Y.frame i hi j hj).residues_pull γ H (hr ..) h⟩

end ProjectiveExtension

end SharpPeriods.Lattice

end

/-!
## Rational spectra of sums of commuting residues
-/

noncomputable section

set_option autoImplicit false

open Set Matrix Module SharpPeriods.Lattice SharpPeriods.Boxes

namespace SharpPeriods.Exponential

variable {n r : ℕ}

def RationalSpectrum (A : Mat r) : Prop := ∀ b, (endo A).HasEigenvalue b → ∃ q : ℚ, (q : ℂ) = b

theorem rational_of_factors {A : Mat r} {q : List ℚ} (h : factors (RingHom.id ℂ) A q = 0) :
    RationalSpectrum A := by
  intro b hb
  obtain ⟨v,hv,h0⟩ := hb.exists_hasEigenvector
  have he : A *ᵥ v = b • v := End.mem_eigenspace_iff.mp hv
  by_contra! hn
  have h' (s : List ℚ) : ∃ c : ℂ, c ≠ 0 ∧ factors (RingHom.id ℂ) A s *ᵥ v = c • v := by
    induction s with
    | nil => exact ⟨1,one_ne_zero,by simp [factors]⟩
    | cons x s ih =>
      obtain ⟨c,hc,hh⟩ := ih
      refine ⟨c*(b-x),mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm (hn _))),?_⟩
      rw [factors,← mulVec_mulVec,hh,mulVec_smul,sub_mulVec,smul_mulVec,one_mulVec,he,← sub_smul,← mul_smul]
      rfl
  obtain ⟨c,hc,he'⟩ := h' q
  rw [h,zero_mulVec] at he'
  exact smul_ne_zero hc h0 he'.symm

theorem eigenvalue_diagonal {X : Mat r} (h : X.IsUpperTriangular) {a : ℂ} (ha : (endo X).HasEigenvalue a) :
    ∃ i : Fin r, X i i = a := by
  let Y := X - a • (1 : Mat r)
  have hy : Y.IsUpperTriangular := by
    intro j k hj
    have hne : j ≠ k := ne_of_gt hj
    simp only [Y,Matrix.sub_apply,h hj,Matrix.smul_apply,one_apply_ne hne,smul_zero,sub_self]
  obtain ⟨v,hv,h0⟩ := ha.exists_hasEigenvector
  have hv' : X *ᵥ v = a • v := End.mem_eigenspace_iff.mp hv
  have ht : Y *ᵥ v = 0 := by rw [show Y = X-a • 1 from rfl,sub_mulVec,smul_mulVec,one_mulVec,hv',sub_self]
  have he : Y.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,h0,ht⟩
  rw [det_of_isUpperTriangular hy,Finset.prod_eq_zero_iff] at he
  obtain ⟨i,_,hi⟩ := he
  exact ⟨i,by simpa [Y,sub_eq_zero] using hi⟩

theorem RationalSpectrum.sum (M : Fin n → Mat r) (w : Fin n → ℕ)
    (hc : ∀ i j, w i ≠ 0 → w j ≠ 0 → M i * M j = M j * M i)
    (hr : ∀ i, w i ≠ 0 → RationalSpectrum (M i)) :
    RationalSpectrum (∑ i, (w i : ℂ) • M i) := by
  let X := fun i => if w i = 0 then 0 else M i
  have hh : Commuting X := by
    intro i j
    by_cases h : w i = 0
    · rw [show X i = 0 from ite_eq_left h]; exact Commute.zero_left _
    by_cases h' : w j = 0
    · rw [show X j = 0 from ite_eq_left h']; exact Commute.zero_right _
    rw [show X i = M i from ite_eq_right h,show X j = M j from ite_eq_right h']
    exact hc i j h h'
  obtain ⟨U,hU⟩ := triangularize X hh
  let S := ∑ i, (w i : ℂ) • M i
  have he : conjugate U S = ∑ i, (w i : ℂ) • conjugate U (X i) := by
    unfold conjugate S
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : w i = 0
    · simp [h]
    · rw [show X i = M i from ite_eq_right h,Matrix.mul_smul,Matrix.smul_mul]
  have ht : (conjugate U S).IsUpperTriangular := by
    intro a b h
    rw [he,Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [Matrix.smul_apply,hU i h,smul_zero]
  intro a ha
  have hv : (endo (conjugate U S)).HasEigenvalue a := by
    apply conjugate.spectrum U⁻¹
    rw [← conjugate.compose,mul_inv_cancel]
    rw [show conjugate 1 S = S by simp [conjugate]]
    exact ha
  obtain ⟨j,hj⟩ := eigenvalue_diagonal ht hv
  have hi (i) : ∃ t : ℚ, (t : ℂ) = (w i : ℂ) * conjugate U (X i) j j := by
    by_cases h : w i = 0
    · exact ⟨0,by simp [h]⟩
    have ho := conjugate.spectrum U _ (diagonal_eigenvalue (hU i) j)
    have hr' : RationalSpectrum (X i) := by rw [show X i = M i from ite_eq_right h]; exact hr i h
    obtain ⟨t,ht⟩ := hr' _ ho
    exact ⟨(w i : ℚ)*t,by rw [Rat.cast_mul,Rat.cast_natCast,ht]⟩
  choose t ht using hi
  refine ⟨∑ i, t i,?_⟩
  rw [← hj,he,Matrix.sum_apply,Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => ht i

end SharpPeriods.Exponential