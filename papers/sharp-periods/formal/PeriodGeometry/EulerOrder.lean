module

public import PeriodGeometry.FractionDerivation
public import Mathlib.RingTheory.Filtration

@[expose] public section

/-!
# Testing transverse division by the Euler derivation

On the graded ring for the parameter ideal the Euler
derivation acts by the degree. A differential ideal
vanishing at the center and stable in all but one
direction must therefore be contained in the ideal
of that parameter. Krull intersection supplies exact
division in the original local ring.
-/

noncomputable section

set_option autoImplicit false

open Set IsLocalRing

namespace SharpPeriods.Lattice.RingDerivative

variable {R : Type*} [CommRing R] {n : ℕ}
    (D : Fin n → RingDerivative R) (u : Fin n → R)

def radial : RingDerivative R where
  op :=
    { toFun := fun x => ∑ i, u i * (D i).op x
      map_zero' := by simp
      map_add' := by intros; simp only [map_add,mul_add,Finset.sum_add_distrib] }
  product a b := by
    change (∑ i, u i * (D i).op (a*b)) = (∑ i, u i * (D i).op a) * b + a * (∑ i, u i * (D i).op b)
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(D i).product]; ring

def Transverse : Prop := ∀ i j, (D i).op (u j) = if i = j then 1 else 0

theorem radial_param (h : Transverse D u) (i : Fin n) : (radial D u).op (u i) = u i := by
  change (∑ j, u j * (D j).op (u i)) = _
  simp [h _ _]

def parameters := Ideal.span (range u)

theorem radial_mem (x : R) : (radial D u).op x ∈ parameters u := by
  change (∑ i, u i * (D i).op x) ∈ parameters u
  exact (parameters u).sum_mem fun i _ => (parameters u).mul_mem_right _ (Ideal.subset_span (mem_range_self i))

theorem grade_one (h : Transverse D u) {x : R} (hx : x ∈ parameters u) :
    (radial D u).op x - x ∈ parameters u ^ 2 := by
  let E := radial D u
  let I := parameters u
  change E.op x - x ∈ I^2
  change x ∈ Submodule.span R (range u) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [show E.op (u i) = u i from radial_param D u h i,sub_self]
    exact (I^2).zero_mem
  | zero => simp
  | add x y hx hy ih ih' =>
    rw [map_add,add_sub_add_comm]
    exact (I^2).add_mem ih ih'
  | smul a x hx ih =>
    rw [smul_eq_mul,E.product,add_sub_assoc,← mul_sub]
    apply (I^2).add_mem _ ((I^2).mul_mem_left a ih)
    rw [pow_two]
    exact Ideal.mul_mem_mul (radial_mem D u a) hx

theorem grade (h : Transverse D u) (k : ℕ) {x : R} (hx : x ∈ parameters u ^ k) :
    (radial D u).op x - (k:R)*x ∈ parameters u ^ (k+1) := by
  let I := parameters u
  let E := radial D u
  change E.op x - (k:R)*x ∈ I^(k+1)
  induction k generalizing x with
  | zero => simpa using radial_mem D u x
  | succ k ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have h₁ : (E.op a - (k:R)*a)*b ∈ I^(k+1+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb
      have h₂ : a*(E.op b - b) ∈ I^(k+1+1) := by
        rw [show k+1+1=k+2 by omega,pow_add]
        exact Ideal.mul_mem_mul ha (grade_one D u h hb)
      rw [E.product,Nat.cast_add,Nat.cast_one,
        show E.op a*b + a*E.op b - ((k:R)+1)*(a*b) = (E.op a-(k:R)*a)*b + a*(E.op b-b) by ring]
      exact (I^_).add_mem h₁ h₂
    · intro a b ha hb
      rw [map_add,mul_add,add_sub_add_comm]
      exact (I^_).add_mem ha hb

theorem radial_axis (h : Transverse D u) (j : Fin n) {x : R} (hx : x ∈ Ideal.span {u j}) :
    (radial D u).op x ∈ Ideal.span {u j} := by
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [product,radial_param D u h,← mul_add,Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

theorem axis_approx (h : Transverse D u) (hn : ∀ k : ℕ, k ≠ 0 → IsUnit (k : R))
    (j : Fin n) (H : Ideal R) (hm : H ≤ parameters u)
    (hs : ∀ i ≠ j, MapsTo (D i).op H H) (k : ℕ) :
    H ≤ Ideal.span {u j} ⊔ parameters u ^ (k+1) := by
  let I := parameters u
  let J := Ideal.span {u j}
  let E := radial D u
  induction k with
  | zero => simpa using (hm.trans (le_sup_right : I ≤ J ⊔ I))
  | succ k ih =>
    intro x hx
    let M := J ⊔ I^(k+1+1)
    have hJ : J ≤ M := le_sup_left
    have hI : I^(k+1+1) ≤ M := le_sup_right
    have h₁ : E.op x ∈ M := by
      change (∑ i, u i * (D i).op x) ∈ M
      apply M.sum_mem
      intro i _
      by_cases he : i = j
      · subst i; exact hJ (J.mul_mem_right _ (Ideal.subset_span (mem_singleton _)))
      obtain ⟨y,hy,z,hz,h'⟩ := Submodule.mem_sup.mp (ih (hs i he hx))
      rw [← h',mul_add]
      refine M.add_mem (hJ (J.mul_mem_left _ hy)) (hI ?_)
      rw [pow_succ']
      exact Ideal.mul_mem_mul (Ideal.subset_span (mem_range_self _)) hz
    have h₂ : E.op x - ((k+1:ℕ):R)*x ∈ M := by
      obtain ⟨y,hy,z,hz,h'⟩ := Submodule.mem_sup.mp (ih hx)
      rw [← h',map_add,mul_add,add_sub_add_comm]
      exact M.add_mem (hJ (J.sub_mem (radial_axis D u h j hy) (J.mul_mem_left _ hy)))
        (hI (grade D u h (k+1) hz))
    have hk := M.sub_mem h₁ h₂
    rw [sub_sub_cancel] at hk
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp (hn (k+1) (by omega))
    have hv := M.mul_mem_left a hk
    rwa [← mul_assoc,mul_comm a,ha,one_mul] at hv

variable [IsNoetherianRing R] [IsLocalRing R]

theorem axis_division (h : Transverse D u) (hn : ∀ k : ℕ, k ≠ 0 → IsUnit (k : R))
    (hu : parameters u ≠ ⊤) (j : Fin n) (H : Ideal R) (hm : H ≤ parameters u)
    (hs : ∀ i ≠ j, MapsTo (D i).op H H) :
    H ≤ Ideal.span {u j} := by
  let I := parameters u
  let J := Ideal.span {u j}
  let f := Ideal.Quotient.mk J
  intro x hx
  have hh : f x ∈ (⨅ k : ℕ, I^k • (⊤ : Submodule R (R ⧸ J))) := by
    rw [Submodule.mem_iInf]
    intro k
    cases k with
    | zero => rw [pow_zero,one_smul]; trivial
    | succ k =>
      obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (axis_approx D u h hn j H hm hs k hx)
      rw [← he,map_add,show f y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy,zero_add]
      have hv : z • (1 : R ⧸ J) ∈ I^(k+1) • (⊤ : Submodule R (R ⧸ J)) := Submodule.smul_mem_smul hz trivial
      rwa [Algebra.smul_def,mul_one] at hv
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I hu,Submodule.mem_bot] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp hh

end SharpPeriods.Lattice.RingDerivative