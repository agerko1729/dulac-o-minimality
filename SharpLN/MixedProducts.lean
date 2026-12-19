module

public import SharpLN.MonomialPullbacks
public import SharpLN.FrameComposition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Unchanged ordinary coordinates of a monomial substitution

The ordinary parameter discs stay ordinary. In particular
a zero in one of these discs is allowed.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Mixed

noncomputable section

open Annular MonomialChart MvPolynomial SharpLN.Polynomial

variable {ι κ : Type*} {a : ℕ}

abbrev Vars (a : ℕ) (ι : Type*) := Fin a ⊕ ι

def ordinary (z : Vars a ι → ℂ) : Fin a → ℂ := z ∘ Sum.inl

def tail (z : Vars a ι → ℂ) : ι → ℂ := z ∘ Sum.inr

def join (x : Fin a → ℂ) (y : ι → ℂ) : Vars a ι → ℂ := Sum.elim x y

@[simp] theorem ordinary_join (x : Fin a → ℂ) (y : ι → ℂ) : ordinary (join x y) = x := rfl
@[simp] theorem tail_join (x : Fin a → ℂ) (y : ι → ℂ) : tail (join x y) = y := rfl
@[simp] theorem join_eq (z : Vars a ι → ℂ) : join (ordinary z) (tail z) = z := by
  funext i; cases i <;> rfl

def product (a : ℕ) (A : Product ι) : Product (Vars a ι) where
  euler := A.euler.map Function.Embedding.inr
  inner := Sum.elim (fun _ => 0) A.inner
  nonneg i hi := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact A.nonneg j hj
  le_one i hi := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact A.le_one j hj

@[simp] theorem mem_inl (A : Product ι) (i : Fin a) : Sum.inl i ∉ (product a A).euler := by
  simp [product]

@[simp] theorem mem_inr (A : Product ι) (i : ι) :
    Sum.inr i ∈ (product a A).euler ↔ i ∈ A.euler := by simp [product]

theorem mem_P (A : Product ι) (l : ℝ) (z : Vars a ι → ℂ) :
    z ∈ (product a A).P l ↔ (∀ i, ‖ordinary z i‖ < l) ∧ tail z ∈ A.P l := by
  constructor
  · intro hz
    exact ⟨fun i => hz.1 (.inl i), fun i => hz.1 (.inr i),
      fun i hi => hz.2 (.inr i) ((mem_inr _ i).mpr hi)⟩
  · rintro ⟨ho, ht, he⟩
    refine ⟨fun i => by cases i with | inl j => exact ho j | inr j => exact ht j, ?_⟩
    rintro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact he j hj

theorem mem_K (A : Product ι) (l : ℝ) (z : Vars a ι → ℂ) :
    z ∈ (product a A).K l ↔ (∀ i, ‖ordinary z i‖ ≤ l) ∧ tail z ∈ A.K l := by
  constructor
  · intro hz
    exact ⟨fun i => hz.1 (.inl i), fun i => hz.1 (.inr i),
      fun i hi => hz.2 (.inr i) ((mem_inr _ i).mpr hi)⟩
  · rintro ⟨ho, ht, he⟩
    refine ⟨fun i => by cases i with | inl j => exact ho j | inr j => exact ht j, ?_⟩
    rintro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact he j hj

variable [Fintype ι] (T : MonomialChart ι)

def apply (z : Vars a ι → ℂ) := join (ordinary z) (T.map (tail z))

def proj (a : ℕ) (ι : Type*) : (Vars a ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inr j)

theorem derivative {z : Vars a ι → ℂ} (hz : ∀ j, tail z j ≠ 0) :
    ∃ L : (Vars a ι → ℂ) →L[ℂ] (Vars a ι → ℂ), HasFDerivAt (apply T) L z ∧
      ∀ v, L v = join (ordinary v) (fderiv ℂ T.map (tail z) (tail v)) := by
  let R := fderiv ℂ T.map (tail z)
  let L : (Vars a ι → ℂ) →L[ℂ] (Vars a ι → ℂ) :=
    ContinuousLinearMap.pi (Sum.elim (fun i => ContinuousLinearMap.proj (.inl i))
      (fun j => (ContinuousLinearMap.proj j).comp (R.comp (proj a ι))))
  refine ⟨L, ?_, fun v => funext fun i => by cases i <;> rfl⟩
  apply hasFDerivAt_pi.mpr
  rintro (i | j)
  · exact (ContinuousLinearMap.proj (.inl i) : (Vars a ι → ℂ) →L[ℂ] ℂ).hasFDerivAt
  · have H := (T.analytic hz).differentiableAt.hasFDerivAt.comp z (proj a ι).hasFDerivAt
    exact (ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp z H

theorem regular (ht : Function.Injective T.affine) {z : Vars a ι → ℂ} (hz : ∀ j, tail z j ≠ 0) :
    Function.Bijective (fderiv ℂ (apply T) z) := by
  obtain ⟨L, hL, he⟩ := derivative T hz
  rw [hL.fderiv]
  have hi : Function.Injective L.toLinearMap := by
    intro x y h
    change L x = L y at h
    rw [he, he] at h
    have ho : ordinary x = ordinary y := by simpa only [ordinary_join] using congrArg ordinary h
    have hu : tail x = tail y := (T.bijective ht hz).1 (congrArg tail h)
    rw [← join_eq x, ho, hu, join_eq]
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

variable [DecidableEq ι] {A : Product ι} {l : ℝ} {B : ℕ}

omit [Fintype ι] in
@[simp] theorem tail_update_left (z : Vars a ι → ℂ) (i : Fin a) (t : ℂ) :
    tail (Function.update z (.inl i) t) = tail z := by
  funext j; simp [tail]

omit [Fintype ι] in
@[simp] theorem tail_update_right (z : Vars a ι → ℂ) (i : ι) (t : ℂ) :
    tail (Function.update z (.inr i) t) = Function.update (tail z) i t := by
  funext j; by_cases h : j = i <;> simp [tail, h]

def coeff : Vars a ι → Vars a ι → ℂ
  | .inl i, .inl j => if i = j then 1 else 0
  | .inr i, .inr j => T.exponent j i
  | _, _ => 0

def weight (z : Vars a ι → ℂ) : Vars a ι → ℂ
  | .inl _ => 1
  | .inr i => z (.inr i)

omit [DecidableEq ι] in
theorem coeff_norm (h : T.Budget A l B) (i j : Vars a ι) : ‖coeff T i j‖ ≤ B := by
  cases i <;> cases j
  · simp only [coeff]
    split
    · simpa using (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ B by have := h.size; omega)
    · simp
  · simp [coeff]
  · simp [coeff]
  · exact h.norm _ _

theorem frame_eq (h : T.Budget A l B) {z : Vars a ι → ℂ} (hz : z ∈ (product a A).P l)
    (i j : Vars a ι) : (product a A).D i (fun y => apply T y j) z =
      coeff T i j * weight (apply T z) j := by
  have ht := ((mem_P _ _ z).mp hz).2
  have hn (k) := Product.nonzero ht (h.euler k)
  rcases i with i | i <;> rcases j with j | j
  · by_cases hij : i = j
    · subst j; simp [Product.D, apply, join, ordinary, weight, coeff]
    · simp [Product.D, apply, join, ordinary, weight, coeff, hij, Ne.symm hij]
  · simp [Product.D, apply, join, coeff]
  · simp [Product.D, apply, join, ordinary, coeff]
  · simp only [Product.D, apply, join, Sum.elim_inr, mem_inr, weight, coeff, tail_update_right]
    exact T.euler hn (h.euler i) j

def rule (i j : Vars a ι) : Poly (Vars a ι) (Fintype.card (Vars a ι)) :=
  C (coeff T i j) * match j with
    | .inl _ => 1
    | .inr _ => X (.inr (numbering _ j))

/-- Store the complete substitution, including the free
ordinary coordinates and the new vertical entry. -/
def chain (h : T.Budget A l B) (hd : a + Fintype.card ι ≤ B) (hl : l ≤ B) :
    Chain (product a A) l (Fintype.card (Vars a ι)) B where
  format_ge := h.size
  dim_le := by simpa using hd
  length_le := by simpa using hd
  enlarged := h.enlarged
  gap_le := h.gap
  val z q := apply T z ((numbering _).symm q)
  rule i q := rule T i ((numbering _).symm q)
  holomorphic z hz := by
    obtain ⟨L, hL, _⟩ := derivative T (fun i => Product.nonzero ((mem_P _ _ z).mp hz).2 (h.euler i))
    exact differentiableAt_pi.mpr fun q => differentiableAt_pi.mp hL.differentiableAt _
  bounded z hz q := by
    have ht := (mem_P _ _ z).mp hz
    cases (numbering (Vars a ι)).symm q with
    | inl i => exact (ht.1 i).le.trans hl
    | inr i => exact h.image _ ht.2 i
  degree_le i q := by
    cases (numbering (Vars a ι)).symm q with
    | inl j => simp [rule]
    | inr j => exact (totalDegree_mul _ _).trans (by simp; have := h.size; omega)
  norm_le i q := by
    cases (numbering (Vars a ι)).symm q with
    | inl j => simpa [rule] using coeff_norm T h i (.inl j)
    | inr j => exact (norm₁_mul_le _ _).trans (by simpa using coeff_norm T h i (.inr j))
  ode z hz i q := by
    rw [frame_eq T h hz]
    cases (numbering (Vars a ι)).symm q <;> simp [onGraph, rule, weight]

def chart (h : T.Budget A l B) (hd : a + Fintype.card ι ≤ B) (hl : l ≤ B)
    (f : κ → Vars a ι) {S : Set (κ → ℂ)} {v : (κ → ℂ) → κ → ℂ}
    (hs : ∀ z ∈ (product a A).P l, (apply T z ∘ f) ∈ S)
    (hv : ∀ z ∈ (product a A).P l, ∀ j, v (apply T z ∘ f) j = weight (apply T z) (f j)) :
    FrameChart (product a A) l S v (Fintype.card (Vars a ι)) B where
  chain := chain T h hd hl
  map z := apply T z ∘ f
  coord j := numbering _ (f j)
  entry z j := by simp [chain]
  into := hs
  multiplier i j := C (coeff T i (f j))
  degree_le _ _ := by simp
  norm_le i j := by simpa using coeff_norm T h i (f j)
  frame_eq z hz i j := by
    rw [hv _ hz]
    simp only [Function.comp_apply, onGraph, eval_C]
    exact frame_eq T h hz i (f j)

end

end SharpLN.Mixed
