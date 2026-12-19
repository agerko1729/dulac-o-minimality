module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Realification of a complex polynomial system

Splitting variables and coefficients into real and imaginary parts
preserves the degree bound. The sum of squared moduli gives a single
real polynomial of at most twice the original degree.
-/

namespace SharpLN.ComplexPolynomial

open MvPolynomial

set_option autoImplicit false

noncomputable section

abbrev Input (n : ℕ) := Fin n → ℂ
abbrev RealInput (n : ℕ) := Fin (n+n) → ℝ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev RealPoly (n : ℕ) := MvPolynomial (Fin (n+n)) ℝ

variable {n d e : ℕ} {ι : Type*}

def pack (x : RealInput n) (i : Fin n) : ℂ :=
  ⟨x (Fin.castAdd n i), x (Fin.natAdd n i)⟩

def unpack (z : Input n) : RealInput n :=
  Fin.append (fun i => (z i).re) (fun i => (z i).im)

@[simp] theorem pack_unpack (z : Input n) : pack (unpack z) = z := by
  funext i
  simp only [pack, unpack, Fin.append_left, Fin.append_right]

@[simp] theorem unpack_pack (x : RealInput n) : unpack (pack x) = x := by
  refine funext (Fin.addCases (fun i => ?_) (fun i => ?_)) <;>
    simp only [pack, unpack, Fin.append_left, Fin.append_right]

theorem pack_injective : Function.Injective (pack (n := n)) :=
  Function.LeftInverse.injective unpack_pack

theorem unpack_injective : Function.Injective (unpack (n := n)) :=
  Function.LeftInverse.injective pack_unpack

theorem continuous_pack : Continuous (pack (n := n)) := by
  apply continuous_pi
  intro i
  simp only [pack, Complex.mk_eq_add_mul_I]
  fun_prop

/-- A pair of degree-bounded polynomials giving both parts of a
complex-valued function on the doubled real coordinate space. -/
def HasParts (f : RealInput n → ℂ) (d : ℕ) : Prop :=
  ∃ a b : RealPoly n, a.totalDegree ≤ d ∧ b.totalDegree ≤ d ∧
    ∀ x, eval x a = (f x).re ∧ eval x b = (f x).im

namespace HasParts

variable {f g : RealInput n → ℂ}

theorem mono (h : HasParts f d) (hd : d ≤ e) : HasParts f e := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  exact ⟨a, b, ha.trans hd, hb.trans hd, h⟩

theorem const (c : ℂ) : HasParts (fun _ : RealInput n => c) 0 :=
  ⟨C c.re, C c.im, by simp, by simp, by simp⟩

theorem coord (i : Fin n) : HasParts (fun x => pack x i) 1 :=
  ⟨X (Fin.castAdd n i), X (Fin.natAdd n i), by simp, by simp, by simp [pack]⟩

theorem add (hf : HasParts f d) (hg : HasParts g d) :
    HasParts (fun x => f x + g x) d := by
  obtain ⟨a, b, ha, hb, hab⟩ := hf
  obtain ⟨c, t, hc, ht, hct⟩ := hg
  exact ⟨a+c, b+t, (totalDegree_add _ _).trans (max_le ha hc),
    (totalDegree_add _ _).trans (max_le hb ht), fun x => by
      simp [map_add, (hab x).1, (hab x).2, (hct x).1, (hct x).2]⟩

theorem mul (hf : HasParts f d) (hg : HasParts g e) :
    HasParts (fun x => f x * g x) (d+e) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hf
  obtain ⟨c, t, hc, ht, hct⟩ := hg
  have hm {u v : RealPoly n} (hu : u.totalDegree ≤ d) (hv : v.totalDegree ≤ e) :
      (u*v).totalDegree ≤ d+e :=
    (totalDegree_mul _ _).trans (Nat.add_le_add hu hv)
  exact ⟨a*c-b*t, a*t+b*c, (totalDegree_sub _ _).trans (max_le (hm ha hc) (hm hb ht)),
    (totalDegree_add _ _).trans (max_le (hm ha ht) (hm hb hc)), fun x => by
      simp [map_add, map_sub, map_mul, (hab x).1, (hab x).2, (hct x).1, (hct x).2,
        Complex.mul_re, Complex.mul_im]⟩

theorem pow (h : HasParts f d) (k : ℕ) : HasParts (fun x => f x ^ k) (k*d) := by
  induction k with
  | zero => simpa using const (n := n) 1
  | succ k ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

theorem sum (s : Finset ι) (u : ι → RealInput n → ℂ) (h : ∀ i ∈ s, HasParts (u i) d) :
    HasParts (fun x => ∑ i ∈ s, u i x) d := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (const (n := n) 0).mono (Nat.zero_le _)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod (s : Finset ι) (u : ι → RealInput n → ℂ) (v : ι → ℕ)
    (h : ∀ i ∈ s, HasParts (u i) (v i)) :
    HasParts (fun x => ∏ i ∈ s, u i x) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (n := n) 1
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end HasParts

theorem parts (p : Poly n) : HasParts (fun x => eval (pack x) p) p.totalDegree := by
  simp_rw [eval_eq]
  apply HasParts.sum
  intro t ht
  have h : HasParts (fun x => ∏ i ∈ t.support, pack x i ^ t i)
      (∑ i ∈ t.support, t i) := by
    apply HasParts.prod
    intro i _
    simpa only [mul_one] using (HasParts.coord i).pow (t i)
  exact ((HasParts.const (p.coeff t)).mul h).mono (by rw [zero_add]; exact le_totalDegree ht)

/-- This real polynomial vanishes exactly on the common zero set. -/
theorem sum_normSq [Fintype ι] (p : ι → Poly n) (hd : ∀ i, (p i).totalDegree ≤ d) :
    ∃ P : RealPoly n, P.totalDegree ≤ 2*d ∧
      ∀ x, eval x P = ∑ i, Complex.normSq (eval (pack x) (p i)) := by
  classical
  choose a b ha hb hab using fun i => (parts (p i)).mono (hd i)
  refine ⟨∑ i, ((a i)^2 + (b i)^2), ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (ha i)))
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hb i))))
  · intro x
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_add, (hab i x).1, (hab i x).2, Complex.normSq_apply, pow_two]

end

end SharpLN.ComplexPolynomial
