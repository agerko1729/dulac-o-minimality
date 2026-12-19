module

public import PeriodCyclic.Data

@[expose] public section

/-!
# Invariance under change of homogeneous lift
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The homogeneous equation over the complex numbers
-/

section FiberC

open SharpLN.LN Boxes Cycles MvPolynomial

abbrev Vec (n : ℕ) := Fin n → ℂ

def embed {n : ℕ} (x : RealSpace n) : Vec n := fun i => (x i : ℂ)

structure Fiber (n d : ℕ) where
  num : P (n+1) ℂ
  den : P (n+1) ℂ
  small : num.IsHomogeneous d
  large : den.IsHomogeneous (pole n d)

variable {k n d : ℕ}

def Data.fiber (S : Data k n d) (t : RealSpace k) : Fiber n d :=
  let h := Complex.ofRealHom.comp (eval t)
  ⟨map h S.num,map h S.den,S.small.map h,S.large.map h⟩

theorem complex_plug (p : Fam k n) (t : RealSpace k) (x : RealSpace (n+1)) :
    eval (embed x) (map (Complex.ofRealHom.comp (eval t)) p) = (plug t x p : ℂ) := by
  rw [eval_map]
  exact (eval₂_comp_left Complex.ofRealHom (eval t) x p).symm.trans
    (congrArg Complex.ofReal (eval_map (eval t) x p).symm)

abbrev Point (n : ℕ) := Vec (n+2)

def squares (u : Point n) : Vec (n+1) := fun i => (u i.succ)^2

theorem squares_smul (c : ℂ) (u : Point n) : squares (c • u) = c^2 • squares u := by
  funext i; exact mul_pow ..

def Fiber.clean (F : Fiber n d) := disc (pole n d) F.den ≠ 0

theorem Data.clean (S : Data k n d) {t : RealSpace k} (ht : t ∈ S.good) : (S.fiber t).clean := by
  unfold Fiber.clean fiber
  rw [disc_map]
  exact Complex.ofReal_ne_zero.mpr ht.1

namespace Fiber

variable (F : Fiber n d)

def eqn (u : Point n) := eval (squares u) F.den - u 0 ^ (2*pole n d)

def cone := {u | F.eqn u = 0}

def edge (u : Point n) (i : Fin (n+1)) := 2*u i.succ * eval (squares u) (pderiv i F.den)

def axis (u : Point n) := (2*pole n d : ℕ) * (u 0)^(2*pole n d-1)

def tangent (u v : Point n) := ∑ i, F.edge u i * v i.succ = axis (d := d) u * v 0

theorem eqn_smul (u : Point n) (c : ℂ) : F.eqn (c • u) = c^(2*pole n d)*F.eqn u := by
  simp only [eqn,squares_smul,scaling F.large,← pow_mul,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sub]

theorem cone_smul {u : Point n} (hu : u ∈ F.cone) (c : ℂ) : c • u ∈ F.cone := by
  change F.eqn u = 0 at hu
  simp only [cone,mem_ofPred_eq,eqn_smul,hu,mul_zero]

theorem radial {u : Point n} (hu : u ∈ F.cone) : F.tangent u u := by
  have he := sub_eq_zero.mp (show F.eqn u = 0 from hu)
  have he' : (u 0)^(2*pole n d-1)*u 0 = u 0^(2*pole n d) := by
    rw [← pow_succ,Nat.sub_add_cancel]
    have := pole_pos n d; omega
  unfold tangent axis
  rw [mul_assoc,he',← he,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,← eval_euler F.large,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold edge squares
  ring

theorem not_vertex {u : Point n} (hu : u ∈ F.cone) (hn : u ≠ 0) : squares u ≠ 0 := by
  intro hz
  have he := sub_eq_zero.mp (show F.eqn u = 0 from hu)
  have h0 : eval (0 : Vec (n+1)) F.den = 0 := by
    simpa only [zero_smul,zero_pow (pole_pos n d).ne',zero_mul] using scaling F.large 0 0
  rw [hz,h0] at he
  apply hn
  funext i
  induction i using Fin.cases with
  | zero => exact by_contra fun hh => pow_ne_zero _ hh he.symm
  | succ i => exact by_contra fun hh => pow_ne_zero _ hh (congrFun hz i)

theorem smooth (hc : F.clean) {u : Point n} (hu : u ∈ F.cone) (hn : u ≠ 0) :
    ∃ i, F.edge u i ≠ 0 := by
  obtain ⟨i,hi⟩ := nonsingular F.large (pole_pos n d) hc (F.not_vertex hu hn)
  have hh : u i.succ ≠ 0 := by rintro h; simp [squares,h] at hi
  exact ⟨i,mul_ne_zero (mul_ne_zero (by norm_num) hh) (right_ne_zero_of_mul hi)⟩

end Fiber

end FiberC

/-!
## A projective differential form regular across the branch locus
-/

section Residue

open MvPolynomial

variable {n d : ℕ}

abbrev Vectors (n : ℕ) := Fin n → Point n

def stack (u : Point n) (v : Vectors n) : Fin (n+1) → Point n := Fin.cons u v

def minor (u : Point n) (v : Vectors n) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => stack u v i j.succ

def replace (u : Point n) (v : Vectors n) (j : Fin (n+1)) :=
  (minor u v).updateCol j (fun i => stack u v i 0)

namespace Fiber

variable (F : Fiber n d)

def weight (u : Point n) := 2^n * eval (squares u) F.num * ∏ i, squares u i

/-- Evaluation on a homogeneous lift of a tangent frame. -/
def residue (u : Point n) (v : Vectors n) := F.weight u * (minor u v).det / u 0 ^ pole n d

def factor (u : Point n) := F.weight u * (2*pole n d : ℕ) * u 0 ^ (pole n d - 1)

def patch (j : Fin (n+1)) (u : Point n) (v : Vectors n) :=
  F.factor u * (replace u v j).det / F.edge u j

variable {u : Point n} {v : Vectors n}

theorem alternate (hu : u ∈ F.cone) (hv : ∀ i, F.tangent u (v i)) (j : Fin (n+1)) :
    F.edge u j * (minor u v).det = axis (d := d) u * (replace u v j).det := by
  have H (a : Fin (n+1)) : F.tangent u (stack u v a) := by
    induction a using Fin.cases with
    | zero => exact F.radial hu
    | succ i => exact hv i
  have he : (fun a => ∑ i, F.edge u i • minor u v a i) =
      axis (d := d) u • (fun a => stack u v a 0) := funext H
  have hh := Matrix.det_updateCol_sum (minor u v) j (F.edge u)
  rw [he,Matrix.det_updateCol_smul,smul_eq_mul] at hh
  exact hh.symm

/-- At Z = 0 the extension vanishes. The formula on a patch is
a quotient of polynomials with a nonvanishing denominator. -/
theorem regular (hu : u ∈ F.cone) (hv : ∀ i, F.tangent u (v i)) {j : Fin (n+1)}
    (hj : F.edge u j ≠ 0) : F.residue u v = F.patch j u v := by
  have hp : 1 < pole n d := by unfold pole; omega
  unfold residue patch factor
  by_cases hz : u 0 = 0
  · simp [hz,(pole_pos n d).ne',show pole n d-1 ≠ 0 by omega]
  rw [div_eq_div_iff (pow_ne_zero _ hz) hj]
  have hh := F.alternate hu hv j
  unfold axis at hh
  rw [show 2*pole n d-1 = (pole n d - 1) + pole n d by omega,pow_add] at hh
  calc
    _ = F.weight u * (F.edge u j * (minor u v).det) := by ring
    _ = _ := by rw [hh]; ring

theorem weight_smul (u : Point n) (c : ℂ) :
    F.weight (c • u) = c^(2*d+2*(n+1))*F.weight u := by
  simp only [weight,squares_smul,scaling F.small,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,pow_add]
  ring

end Fiber

end Residue

/-!
## Invariance under change of homogeneous lift
-/

section Gauge

open MvPolynomial

variable {n d : ℕ}

def shift (c : ℂ) (b : Vec n) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of (Fin.cons (Fin.cons c 0) (fun i => Fin.cons (b i) (fun j => if j = i then c else 0)))

theorem det_shift (c : ℂ) (b : Vec n) : (shift c b).det = c^(n+1) := by
  have he : (shift c b).submatrix Fin.succ Fin.succ = Matrix.diagonal (fun _ : Fin n => c) := by
    ext i j
    by_cases h : i = j <;> simp [shift,h,eq_comm]
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp only [Fin.succAbove_zero,he,Matrix.det_diagonal]
  simp [shift,pow_succ,mul_comm]

def move (u : Point n) (v : Vectors n) (c : ℂ) (b : Vec n) : Vectors n :=
  fun i => c • v i + b i • u

theorem minor_move (u : Point n) (v : Vectors n) (c : ℂ) (b : Vec n) :
    minor (c • u) (move u v c b) = shift c b * minor u v := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  induction i using Fin.cases with
  | zero => simp [minor,stack,shift]
  | succ i => simp [minor,stack,shift,move,ite_mul,add_comm]

theorem Fiber.residue_move (F : Fiber n d) (u : Point n) (v : Vectors n) (c : ℂ) (hc : c ≠ 0) (b : Vec n) :
    F.residue (c • u) (move u v c b) = F.residue u v := by
  unfold residue
  rw [F.weight_smul,minor_move,Matrix.det_mul,det_shift,Pi.smul_apply,smul_eq_mul,mul_pow]
  have he : c ^ (2*d+2*(n+1)) * c^(n+1) = c^pole n d := by rw [← pow_add]; congr 1; unfold pole; omega
  rw [mul_mul_mul_comm,he,mul_div_mul_left _ _ (pow_ne_zero _ hc)]

end Gauge

end
end SharpPeriods.Cyclic
