module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PeriodAlteration.Order

@[expose] public section

/-!
# Degree of the characteristic equation of a root test
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Reduced multiplication at an arbitrary tuple of roots
-/

section RootActions

namespace Probe

open MvPolynomial Matrix

variable {n d D r : ℕ}

/-- The equation for a root is monic. Its lower coefficients have the
sign convention `t^d = ∑ cᵢ t^i`. -/
structure Source (n d D : ℕ) where
  c : Fin d → Boxes.CPoly n
  deg : ∀ i, (c i).totalDegree ≤ D

namespace Source

variable (P : Source n d D)

def roots (x : Space n) (t : ℂ) : Prop := t^d = ∑ j, pol (P.c j) x * t^j.val

def tuple (x : Space n) (z : Space r) : Prop := ∀ i, P.roots x (z i)

abbrev Index (r d : ℕ) := Fin r → Fin d

def v (z : Space r) (e : Index r d) : ℂ := ∏ i, z i ^ (e i).val

theorem v_ne (hd : 0 < d) (z : Space r) : v (d := d) z ≠ 0 := by
  intro h
  have he := congrFun h (fun _ => ⟨0,hd⟩)
  simp [v] at he

abbrev Mat (n r d : ℕ) := Matrix (Index r d) (Index r d) (Boxes.CPoly n)

/-- On the vector of reduced monomials, the matrix acts by the value of
the test at the tuple. Roots need not be distinct. -/
def Acts (H : Space r → ℂ) (k : ℕ) : Prop :=
  ∃ M : Mat n r d, (∀ i j, (M i j).totalDegree ≤ k) ∧
    ∀ x z, P.tuple x z → M.map (eval x) *ᵥ v z = H z • v z

def step (e j : Fin d) : Boxes.CPoly n :=
  if e.val + 1 < d then (if j.val = e.val + 1 then 1 else 0) else P.c j

theorem step_deg (e j : Fin d) : (P.step e j).totalDegree ≤ D := by
  by_cases h : e.val+1 < d
  · by_cases hx : j.val = e.val + 1 <;> simp [step,h,hx]
  simpa [step,h] using P.deg j

theorem step_eval {x : Space n} {t : ℂ} (ht : P.roots x t) (e : Fin d) :
    ∑ j, eval x (P.step e j) * t^j.val = t^(e.val+1) := by
  by_cases h : e.val+1 < d
  · let k : Fin d := ⟨e.val+1,h⟩
    have he (j : Fin d) : (j.val = e.val+1) = (j = k) := propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [step,h,↓reduceIte,he,apply_ite,map_one,map_zero,ite_mul,one_mul,zero_mul]
    simp [k]
  have he : e.val+1 = d := by omega
  simp only [step,h,↓reduceIte]
  rw [he]
  exact ht.symm

def axisMatrix (i : Fin r) : Mat n r d := fun a b =>
  ∑ j, if b = Function.update a i j then P.step (a i) j else 0

theorem v_update (z : Space r) (e : Index r d) (i : Fin r) (j : Fin d) :
    v z (Function.update e i j) = z i ^ j.val * ∏ k ∈ Finset.univ.erase i, z k ^ (e k).val := by
  unfold v
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

theorem axis_acts (i : Fin r) : P.Acts (axis i) D := by
  classical
  refine ⟨P.axisMatrix i,fun a b => totalDegree_finsetSum_le fun j _ => ?_,?_⟩
  · by_cases h : b = Function.update a i j <;> simp [h,P.step_deg]
  intro x z hz
  ext a
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,axisMatrix,map_sum,Finset.sum_mul,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [apply_ite,map_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  simp only [v_update,← mul_assoc,← Finset.sum_mul,P.step_eval (hz i)]
  unfold axis v
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),pow_succ',mul_assoc]

end Source
end Probe

end RootActions

/-!
## Algebra of tests on ordered roots
-/

section ActionOps

namespace Probe.Source

open MvPolynomial Matrix

variable {n d D r : ℕ} {P : Source n d D}
  {H G : Space r → ℂ} {k l : ℕ}

theorem Acts.mono (h : P.Acts H k) (hle : k ≤ l) : P.Acts H l := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨A,fun i j => (hA i j).trans hle,he⟩

theorem Acts.scalar (a : ℂ) : P.Acts (fun _ : Space r => a) k := by
  classical
  refine ⟨Matrix.diagonal fun _ => C a,fun i j => ?_,fun x z _ => ?_⟩
  · by_cases h : i = j <;> simp [h]
  ext i
  simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,apply_ite]

theorem Acts.add (h : P.Acts H k) (g : P.Acts G k) : P.Acts (fun t => H t + G t) k := by
  obtain ⟨A,hA,he⟩ := h
  obtain ⟨B,hB,ht⟩ := g
  refine ⟨A+B,fun i j => (totalDegree_add ..).trans (max_le (hA i j) (hB i j)),fun x z hz => ?_⟩
  rw [Matrix.map_add _ (map_add (eval x)),add_mulVec,he _ _ hz,ht _ _ hz,add_smul]

theorem Acts.mul (h : P.Acts H k) (g : P.Acts G l) : P.Acts (fun t => H t * G t) (k+l) := by
  obtain ⟨A,hA,he⟩ := h
  obtain ⟨B,hB,ht⟩ := g
  refine ⟨A*B,fun i j => totalDegree_finsetSum_le (fun u _ =>
    (totalDegree_mul ..).trans (Nat.add_le_add (hA i u) (hB u j))),fun x z hz => ?_⟩
  rw [Matrix.map_mul,← mulVec_mulVec,ht _ _ hz,mulVec_smul,he _ _ hz,smul_smul,mul_comm]

theorem Acts.smul (a : ℂ) (h : P.Acts H k) : P.Acts (fun t => a * H t) k := by
  simpa using (Acts.scalar (k := 0) a).mul h

theorem Acts.sub (h : P.Acts H k) (g : P.Acts G k) : P.Acts (fun t => H t - G t) k := by
  simpa [sub_eq_add_neg] using h.add (g.smul (-1))

theorem Acts.pow (h : P.Acts H k) (l : ℕ) : P.Acts (fun t => H t ^ l) (k*l) := by
  induction l with
  | zero => simpa using (Acts.scalar (P := P) (k := 0) (r := r) 1)
  | succ l ih => simpa [Nat.mul_succ,pow_succ] using ih.mul h

theorem Acts.sum {J : Type*} (s : Finset J) {H : J → Space r → ℂ}
    (h : ∀ i ∈ s, P.Acts (H i) k) : P.Acts (fun t => ∑ i ∈ s, H i t) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Acts.scalar (P := P) (k := k) (r := r) 0)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Acts.prod {J : Type*} (s : Finset J) {H : J → Space r → ℂ} {a : J → ℕ}
    (h : ∀ i ∈ s, P.Acts (H i) (a i)) : P.Acts (fun t => ∏ i ∈ s, H i t) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Acts.scalar (P := P) (k := 0) (r := r) 1)
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem polynomial (P : Source n d D) (H : Boxes.CPoly r) : P.Acts (pol H) (D*H.totalDegree) := by
  have he : pol H = fun t => ∑ a ∈ H.support, H.coeff a * ∏ j ∈ a.support, t j ^ (a j) := by
    ext t
    unfold pol
    nth_rw 1 [H.as_sum]
    simp only [map_sum,eval_monomial,Finsupp.prod]
  rw [he]
  refine Acts.sum _ fun a ha => ?_
  have hh := Acts.prod a.support (fun j _ => (P.axis_acts j).pow (a j))
  rw [← Finset.mul_sum] at hh
  exact (hh.smul _).mono (Nat.mul_le_mul_left D (le_totalDegree ha))

end Probe.Source

end ActionOps

/-!
## Degree of the characteristic equation of a root test
-/

section Characteristic

namespace Probe

open Polynomial Matrix

variable {n k l : ℕ} {p q : Polynomial (Boxes.CPoly n)}

def Low (k : ℕ) (p : Polynomial (Boxes.CPoly n)) : Prop := ∀ i, (p.coeff i).totalDegree ≤ k

theorem Low.add (hp : Low k p) (hq : Low k q) : Low k (p+q) := by
  intro i; rw [coeff_add]
  exact (MvPolynomial.totalDegree_add ..).trans (max_le (hp i) (hq i))

theorem Low.neg (hp : Low k p) : Low k (-p) := fun i => by simpa using hp i

theorem Low.mul (hp : Low k p) (hq : Low l q) : Low (k+l) (p*q) := by
  intro i
  rw [coeff_mul]
  exact MvPolynomial.totalDegree_finsetSum_le fun j _ =>
    (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add (hp j.1) (hq j.2))

theorem Low.const {p : Boxes.CPoly n} (h : p.totalDegree ≤ k) : Low k (C p) := by
  intro i
  by_cases hi : i = 0 <;> simp [coeff_C,hi,h]

theorem Low.x : Low (n := n) k X := by
  intro i
  by_cases hi : 1 = i <;> simp [coeff_X,hi]

theorem Low.sum {J : Type*} (s : Finset J) {H : J → Polynomial (Boxes.CPoly n)}
    (h : ∀ i ∈ s, Low k (H i)) : Low k (∑ i ∈ s, H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Low]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Low.prod {J : Type*} (s : Finset J) {H : J → Polynomial (Boxes.CPoly n)}
    (h : ∀ i ∈ s, Low k (H i)) : Low (s.card*k) (∏ i ∈ s, H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Low.const (n := n) (p := 1) (k := 0) (by simp)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem charpoly_low {J : Type*} [Fintype J] [DecidableEq J] (M : Matrix J J (Boxes.CPoly n))
    (h : ∀ i j, (M i j).totalDegree ≤ k) : Low (Fintype.card J*k) M.charpoly := by
  have he (i j : J) : Low k (M.charmatrix i j) := by
    rw [charmatrix_apply,sub_eq_add_neg]
    apply Low.add _ (Low.const (h i j)).neg
    by_cases h : i = j
    · simpa [h] using Low.x (n := n) (k := k)
    simp [h,Low]
  unfold Matrix.charpoly
  rw [det_apply']
  refine Low.sum _ fun σ _ => ?_
  have hh : Low (Fintype.card J*k) (∏ i, M.charmatrix (σ i) i) := Low.prod _ fun i _ => he _ i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with ha | ha
  · simpa [ha] using hh
  · simpa [ha] using hh.neg

variable {d D r : ℕ} {P : Source n d D} {H : Space r → ℂ}

theorem Source.Acts.equation (h : P.Acts H k) (hd : 0 < d) :
    ∃ G : Polynomial (Boxes.CPoly n), G.Monic ∧ Low (d^r*k) G ∧
      ∀ x z, P.tuple x z → G.eval₂ (MvPolynomial.eval x) (H z) = 0 := by
  obtain ⟨M,hM,he⟩ := h
  refine ⟨M.charpoly,M.charpoly_monic,by simpa [Source.Index] using charpoly_low M hM,fun x z hz => ?_⟩
  rw [← eval_map,← Matrix.charpoly_map,Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨Source.v z,Source.v_ne hd z,?_⟩
  rw [sub_mulVec,he x z hz,sub_eq_zero,scalar_apply]
  ext i
  exact mulVec_diagonal _ _ _
end Probe

end Characteristic

end
end SharpPeriods.Alteration
