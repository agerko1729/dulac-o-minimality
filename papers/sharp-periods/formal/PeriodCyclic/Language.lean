module

public import PeriodConverse.Language
public import PeriodCyclic.Deform

@[expose] public section

/-!
# All polynomial moments and the integral language
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Products of regularized polynomial signs
-/

section Monom

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes MeasureTheory MvPolynomial
open Converse (Def damp reg sample)

variable {k n q : ℕ} (p : Fin q → RPoly (k+n))

def label (z : RealSpace (k+1)) (x : RealSpace n) (j : Fin q) := eval (Fin.append (Fin.init z) x) (p j)

def top (z : RealSpace (k+1)) (x : RealSpace n) := ∏ j, label p z x j

def bottom (z : RealSpace (k+1)) (x : RealSpace n) :=
  (∏ i, (z (Fin.last k)^2 + bary x i)) * ∏ j, (z (Fin.last k)^2 + label p z x j ^ 2)

def monom (z : RealSpace (k+1)) (x : RealSpace n) :=
  damp (z (Fin.last k)) x * ∏ j, sample p (Fin.init z) (z (Fin.last k)) x j

theorem bottom_pos {z : RealSpace (k+1)} (hz : z ∈ radii k) {x : RealSpace n} (hx : x ∈ simplex n) :
    0 < bottom p z x := by
  have hd : 0 < z (Fin.last k)^2 := pow_pos hz 2
  exact mul_pos (Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg hd (((bary_mem x).mpr hx).1 i))
    (Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg hd (sq_nonneg _))

theorem monom_eq (z : RealSpace (k+1)) {x : RealSpace n} (hx : x ∈ simplex n) :
    monom p z x = roots x * top p z x / Real.sqrt (bottom p z x) := by
  have hb := ((bary_mem x).mpr hx).1
  have h₁ (i : Fin (n+1)) : 0 ≤ z (Fin.last k)^2 + bary x i := add_nonneg (sq_nonneg _) (hb i)
  have h₂ (i : Fin q) : 0 ≤ z (Fin.last k)^2 + label p z x i ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold bottom
  rw [Real.sqrt_mul (Finset.prod_nonneg (fun i _ => h₁ i)),Real.sqrt_prod _ (fun i _ => h₁ i),
    Real.sqrt_prod _ (fun i _ => h₂ i)]
  simp only [monom,damp,sample,reg,top,roots,label,Real.sq_sqrt (hb _),Finset.prod_div_distrib,div_mul_div_comm]

theorem monom_data : ∃ (d : ℕ) (S : Data (k+2) n d), ∀ z x,
    plug z (bary x) S.num = top p (Fin.init z) x ∧ plug z (bary x) S.den = bottom p (Fin.init z) x := by
  choose d h using fun i => Hom.lifted (p i)
  let D := ∑ i, d i
  have ht : Hom (fun z : RealSpace (k+2) => top p (Fin.init z)) D := Hom.product h
  have hr : Hom (fun (z : RealSpace (k+2)) (_ : RealSpace n) => z (Fin.last k).castSucc^2) 0 :=
    (Hom.var _).sq
  have hb (i : Fin (n+1)) := (hr.mono (Nat.zero_le 1)).add (Hom.base i)
  have hp (j : Fin q) := (hr.mono (Nat.zero_le (2*d j))).add (h j).sq
  have hm := (Hom.product hb).mul (Hom.product hp)
  have hd : (∑ _ : Fin (n+1), 1) + (∑ j, 2*d j) ≤ pole n D := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,← Finset.mul_sum,pole,D]
    omega
  have hu : Hom (fun z : RealSpace (k+2) => bottom p (Fin.init z)) (pole n D) := hm.mono hd
  obtain ⟨a,ha,ea⟩ := ht
  obtain ⟨b,hb,eb⟩ := hu
  exact ⟨D,⟨a,b,ha,hb⟩,fun z x => ⟨ea z x,eb z x⟩⟩

theorem Values.monomial {L : Assignment} (h : Values L) (hn : 0 < n) :
    Def L (Volumes.graph (radii k) (fun t => ∫ x in simplex n, monom p t x)) := by
  obtain ⟨d,S,he⟩ := monom_data p
  have ht : Def L (radii k) := Def.pos_var L (Fin.last k)
  have hp (z : RealSpace (k+1)) (hz : z ∈ radii k) : Fin.snoc z 0 ∈ S.positive := by
    intro x hx
    rw [(he _ x).2,Fin.init_snoc]
    exact bottom_pos p hz hx
  apply restrict_graph (h.positive hn S ht hp) ht Subset.rfl
  intro z _
  apply setIntegral_congr_fun (compact_simplex n).measurableSet
  intro x hx
  rw [Data.density,(he _ x).1,(he _ x).2,Fin.init_snoc,monom_eq p z hx]

end Monom

/-!
## All polynomial moments and the integral language
-/

section Prim

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes MeasureTheory MvPolynomial
open Converse (Def damp reg sample moment kernel)

variable {k n q : ℕ} {L : Assignment} (p : Fin q → RPoly (k+n))

theorem moment_add (A B : RPoly q) (z : RealSpace (k+1)) :
    moment p (A+B) z = moment p A z + moment p B z := by
  simp only [moment,eval_add,mul_add]
  exact integral_add (Converse.kernel_integrable p A z) (Converse.kernel_integrable p B z)

theorem moment_product (c : ℝ) {s : ℕ} (j : Fin s → Fin q) (z : RealSpace (k+1)) :
    moment p (C c * ∏ i, X (j i)) z = c * ∫ x in simplex n, monom (p ∘ j) z x := by
  rw [← integral_const_mul]
  unfold moment monom
  congr 1
  ext x
  simp only [map_mul,map_prod,eval_C,eval_X,sample,Function.comp_apply,mul_left_comm]

theorem Values.moments (h : Values L) (hn : 0 < n) (H : RPoly q) :
    ∀ (s : ℕ) (j : Fin s → Fin q), Def L (Volumes.graph (radii k) (moment p (H * ∏ i, X (j i)))) := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    intro s j
    rw [show moment p (C c * ∏ i, X (j i)) = _ from funext (moment_product p c j)]
    exact (h.monomial (p ∘ j) hn).times c
  | add A B ha hb =>
    intro s j
    let W : RPoly q := ∏ i, X (j i)
    change Def L (Volumes.graph _ (moment p ((A+B)*W)))
    rw [add_mul,show moment p (A*W+B*W) = _ from funext (moment_add p _ _)]
    simpa only [inter_self,one_mul] using (ha s j).combine (hb s j) 1 1
  | mul_X A i ha =>
    intro s j
    simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc] using ha (s+1) (Fin.cons i j)

theorem Values.primitive (h : Values L) : Converse.Primitive L := by
  intro k n q hn p H
  simpa using h.moments p hn H 0 Fin.elim0

theorem equivalent (L : Assignment) : Values L ↔ Converse.Integrals L :=
  ⟨fun h => h.primitive.integrals,values_of_integrals⟩

theorem integral_language (K : ℕ → ℕ) (L : Assignment) :
    Converse.Included (Templates.Integrals K) L ↔ Values L :=
  ⟨fun h => values_of_integrals h.integrals,fun h => h.primitive.integrals.include_templates K⟩

end Prim

end
end SharpPeriods.Cyclic
