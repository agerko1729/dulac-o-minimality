module

public import PeriodCyclic.Form

@[expose] public section

/-!
# Semialgebraic coefficients in the real projective embedding
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Real polynomial expressions for complex coordinates
-/

section CP

open SharpLN.LN Boxes Cycles Volumes Stokes.Description MvPolynomial
open Converse (Scalar)
open scoped ComplexConjugate

variable {k m n d : ℕ} {I : Type*}

def CP (f : RealSpace m → ℂ) := Poly (fun z => (f z).re) ∧ Poly (fun z => (f z).im)

namespace CP

variable {f g : RealSpace m → ℂ}

theorem const (c : ℂ) : CP (fun _ : RealSpace m => c) := ⟨Poly.const c.re,Poly.const c.im⟩

theorem real {f : RealSpace m → ℝ} (h : Poly f) : CP (fun z => (f z : ℂ)) := ⟨h,Poly.const 0⟩

theorem add (hf : CP f) (hg : CP g) : CP (fun z => f z + g z) := ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem sub (hf : CP f) (hg : CP g) : CP (fun z => f z - g z) := ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩

theorem mul (hf : CP f) (hg : CP g) : CP (fun z => f z * g z) := by
  simp only [CP,Complex.mul_re,Complex.mul_im]
  exact ⟨(hf.1.mul hg.1).sub (hf.2.mul hg.2),(hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem conjugate (h : CP f) : CP (fun z => conj (f z)) := by
  refine ⟨h.1,?_⟩
  simpa only [Complex.conj_im,zero_sub] using (Poly.const 0).sub h.2

theorem pow (h : CP f) (r : ℕ) : CP (fun z => f z^r) := by
  induction r with
  | zero => simpa only [pow_zero] using const (m := m) 1
  | succ r ih => simpa only [pow_succ] using ih.mul h

theorem sum [Fintype I] {f : I → RealSpace m → ℂ} (hf : ∀ i, CP (f i)) :
    CP (fun z => ∑ i, f i z) := by
  simp only [CP,Complex.re_sum,Complex.im_sum]
  exact ⟨Poly.sum (fun i => (hf i).1),Poly.sum (fun i => (hf i).2)⟩

theorem product [Fintype I] {f : I → RealSpace m → ℂ} (hf : ∀ i, CP (f i)) :
    CP (fun z => ∏ i, f i z) := by
  classical
  suffices ∀ s : Finset I, CP (fun z => ∏ i ∈ s, f i z) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const (m := m) 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).mul ih

theorem det [Fintype I] [DecidableEq I] {A : RealSpace m → Matrix I I ℂ}
    (ha : ∀ i j, CP (fun z => A z i j)) : CP (fun z => (A z).det) := by
  simp only [Matrix.det_apply']
  exact sum fun s => (const _).mul (product fun i => ha (s i) i)

theorem eqv (hf : CP f) (hg : CP g) : Described (fun z => f z = g z) :=
  ((hf.1.eqv hg.1).both (hf.2.eqv hg.2)).of_iff fun _ => Complex.ext_iff.symm

theorem read {x : RealSpace m → Sphere.Space n} (h : Tuple x) (i : Fin n) : CP (fun z => Sphere.read (x z) i) :=
  ⟨h (i.castAdd n),by simp only [Sphere.read,suffix_apply]; exact h _⟩

theorem column {x : RealSpace m → Ambient n} (h : Tuple x) (i j : Fin (n+2)) :
    CP (fun z => col i (x z) j) := read h (finProdFinEquiv (i,j))

variable {t : RealSpace m → RealSpace k} {u : RealSpace m → Point n}

theorem plugC (ht : Tuple t) (hu : ∀ i, CP (fun z => u z i)) (p : Fam k n) :
    CP (fun z => eval (squares (u z)) (map (Complex.ofRealHom.comp (eval (t z))) p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [map_C,eval_C]; exact real (eval_poly c ht)
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,map_X,eval_X]; exact hp.mul ((hu i.succ).pow 2)

theorem equation (ht : Tuple t) (hu : ∀ i, CP (fun z => u z i)) (S : Data k n d) :
    CP (fun z => (S.fiber (t z)).eqn (u z)) := (plugC ht hu S.den).sub ((hu 0).pow _)

theorem edge (ht : Tuple t) (hu : ∀ i, CP (fun z => u z i)) (S : Data k n d) (j : Fin (n+1)) :
    CP (fun z => (S.fiber (t z)).edge (u z) j) := by
  simp only [Fiber.edge,Data.fiber,pderiv_map]
  exact ((const _).mul (hu j.succ)).mul (plugC ht hu (pderiv j S.den))

theorem factor (ht : Tuple t) (hu : ∀ i, CP (fun z => u z i)) (S : Data k n d) :
    CP (fun z => (S.fiber (t z)).factor (u z)) :=
  ((((const _).mul (plugC ht hu S.num)).mul (product fun i : Fin (n+1) => (hu i.succ).pow 2)).mul
    (const _)).mul ((hu 0).pow _)

end CP

end CP

/-!
## The semialgebraic incidence of the projective family
-/

section Inc

open SharpLN.LN Boxes Cycles Volumes Stokes.Description MvPolynomial
open Converse (Scalar)
open scoped ComplexConjugate

variable {k m n d : ℕ}

theorem CP.quotient {f g : RealSpace m → ℂ} (hf : CP f) (hg : CP g) (i : Fin 2) :
    Scalar (fun z => coord i (f z / g z)) := by
  have ht := (hg.1.mul hg.1).add (hg.2.mul hg.2)
  fin_cases i
  · change Scalar (fun z => (f z/g z).re)
    simp only [Complex.div_re,← add_div,Complex.normSq_apply]
    exact (Scalar.poly ((hf.1.mul hg.1).add (hf.2.mul hg.2))).div (Scalar.poly ht)
  · change Scalar (fun z => (f z/g z).im)
    simp only [Complex.div_im,← sub_div,Complex.normSq_apply]
    exact (Scalar.poly ((hf.2.mul hg.1).sub (hf.1.mul hg.2))).div (Scalar.poly ht)

theorem CP.projected {u : RealSpace m → Point n} (hu : ∀ i, CP (fun z => u z i)) (i : Fin (ambient n)) :
    Scalar (fun z => project (u z) i) := by
  have hm : CP (fun z => mass (u z)) := CP.sum fun j => (hu j).mul (hu j).conjugate
  have hv (a : Fin (size n)) (b : Fin 2) : Scalar (fun z => coord b
      (ratio (u z) (finProdFinEquiv.symm a).1 * u z (finProdFinEquiv.symm a).2)) := by
    simp only [ratio,div_mul_eq_mul_div]
    exact ((hu _).conjugate.mul (hu _)).quotient hm b
  unfold project Sphere.write
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact hv i 0
  | right i => simp only [Fin.append_right]; exact hv i 1

theorem CP.projected_eq {u : RealSpace m → Point n} (hu : ∀ i, CP (fun z => u z i))
    {x : RealSpace m → Ambient n} (hx : Tuple x) : Described (fun z => x z = project (u z)) :=
  (Described.all (fun i => CP.projected hu i (Copy.refl _) (hx i))).of_iff fun _ => funext_iff.symm

theorem Fiber.located (F : Fiber n d) (x : Ambient n) :
    x ∈ F.locus ↔ ∃ j, col j x j ≠ 0 ∧ F.eqn (col j x) = 0 ∧ x = project (col j x) := by
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := F.pivot hx
    refine ⟨j,hj,F.col_mem hx j,?_⟩
    rw [← project_smul _ (inv_ne_zero hj)]
    exact (F.project_normal hx hj).symm
  · rintro ⟨j,hj,he,hx⟩
    rw [hx]
    exact F.project_mem he (fun h => hj (congrFun h j))

def frame (n : ℕ) : Triangulating.Frame (Ambient n) (ambient n) :=
  ⟨ContinuousMap.id _,Topology.IsEmbedding.id⟩

namespace Data

variable (S : Data k n d)

def bundle : Transport.Bundle (RealSpace k) (Ambient n) :=
  ⟨fun t => (S.fiber t).locus,fun _ => ∅⟩

theorem member {t : RealSpace m → RealSpace k} {x : RealSpace m → Ambient n} (ht : Tuple t) (hx : Tuple x) :
    Described (fun z => x z ∈ (S.fiber (t z)).locus) := by
  simp only [Fiber.located]
  apply Described.any
  intro j
  have hu := CP.column hx j
  exact ((hu j).eqv (CP.const 0)).neg.both
    (((CP.equation ht hu S).eqv (CP.const 0)).both (CP.projected_eq hu hx))

theorem incidence : ∃ D, Signs ((frame n).incidence S.bundle.locus) D := by
  have h := S.member (Tuple.copy (Copy.left k (ambient n))) (Tuple.copy (Copy.right k (ambient n)))
  change Described (fun z => suffix z ∈ id '' (S.fiber (initial z)).locus)
  simpa only [image_id] using h

theorem empty_incidence : ∃ D, Signs ((frame n).incidence S.bundle.boundary) D := by
  change Described (fun z : RealSpace (k+ambient n) => suffix z ∈ id '' (∅ : Set (Ambient n)))
  simp only [image_empty,mem_empty_iff_false]
  exact Described.const False

end Data

end Inc

/-!
## Semialgebraic coefficients in the real projective embedding
-/

section Coeff

open SharpLN.LN Boxes Cycles Volumes Stokes.Description
open Converse (Scalar)
open scoped ComplexConjugate

variable {k m n d : ℕ}

theorem CP.replaced {u : RealSpace m → Point n} (hu : ∀ i, CP (fun z => u z i))
    (v : Vectors n) (j : Fin (n+1)) : CP (fun z => (replace (u z) v j).det) := by
  apply CP.det
  intro a b
  simp only [replace_apply]
  induction a using Fin.cases with
  | zero => exact hu _
  | succ a => exact CP.const _

theorem CP.omega {t : RealSpace m → RealSpace k} {x : RealSpace m → Ambient n} (ht : Tuple t) (hx : Tuple x)
    (S : Data k n d) (v : Fin n → Ambient n) (i : Fin 2) :
    Scalar (fun z => coord i ((S.fiber (t z)).omega (x z) v)) := by
  have hc (l : Fin (n+2)) := CP.column hx l
  have he (l : Fin (n+2)) (j : Fin (n+1)) := CP.edge ht (hc l) S j
  have hw : CP (fun z => (S.fiber (t z)).total (x z)) :=
    CP.sum fun l => CP.sum fun j => (he l j).mul (he l j).conjugate
  simp only [Fiber.omega_apply,← div_eq_inv_mul]
  apply CP.quotient _ hw i
  exact CP.sum fun l => CP.sum fun j =>
    ((CP.factor ht (hc l) S).mul (he l j).conjugate).mul (CP.replaced (hc l) (col l ∘ v) j)

theorem scalar_graph {a b : ℕ} {f : RealSpace a → RealSpace b} (hf : ∀ i, Scalar (fun z => f z i)) :
    ∃ D, Signs (mapGraph univ f) D := by
  have he := Described.all fun i => hf i (Copy.left a b) (Tuple.copy (Copy.right a b) i)
  exact he.of_iff fun _ => by simp only [mem_univ,true_and,funext_iff]

namespace Data

variable (S : Data k n d)

def form (z : RealSpace (k+ambient n)) := (S.fiber (initial z)).omega (suffix z)

@[simp] theorem form_at (t : RealSpace k) (x : Ambient n) : S.form (Fin.append t x) = (S.fiber t).omega x := by
  rw [form,initial_append,suffix_append]

theorem coefficients (i : Fin 2) : ∃ D, Signs (mapGraph univ (Cycles.coefficients S.form (coord i))) D :=
  scalar_graph fun j => CP.omega (Tuple.copy (Copy.left k (ambient n))) (Tuple.copy (Copy.right k (ambient n))) S
    (Cycles.frame _ ∘ (rowIndex n _).symm j) i

end Data

end Coeff

end
end SharpPeriods.Cyclic
