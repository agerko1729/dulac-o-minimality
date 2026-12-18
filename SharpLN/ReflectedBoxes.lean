module

public import SharpLN.BoxFamily
public import SharpLN.ReflectedChains
public import SharpLN.ChartData
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Exposing the state of a complex chain on a real box

Joining the chain with its reflection lets us use real and
imaginary parts of all state variables as real polynomial
outputs. Independent products with these enlarged graphs
therefore satisfy the same type of component estimate.
-/

namespace SharpLN.Annular.Rectangle

open LN Set MvPolynomial

set_option autoImplicit false

noncomputable section

variable {B D d s : ℕ} (U : Rectangle B)

abbrev sizes := fun _ : Fin 2 => U.length

def pairChains : ∀ i : Fin 2, Chain U.A U.l (U.sizes i) B :=
  ![U.chain,U.chain.reflect]

abbrev both (h : 3*B ≤ D) : Rectangle D where
  dim := U.dim
  length := Join.size U.sizes
  A := U.A
  l := U.l
  chain := Charts.widened (Join.chain U.sizes U.pairChains 0) h
  lo := U.lo
  hi := U.hi
  within := U.within

theorem both_length (h : 3*B ≤ D) : (U.both h).length = U.length+U.length := by
  change Join.size U.sizes = _
  simp [Join.size,Join.States,sizes,Fintype.card_sigma,two_mul]

theorem test_both (h : 3*B ≤ D) {f : U.states → ℝ} (hf : U.test d f) : (U.both h).test d f := by
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨Join.embed U.sizes 0 p,(Join.degree _ _ _).trans hp,fun x hx => ?_⟩
  exact (Join.onGraph_embed U.sizes U.pairChains 0 p _).trans (he _ hx)

def entry (x : U.states) (j : Fin U.length) := U.chain.val (complexify x) j

private theorem real_part (a : ℂ) :
    (1/2 : ℂ)*(a+star a) = (a.re : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

private theorem imag_part (a : ℂ) :
    (-Complex.I/2)*(a-star a) = (a.im : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

theorem test_parts (h : 3*B ≤ D) (j : Fin U.length) :
    (U.both h).test 1 (fun x => (U.entry x j).re) ∧
    (U.both h).test 1 (fun x => (U.entry x j).im) := by
  let p (i : Fin 2) : Poly (Fin U.dim) (Join.size U.sizes) := X (.inr (Join.index U.sizes i j))
  have he (x : U.states) (i : Fin 2) :
      onGraph (p i) (U.both h).chain.val (complexify x) = (U.pairChains i).val (complexify x) j := by
    change onGraph (p i) (Join.val U.sizes U.pairChains) (complexify x) = _
    simp [p,onGraph]
  have hzero (x : U.states) : onGraph (p 0) (U.both h).chain.val (complexify x) = U.entry x j :=
    he x 0
  have hone (x : U.states) : onGraph (p 1) (U.both h).chain.val (complexify x) = star (U.entry x j) := by
    have hs : star (complexify x) = complexify x := by ext i; simp [complexify]
    rw [he]
    change star (U.chain.val (star (complexify x)) j) = _
    rw [hs]
    rfl
  have h₀ : (p 0).totalDegree ≤ 1 := by simp [p]
  have h₁ : (p 1).totalDegree ≤ 1 := by simp [p]
  have hd (a : ℂ) (q : Poly (Fin U.dim) (Join.size U.sizes)) (hq : q.totalDegree ≤ 1) :
      (C a * q).totalDegree ≤ 1 := (totalDegree_mul _ _).trans (by simpa using hq)
  constructor
  · refine ⟨C (1/2 : ℂ) * (p 0 + p 1),hd _ _ ((totalDegree_add _ _).trans (max_le h₀ h₁)),?_⟩
    intro x _
    simp only [onGraph,eval_mul,eval_C,eval_add]
    exact (congrArg ((1/2 : ℂ)*·) (congrArg₂ (·+·) (hzero x) (hone x))).trans (real_part _)
  · refine ⟨C (-Complex.I/2) * (p 0 - p 1),hd _ _ ((totalDegree_sub _ _).trans (max_le h₀ h₁)),?_⟩
    intro x _
    simp only [onGraph,eval_mul,eval_C,eval_sub]
    exact (congrArg ((-Complex.I/2)*·) (congrArg₂ (·-·) (hzero x) (hone x))).trans (imag_part _)

end

end SharpLN.Annular.Rectangle
