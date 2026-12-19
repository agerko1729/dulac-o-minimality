module

public import PeriodCycles.Parameters

@[expose] public section

/-!
# Polynomial maps and polynomial forms

Explicit polynomial families supply all the fiber regularity
hypotheses. The degree formula also allows a better slot
degree for each map than its total degree.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Volumes Boxes MvPolynomial

namespace Polynomial

variable {a n m d e : ℕ} {ι : Type*} [Fintype ι] {W : Set (RealSpace a)}

theorem nonnegative {f : ι → RealSpace n → ℝ} (h : ∀ i, Rep (f i) d) :
    Signs {x | ∀ i, 0 ≤ f i x} (max d (Fintype.card ι)) := by
  classical
  choose p hp he using h
  let q (i : ι) := -p i
  refine ⟨Finset.univ.image q,?_,Finset.card_image_le.trans (le_max_right _ _),?_⟩
  · intro x y hxy
    apply forall_congr'
    intro i
    have hh := hxy (q i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    simpa only [q,eval_neg,he,neg_pos,not_lt] using hh.not
  · rintro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    simpa only [q,totalDegree_neg] using (hp i).trans (le_max_left _ _)

theorem bary_rep (i : Fin (n+1)) : Rep (fun x : RealSpace n => bary x i) 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [bary,Fin.cons_zero] using (Rep.const 1 1).sub (Rep.sum (fun j : Fin n => Rep.var j))
  · simpa only [bary,Fin.cons_succ] using Rep.var j

theorem simplex_signs (n : ℕ) : Signs (simplex n) (n+1) := by
  have he : {x : RealSpace n | ∀ i, 0 ≤ bary x i} = simplex n := by
    ext x
    simp [bary,Fin.forall_fin_succ,simplex,and_comm]
  simpa only [he,Fintype.card_fin,max_eq_right (by omega : 1 ≤ n+1)] using nonnegative (bary_rep (n := n))

theorem poly_continuous {f : RealSpace n → ℝ} (h : Rep f d) : Continuous f := by
  obtain ⟨p,_,he⟩ := h
  rw [← funext he]
  exact p.continuous_eval

theorem fiber_signs {g : RealSpace n → RealSpace m} (h : ∀ i, Rep (fun x => g x i) d) :
    Signs (mapGraph (simplex n) g) (n+1+2*max 1 d) := by
  have hu := Tests.pull (simplex_signs n) (Copy.left n m)
  have hg (i : Fin m) : Rep (fun z : RealSpace (n+m) => g (initial z) i) (max 1 d) := by
    simpa only [Function.comp_def,mul_one] using
      substitute ((Copy.left n m).poly le_rfl) ((h i).mono (le_max_right 1 d))
  have he := Tests.equations (fun i => (Rep.coordinate (Copy.right n m) i).mono (le_max_left 1 d))
    hg (le_max_left _ _)
  have hh : mapGraph (simplex n) g = initial ⁻¹' simplex n ∩
      {z | ∀ i, suffix z i = g (initial z) i} := by ext z; exact and_congr_right (fun _ => funext_iff)
  rw [hh]
  exact hu.inter he

theorem left {f : RealSpace (a+n) → ℝ} (h : Rep f d) (x : RealSpace n) :
    Rep (fun t => f (Fin.append t x)) d := by
  have ht : PolyMap (fun t : RealSpace a => t) 1 := ⟨X,fun _ => by simp,fun _ _ => by simp⟩
  have hx : PolyMap (fun _ : RealSpace a => x) 1 :=
    ⟨fun i => C (x i),fun _ => by simp,fun _ _ => by simp⟩
  simpa only [Function.comp_def,mul_one] using substitute (ht.append hx) h

theorem right {f : RealSpace (a+n) → ℝ} (h : Rep f d) (t : RealSpace a) :
    Rep (fun x => f (Fin.append t x)) d := by
  have ht : PolyMap (fun _ : RealSpace n => t) 1 :=
    ⟨fun i => C (t i),fun _ => by simp,fun _ _ => by simp⟩
  have hx : PolyMap (fun x : RealSpace n => x) 1 := ⟨X,fun _ => by simp,fun _ _ => by simp⟩
  simpa only [Function.comp_def,mul_one] using substitute (ht.append hx) h

/-- A polynomial form is a finite sum of constant alternating
forms with polynomial coefficients. -/
def polynomialForm (p : ι → RPoly (a+m)) (v : ι → Form n m ℂ) (t : RealSpace a) (y : RealSpace m) :
    Form n m ℂ := ∑ i, eval (Fin.append t y) (p i) • v i

theorem polynomialForm_continuous (p : ι → RPoly (a+m)) (v : ι → Form n m ℂ) (t : RealSpace a) :
    Continuous (polynomialForm p v t) := by
  apply continuous_finsetSum
  intro i _
  exact (poly_continuous (right ⟨p i,le_rfl,fun _ => rfl⟩ t)).smul continuous_const

def withForm (g : RealSpace a → RealSpace n → RealSpace m)
    (hg : ∀ t ∈ W, ∃ h, Signs (mapGraph (simplex n) (g t)) h)
    (hc : ∀ t ∈ W, ContinuousOn (g t) (simplex n))
    (hd : ∀ x ∈ simplex n, ∀ i, On W (fun t => g t x i) d)
    (p : ι → RPoly (a+m)) (v : ι → Form n m ℂ) (hp : ∀ i, (p i).totalDegree ≤ e) :
    Chart W n m d (e * max 1 d) where
  sigma := g
  omega := polynomialForm p v
  semialgebraic := hg
  continuous := hc
  regular t _ := (polynomialForm_continuous p v t).continuousOn
  mapDegree := hd
  formDegree x hx J s := by
    have hu (j : Fin (a+m)) : On W (fun t => Fin.append t (g t x) j) (max 1 d) := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [Fin.append_left] using On.global (W := W) ((Rep.var j).mono (le_max_left 1 d))
      · simpa only [Fin.append_right] using (hd x hx j).mono (le_max_right 1 d)
    have hv (i : ι) : On W (fun t => eval (Fin.append t (g t x)) (p i)) (e * max 1 d) :=
      On.comp hu ⟨p i,hp i,fun _ => rfl⟩
    refine (On.sum (fun i => (hv i).scale (coord s (v i (frame m ∘ J))))).congr (fun t _ => ?_)
    simp [polynomialForm,-Complex.real_smul,mul_comm]

def ofPolynomial (W : Set (RealSpace a)) (f : RealSpace (a+n) → RealSpace m)
    (hf : ∀ j, Rep (fun z => f z j) d) (p : ι → RPoly (a+m)) (v : ι → Form n m ℂ)
    (hp : ∀ i, (p i).totalDegree ≤ e) : Chart W n m d (e * max 1 d) :=
  withForm (Jet.slice f) (fun t _ => ⟨_,fiber_signs (fun j => right (hf j) t)⟩)
    (fun t _ => (continuous_pi (fun j => poly_continuous (right (hf j) t))).continuousOn)
    (fun x _ j => On.global (left (hf j) x)) p v hp

end Polynomial

end SharpPeriods.Cycles
