module

public import PeriodCyclic.Fermat

@[expose] public section

/-!
# The positive nonsingular parameters and the integral language
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Cyclic hypersurfaces over polynomial parameter families
-/

section Data

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes MeasureTheory MvPolynomial

abbrev Fam (k n : ℕ) := P (n+1) (RPoly k)

def pole (n d : ℕ) := 2*d+3*(n+1)

theorem pole_pos (n d : ℕ) : 0 < pole n d := by unfold pole; omega

/-- In homogeneous coordinates `[Z : Y]` the equation of a fiber is
`Z^(2*M) = den(Y₀², …, Yₙ²)` with `M = pole n d`. -/
structure Data (k n d : ℕ) where
  num : Fam k n
  den : Fam k n
  small : num.IsHomogeneous d
  large : den.IsHomogeneous (pole n d)

variable {k n d : ℕ}

def atSlot (t : RealSpace k) : Fam k n →+* RPoly (n+1) := MvPolynomial.map (eval t)

def plug (t : RealSpace k) (x : RealSpace (n+1)) : Fam k n →+* ℝ := (eval x).comp (atSlot t)

@[simp] theorem plug_C (t : RealSpace k) (x : RealSpace (n+1)) (b : RPoly k) :
    plug t x (C b) = eval t b := by simp [plug,atSlot]

@[simp] theorem plug_X (t : RealSpace k) (x : RealSpace (n+1)) (i : Fin (n+1)) :
    plug t x (X i) = x i := by simp [plug,atSlot]

theorem plug_fermat (t : RealSpace k) (x : RealSpace (n+1)) :
    plug t x (fermat n d (RPoly k)) = ∑ i, x i^d := by
  simp only [fermat,map_sum,map_pow,plug_X]

theorem plug_mass (t : RealSpace k) (x : RealSpace n) : plug t (bary x) (fermat n 1 (RPoly k)) = 1 := by
  simp only [plug_fermat,pow_one,bary,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sub_add_cancel]

theorem plug_continuous {Y : Type*} [TopologicalSpace Y] {t : Y → RealSpace k} {x : Y → RealSpace (n+1)}
    (ht : Continuous t) (hx : Continuous x) (p : Fam k n) : Continuous (fun z => plug (t z) (x z) p) := by
  induction p using MvPolynomial.induction_on with
  | C b => simp only [plug_C]; exact (continuous_eval b).comp ht
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,plug_X]; exact hp.mul ((continuous_apply i).comp hx)

def roots (x : RealSpace n) := ∏ i : Fin (n+1), Real.sqrt (bary x i)

theorem roots_continuous (n : ℕ) : Continuous (roots (n := n)) :=
  continuous_finsetProd _ (fun i _ => ((continuous_apply i).comp (Converse.bary_cont n)).sqrt)

namespace Data

variable (S : Data k n d) (t : RealSpace k)

def discriminant := disc (pole n d) S.den

def good : Set (RealSpace k) := {t | eval t S.discriminant ≠ 0 ∧ ∀ x ∈ simplex n, 0 < plug t (bary x) S.den}

def density (x : RealSpace n) := roots x * plug t (bary x) S.num / Real.sqrt (plug t (bary x) S.den)

def value := ∫ x in simplex n, S.density t x

theorem density_continuous (h : ∀ x ∈ simplex n, 0 < plug t (bary x) S.den) :
    ContinuousOn (S.density t) (simplex n) :=
  ((roots_continuous n).mul (plug_continuous continuous_const (Converse.bary_cont n) S.num)).continuousOn.div
    (plug_continuous continuous_const (Converse.bary_cont n) S.den).sqrt.continuousOn (fun x hx => (Real.sqrt_pos.mpr (h x hx)).ne')

theorem integrable (h : t ∈ S.good) : IntegrableOn (S.density t) (simplex n) :=
  (S.density_continuous t h.2).integrableOn_compact (compact_simplex n)

end Data

def Values (L : Assignment) : Prop :=
  ∀ k n d, 0 < n → ∀ S : Data k n d, Converse.Def L (Volumes.graph S.good S.value)

end Data

/-!
## Homogenizing parameters and labels on barycentric coordinates
-/

section Rep

open SharpLN.LN Boxes Cycles Volumes MeasureTheory MvPolynomial
open scoped Classical

variable {k n d e : ℕ}

def Hom (f : RealSpace k → RealSpace n → ℝ) (d : ℕ) :=
  ∃ p : Fam k n, p.IsHomogeneous d ∧ ∀ t x, plug t (bary x) p = f t x

namespace Hom

variable {f g : RealSpace k → RealSpace n → ℝ}

theorem param (p : RPoly k) : Hom (fun t (_ : RealSpace n) => eval t p) 0 :=
  ⟨C p,isHomogeneous_C _ _,fun t x => plug_C t (bary x) p⟩

theorem const (c : ℝ) : Hom (fun (_ : RealSpace k) (_ : RealSpace n) => c) 0 := by
  simpa only [eval_C] using param (n := n) (C c : RPoly k)

theorem var (i : Fin k) : Hom (fun t (_ : RealSpace n) => t i) 0 := by
  simpa only [eval_X] using param (n := n) (X i)

theorem base (i : Fin (n+1)) : Hom (fun (_ : RealSpace k) x => bary x i) 1 :=
  ⟨X i,isHomogeneous_X _ _,fun t x => plug_X t (bary x) i⟩

theorem mono (h : Hom f d) (he : d ≤ e) : Hom f e := by
  obtain ⟨p,hp,hv⟩ := h
  let q := fermat n 1 (RPoly k)
  have hq : q.IsHomogeneous 1 := fermat_hom
  refine ⟨p*q^(e-d),?_,fun t x => ?_⟩
  · simpa only [one_mul,Nat.add_sub_of_le he] using hp.mul (hq.pow (e-d))
  · simp only [map_mul,map_pow,hv,q,plug_mass,one_pow,mul_one]

theorem mul (hf : Hom f d) (hg : Hom g e) : Hom (fun t x => f t x*g t x) (d+e) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,ht⟩ := hg
  exact ⟨p*q,hp.mul hq,fun t x => by rw [map_mul,he,ht]⟩

theorem add (hf : Hom f d) (hg : Hom g d) : Hom (fun t x => f t x+g t x) d := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,ht⟩ := hg
  exact ⟨p+q,hp.add hq,fun t x => by rw [map_add,he,ht]⟩

theorem sq (hf : Hom f d) : Hom (fun t x => (f t x)^2) (2*d) := by
  simpa only [pow_two,two_mul] using hf.mul hf

theorem product {I : Type*} [Fintype I] {d : I → ℕ} {f : I → RealSpace k → RealSpace n → ℝ}
    (hf : ∀ i, Hom (f i) (d i)) : Hom (fun t x => ∏ i, f i t x) (∑ i, d i) := by
  choose p hp hv using hf
  exact ⟨∏ i, p i,IsHomogeneous.prod _ _ _ (fun i _ => hp i),fun t x => by simp only [map_prod,hv]⟩

theorem polynomial {m : ℕ} {y : RealSpace k → RealSpace n → RealSpace m} (p : RPoly m)
    (hy : ∀ i, ∃ d, Hom (fun t x => y t x i) d) : ∃ d, Hom (fun t x => eval (y t x) p) d := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact ⟨0,const c⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    simp only [eval_add]
    exact ⟨max u v,(hu.mono (le_max_left ..)).add (hv.mono (le_max_right ..))⟩
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hy i
    simp only [eval_mul,eval_X]
    exact ⟨u+v,hu.mul hv⟩

theorem lifted (p : RPoly (k+n)) : ∃ d, Hom (fun (z : RealSpace (k+2)) x =>
    eval (Fin.append (Fin.init (Fin.init z)) x) p) d := by
  apply polynomial
  intro i
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact ⟨0,var i.castSucc.castSucc⟩
  | right i =>
    simp only [Fin.append_right]
    exact ⟨1,by simpa only [bary,Fin.cons_succ] using base (k := k+2) i.succ⟩

end Hom

end Rep

/-!
## The positive nonsingular parameters and the integral language
-/

section Graph

open SharpLN.LN SharpLN.Filtration Boxes Cycles Volumes MeasureTheory MvPolynomial
open Stokes.Description
open Converse (Scalar Def)

variable {m k n d : ℕ}

theorem eval_poly (p : RPoly k) {u : RealSpace m → RealSpace k} (h : Tuple u) :
    Poly (fun z => eval (u z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact Poly.const c
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval_mul,eval_X]; exact hp.mul (h i)

theorem plug_poly {t : RealSpace m → RealSpace k} {x : RealSpace m → RealSpace (n+1)}
    (ht : Tuple t) (hx : Tuple x) (p : Fam k n) : Poly (fun z => plug (t z) (x z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [plug_C]; exact eval_poly c ht
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,plug_X]; exact hp.mul (hx i)

namespace Data

variable (S : Data k n d)

theorem domain : Described (· ∈ S.good) := by
  have hh : Described (fun t => ∃ x ∈ simplex n, plug t (bary x) S.den ≤ 0) :=
    Described.ex fun hu hv => (Converse.simplex_described hv).both
      ((plug_poly (Tuple.copy hu) (Converse.bary_poly hv) S.den).le (Poly.const 0))
  have hz := (eval_poly S.discriminant (Tuple.copy (Copy.refl k))).eqv (Poly.const 0)
  exact (hz.neg.both hh.neg).of_iff fun _ => by simp only [good,mem_ofPred_eq,id_eq,not_exists,not_and,not_le]

theorem kernel : ∃ E, Signs (familyGraph (fun _ => simplex n) S.density) E := by
  let t : RealSpace (k+(n+1)) → RealSpace k := initial
  let y : RealSpace (k+(n+1)) → RealSpace (n+1) := suffix
  have ht : Copy t := Copy.left _ _
  have hy : Copy y := Copy.right _ _
  have hx := (Copy.init n).comp hy
  have hb := Converse.bary_poly (Tuple.copy hx)
  have hu := Scalar.product fun i => (Scalar.poly (hb i)).sqrt
  have hn := Scalar.poly (plug_poly (Tuple.copy ht) hb S.num)
  have hd := Scalar.poly (plug_poly (Tuple.copy ht) hb S.den)
  have he : Scalar (fun z => S.density (t z) (Fin.init (y z))) := (hu.mul hn).div hd.sqrt
  exact (Converse.simplex_described (Tuple.copy hx)).both (he (Copy.refl _) (Tuple.copy hy (Fin.last n)))

theorem included {L : Assignment} (h : Converse.Integrals L) : Def L (Volumes.graph S.good S.value) := by
  have hv := (h k n _ _ _ S.kernel.choose_spec).1
  have hw := (Def.signs L S.domain.choose_spec).copy (Copy.init k)
  have he : Volumes.graph S.good S.value = Fin.init ⁻¹' S.good ∩
      Volumes.graph (convergence (fun _ => simplex n) S.density) (Volumes.value (fun _ => simplex n) S.density) := by
    ext z
    exact and_congr_right fun hz => (and_iff_right (S.integrable _ hz)).symm
  rw [he]
  exact hw.inter hv

end Data

theorem values_of_integrals {L : Assignment} (h : Converse.Integrals L) : Values L :=
  fun _ _ _ _ S => S.included h

end Graph

end
end SharpPeriods.Cyclic
