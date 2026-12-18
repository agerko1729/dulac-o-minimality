module
public import OrdersFibre
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # First-order derivative tests with the parameters fixed -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Orders
set_option autoImplicit false

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Field L]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {F : A × ℝ → ℝ}

theorem Map.div {f g : A → ℝ} (hf : Map L f) (hg : Map L g) :
    Map L (fun x => f x / g x) := by
  let p := Map.var (L := L) (X := A × ℝ)
  let h := p.fst.map hg
  have hd := ((h.test .origin).inter (p.snd.test .origin)).union
    ((h.test .origin).compl.inter ((p.fst.map hf).eq (p.snd.mul h)))
  apply Map.of_relation
  convert hd using 1
  ext ⟨a,b⟩
  change f a / g a = b ↔ (g a = 0 ∧ b = 0) ∨ (g a ≠ 0 ∧ f a = b * g a)
  by_cases hn : g a = 0
  · simp [hn,eq_comm]
  simp [hn,div_eq_iff hn]

theorem Map.contSet (hF : Map L F) :
    Defined L {w : A × ℝ | ContinuousAt (fun t => F (w.1,t)) w.2} := by
  let t := Map.var (L := L) (X := ((A × ℝ) × ℝ) × ℝ)
  have h := (((t.fst.fst.fst.pair t.snd).map hF).sub (t.fst.fst.map hF)).abs_lt t.fst.snd
  let p := Map.var (L := L) (X := (A × ℝ) × ℝ)
  simp only [ContinuousAt,Metric.tendsto_nhds,Real.dist_eq]
  exact ((p.snd.test .positive).imp (h.local_test p.fst.snd)).every

theorem Map.derivative_test (hF : Map L F) :
    Defined L {w : (A × ℝ) × ℝ | HasDerivAt (fun t => F (w.1.1,t)) w.2 w.1.2} := by
  let Q := (A × ℝ) × ℝ
  let S := {w : (Q × ℝ) × ℝ | w.2 ≠ w.1.1.1.2 →
      |(F (w.1.1.1.1,w.2)-F w.1.1.1)/(w.2-w.1.1.1.2)-w.1.1.2| < w.1.2}
  have hs : Defined L S := by
    let k := Map.var (L := L) (X := (Q × ℝ) × ℝ)
    let z := k.fst.fst.fst
    let hd := (Map.div (((z.fst.pair k.snd).map hF).sub (z.map hF))
      (k.snd.sub z.snd)).sub k.fst.fst.snd
    have h : Defined L {w : (Q × ℝ) × ℝ | w.2 ≠ w.1.1.1.2 →
        0-w.1.2 < (F (w.1.1.1.1,w.2)-F w.1.1.1)/(w.2-w.1.1.1.2)-w.1.1.2 ∧
        (F (w.1.1.1.1,w.2)-F w.1.1.1)/(w.2-w.1.1.1.2)-w.1.1.2 < w.1.2} :=
      (k.snd.eq z.snd).compl.imp
      ((((Map.const (0:ℝ)).sub k.fst.snd).lt hd).inter (hd.lt k.fst.snd))
    simpa only [S,_root_.abs_lt,zero_sub] using h
  let k := Map.var (L := L) (X := Q × ℝ)
  have h := ((k.snd.test .positive).imp (hs.local_test k.fst.fst.snd)).every
  have he (a : A) (x b : ℝ) : HasDerivAt (fun t => F (a,t)) b x ↔
      ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝 x, t ≠ x → |(F (a,t)-F (a,x))/(t-x)-b| < ε := by
    rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
    simp only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff,Real.dist_eq,slope_def_field]
  simp only [he]
  exact h

def diffSet (F : A × ℝ → ℝ) : Set (A × ℝ) :=
  {w | DifferentiableAt ℝ (fun x => F (w.1,x)) w.2}

def dF (F : A × ℝ → ℝ) := fun w : A × ℝ => deriv (fun x => F (w.1,x)) w.2

theorem Map.diffSet (hF : Map L F) : Defined L (Orders.diffSet F) := by
  have he : Orders.diffSet F = {w : A × ℝ | ∃ b : ℝ, HasDerivAt (fun t => F (w.1,t)) b w.2} := by
    ext w
    exact ⟨fun h => ⟨_,h.hasDerivAt⟩,fun ⟨_,h⟩ => h.differentiableAt⟩
  rw [he]
  exact (Map.derivative_test hF).ex

theorem Map.dF (hF : Map L F) : Map L (Orders.dF F) := by
  let p := Map.var (L := L) (X := (A × ℝ) × ℝ)
  have he : Question.graph univ (Orders.dF F) = {w | HasDerivAt (fun t => F (w.1.1,t)) w.2 w.1.2} ∪
      {w | w.1 ∉ Orders.diffSet F ∧ w.2 = 0} := by
    ext ⟨w,b⟩
    simp only [Question.graph,mem_union,mem_ofPred_eq,mem_univ,true_and,Orders.dF,Orders.diffSet]
    constructor
    · rintro rfl
      by_cases h : DifferentiableAt ℝ (fun t => F (w.1,t)) w.2
      · exact .inl h.hasDerivAt
      exact .inr ⟨h,deriv_zero_of_not_differentiableAt h⟩
    rintro (h | ⟨h,rfl⟩)
    · exact h.deriv
    exact deriv_zero_of_not_differentiableAt h
  rw [Orders.Map,he]
  exact (Map.derivative_test hF).union ((p.fst.test (Map.diffSet hF)).compl.inter (p.snd.test .origin))

end Speissegger.Orders
