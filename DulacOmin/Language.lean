module

public import Hilbert16.Interior.BridgeArithmetic

@[expose] public section

/-!
# The common expansion

Use the geometric definition of a real structure. Name the zero loci of all
total analytic maps represented over `T`. Close under Boolean operations and
linear images and inverse images. Images include existential projection, so
this definition includes arbitrary quantifier alternations. Real parameters
are allowed in the generators. Vector-valued maps and finite-dimensional
ambient spaces let us change coordinates without changing the language.
-/

noncomputable section

open Set Hilbert16.Interior.Bridge

namespace DulacOmin

def graphOn {X Y : Type} (U : Set X) (f : X → Y) : Set (X × Y) :=
  {z | z.1 ∈ U ∧ f z.1 = z.2}

inductive Definable (T : Set Atom) :
    {X : Type} → [NormedAddCommGroup X] → [NormedSpace ℝ X] →
      [FiniteDimensional ℝ X] → Set X → Prop
  | zeros {X Y : Type}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      {f : X → Y} (ha : AnalyticOnNhd ℝ f univ) (hc : Code T univ f) :
      Definable T {x | f x = 0}
  | compl {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {s : Set X} (hs : Definable T s) : Definable T sᶜ
  | inter {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {s t : Set X} (hs : Definable T s) (ht : Definable T t) : Definable T (s ∩ t)
  | image {X Y : Type}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      {s : Set X} (hs : Definable T s) (L : X →L[ℝ] Y) : Definable T (L '' s)
  | pull {X Y : Type}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      {s : Set X} (hs : Definable T s) (L : Y →L[ℝ] X) : Definable T (L ⁻¹' s)

namespace Definable

variable {T : Set Atom} {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem full : Definable T (univ : Set X) := by
  have h : Definable T {_x : X | (0 : ℝ) = 0} :=
    .zeros (fun _ _ => analyticAt_const) (Code.const (0 : ℝ))
  simpa using h

theorem empty : Definable T (∅ : Set X) := by
  simpa only [compl_univ] using (full (X := X) (T := T)).compl

theorem union {s t : Set X} (hs : Definable T s) (ht : Definable T t) :
    Definable T (s ∪ t) := by
  simpa only [← Set.compl_union, compl_compl] using (hs.compl.inter ht.compl).compl

theorem graph {f : X → Y} (ha : AnalyticOnNhd ℝ f univ) (hc : Code T univ f) :
    Definable T (graphOn univ f) := by
  let L := ContinuousLinearMap.fst ℝ X Y
  let R := ContinuousLinearMap.snd ℝ X Y
  have h : Definable T {z : X × Y | f z.1 - z.2 = 0} :=
    .zeros (fun z _ => ((ha _ (mem_univ _)).comp (L.analyticAt z)).sub (R.analyticAt z))
      ((Code.first.map hc).sub Code.second)
  simpa only [graphOn, mem_univ, true_and, sub_eq_zero] using h

theorem range {f : X → Y} (ha : AnalyticOnNhd ℝ f univ) (hc : Code T univ f) :
    Definable T (Set.range f) := by
  let R := ContinuousLinearMap.snd ℝ X Y
  have he : R '' graphOn univ f = Set.range f := by
    ext y
    constructor
    · rintro ⟨⟨x,z⟩,⟨_,hz⟩,rfl⟩
      exact ⟨x,hz⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(x,f x),⟨mem_univ _,rfl⟩,rfl⟩
  rw [← he]
  exact (graph ha hc).image R

end Definable
end DulacOmin
