module

public import DulacOmin.FamiliesDefinable
public import DulacOmin.FamiliesSlope

@[expose] public section

/-!
# Definability of derivatives

Projection and complement express the two positive neighborhood
quantifiers in the slope test. Testing all directions recovers the
graph of the derivative without assuming o-minimality.
-/

noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Interior.Bridge
namespace DulacOmin

variable {X Y A : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom}

theorem Definable.eventuallyPos {P : X × ℝ → Prop} (hp : Definable T {w | P w}) :
    Definable T {x | ∀ᶠ ε in 𝓝[>] (0 : ℝ), P (x, ε)} := by
  let k := DefMap.var (T := T) (X := (X × ℝ) × ℝ)
  have h : Definable T {w : (X × ℝ) × ℝ | w.2 ∈ Ioo 0 w.1.2 → P (w.1.1, w.2)} :=
    ((k.snd.test .positive).inter (k.snd.less k.fst.snd)).imp
      ((k.fst.fst.pair k.snd).test hp)
  have hr : Definable T {w : X × ℝ | 0 < w.2 ∧ ∀ t ∈ Ioo 0 w.2, P (w.1, t)} :=
    (Definable.positive.pull (ContinuousLinearMap.snd ℝ X ℝ)).inter h.every
  have he : {x | ∀ᶠ ε in 𝓝[>] (0 : ℝ), P (x, ε)} =
      {x | ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ioo 0 d, P (x, t)} := by
    ext x
    exact mem_nhdsGT_iff_exists_Ioo_subset
  rw [he]
  exact hr.ex

theorem Definable.slope_test {s : Set (X × Y)} (hs : Definable T s)
    {x v : A → X} {b : A → Y} {ε t : A → ℝ}
    (hx : DefMap T univ x) (hv : DefMap T univ v) (hb : DefMap T univ b)
    (he : DefMap T univ ε) (ht : DefMap T univ t) :
    Definable T {z | slopeTest s (x z) (v z) (b z) (ε z) (t z)} := by
  let k := DefMap.var (T := T) (X := A × Y × Y)
  have h₁ := ((k.fst.map hx).pair k.snd.fst).test hs
  have h₂ := ((k.fst.map (hx.add (ht.smul hv))).pair
    (k.snd.fst.add ((k.fst.map ht).smul k.snd.snd))).test hs
  have h₃ := (k.snd.snd.sub (k.fst.map hb)).quad.less (k.fst.map he)
  exact (h₁.inter (h₂.inter h₃)).ex

theorem DefMap.derivative {U : Set X} {f : X → Y} (hf : DefMap T U f)
    (ho : IsOpen U) (hd : ∀ x ∈ U, DifferentiableAt ℝ f x) :
    DefMap T U (fderiv ℝ f) := by
  let E := X × (X →L[ℝ] Y)
  let k := DefMap.var (T := T) (X := ((E × X) × ℝ) × ℝ)
  let d := k.fst.fst
  have hs := hf.graph.slope_test d.fst.fst d.snd (d.fst.snd.eval d.snd) k.fst.snd k.snd
  have ht : Definable T {w : E | ∀ v : X,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
        slopeTest (graphOn U f) w.1 v (w.2 v) ε t} := hs.eventuallyPos.eventuallyPos.every
  have he : graphOn U (fderiv ℝ f) = {w : E | w.1 ∈ U} ∩ {w : E | ∀ v : X,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
        slopeTest (graphOn U f) w.1 v (w.2 v) ε t} := by
    ext w
    constructor
    · rintro ⟨hu, h⟩
      exact ⟨hu, fun v => (slopeTest_iff ho hu (hd _ hu) v _).mpr (DFunLike.congr_fun h v)⟩
    rintro ⟨hu, h⟩
    exact ⟨hu, ContinuousLinearMap.ext fun v => (slopeTest_iff ho hu (hd _ hu) v _).mp (h v)⟩
  rw [DefMap, he]
  exact (hf.domain.pull (ContinuousLinearMap.fst ℝ _ _)).inter ht

end DulacOmin
