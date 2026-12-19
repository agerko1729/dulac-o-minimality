module

public import PeriodAlteration.Cost
public import PeriodPacking.Compact

@[expose] public section

/-!
# Finite models on ball domains with local dominance
-/

namespace SharpPeriods.Packing

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Compact lifting and the polynomial data of projective labels
-/

section ProjectiveParts

open SharpLN.LN Boxes AlgebraicChart Horizontal Metric

variable {n r j b d : ℕ} {P : CPoly n} {B : Ordinary n r}

structure RawChart.Small (W : RawChart j) (b : ℕ) : Prop where
  ambient : W.n+W.a ≤ b
  eqs : ∀ i, CoeffBound (W.eqs i) b
  num : ∀ i, CoeffBound (W.map i).num b
  den : ∀ i, CoeffBound (W.map i).den b

theorem RawChart.Small.degrees {W : RawChart j} (h : W.Small b) : degreeBound W.map b :=
  fun i => ⟨(h.num i).1,(h.den i).1⟩

theorem RawChart.Small.mono {W : RawChart j} (h : W.Small b) (he : b ≤ d) : W.Small d :=
  ⟨h.ambient.trans he,fun i => (h.eqs i).mono he,fun i => (h.num i).mono he,fun i => (h.den i).mono he⟩

def source (W : Alteration.Projective.Window P) : RawChart n := ⟨n,W.a,W.V.eqs,W.map⟩

def sources (A : Alteration.Projective.Atlas P) (i : Fin A.count) : RawChart n := source (A.W i)

theorem source_bound {W : Alteration.Projective.Window P} (h : W.B.A.Small b) : (source W).Small b :=
  ⟨h.ambient,fun i => coeff_of_size (h.equations i),fun i => coeff_of_size (W.map_size h i).1,
    fun i => coeff_of_size (W.map_size h i).2⟩

theorem sources_bound {A : Alteration.Projective.Atlas P} (h : A.Small d) (i : Fin A.count) :
    (sources A i).Small (Alteration.Bounds.atlasRate n d) :=
  source_bound (h.window i)

/-- A generic assembly from a projective cover. Arbitrary extra local
conditions on the window are retained. -/
theorem projective_covers {A : Alteration.Projective.Atlas P}
    {E : ∀ i, (sources A i).Window B → Prop} (hp : ∀ x ∈ B.base, MvPolynomial.eval x P ≠ 0)
    (hv : ∀ i x, x ∈ (A.W i).V.part → ∃ v : (sources A i).Window B, E i v ∧ v.D.center = x) :
    ∀ᶠ T : ℕ in atTop, CoversBy (sources A) B E T := by
  refine compact_covers (fun i => (A.W i).K) (fun i => (A.W i).B.compact)
    (fun i y hy => hv i y ((A.W i).B.part hy)) ?_
  intro x hx
  obtain ⟨i,y,⟨hy,hg⟩,he⟩ := A.cover x (hp x hx)
  exact ⟨i,y,hy,⟨hg.1.2,hg.2⟩,he⟩

end ProjectiveParts

/-!
## Finite models on ball domains with local dominance
-/

section ShapedParts

open SharpLN.LN Boxes AlgebraicChart Horizontal Metric

variable {n r j b d : ℕ} {P : CPoly n}

namespace RawChart

variable {W : RawChart j} {B : Ordinary j r}

/-- The extra requirements used when quantifying over a bounded number
of scalar coefficients. Dominance is local at every good point. -/
structure Window.Shape (v : W.Window B) (b : ℕ) : Prop where
  domain : ∃ R : ℝ, 0 < R ∧ v.A.domain = ball v.D.center R
  dominant : ∀ x ∈ v.A.good, ∀ U ∈ 𝓝 x, (interior (point v.P.map '' (U ∩ v.A.good))).Nonempty
  rows : v.l ≤ b
  frame : ∀ i, degreeBound (v.P.rows i) b
  left : ∀ i p, degreeBound (v.P.left i p) b

theorem Window.Shape.mono {v : W.Window B} (h : v.Shape b) (he : b ≤ d) : v.Shape d :=
  ⟨h.domain,h.dominant,h.rows.trans he,fun i j => ⟨(h.frame i j).1.trans he,(h.frame i j).2.trans he⟩,
    fun i p j => ⟨(h.left i p j).1.trans he,(h.left i p j).2.trans he⟩⟩

theorem model_window {A : Affine W.n W.a} {l : ℕ} {x : Space (W.n+W.a)} {R : ℝ}
    (hR : 0 < R) (hd : A.domain = ball x R) (hx : x ∈ A.part) (he : A.eqs = W.eqs)
    (M : A.Model B l) (hm : M.map = W.map) (hc : M.Circles)
    (hdom : ∀ y ∈ A.good, ∀ U ∈ 𝓝 y, (interior (point M.map '' (U ∩ A.good))).Nonempty)
    (hl : l ≤ b) (hf : ∀ i, degreeBound (M.rows i) b)
    (ha : ∀ i p, degreeBound (M.left i p) b) :
    ∃ v : W.Window B, v.Shape b ∧ v.D.center = x := by
  obtain ⟨D,hD⟩ := A.disc_exists hx
  exact ⟨⟨l,A,M,D,he,hm,hc⟩,⟨⟨R,hR,by change A.domain = ball D.center R; rwa [hD]⟩,hdom,hl,hf,ha⟩,hD⟩

end RawChart

/-- The coefficient count and discrete parameters are fixed prior to
choosing the bound for inverse denominators and lift neighborhoods. -/
theorem projective {B : Ordinary n r} (hP : P ≠ 0) (hd : P.totalDegree ≤ d)
    (hp : ∀ x ∈ B.base, MvPolynomial.eval x P ≠ 0)
    (hl : ∀ A : Alteration.Projective.Atlas P, A.Small d →
      ∀ i x, x ∈ (A.W i).V.part → ∃ v : (sources A i).Window B, v.Shape b ∧ v.D.center = x) :
    ∃ t ≤ Alteration.Bounds.atlasRate n d, ∃ W : Fin t → RawChart n,
      (∀ i, (W i).Small (Alteration.Bounds.atlasRate n d)) ∧
      ∀ᶠ T : ℕ in atTop, CoversBy W B (fun _ v => v.Shape b) T := by
  obtain ⟨A,h⟩ := Alteration.Projective.effective_atlas hP hd
  exact ⟨A.count,h.count,sources A,sources_bound h,projective_covers hp (hl A h)⟩

end ShapedParts

end
end SharpPeriods.Packing
