module

public import PeriodTemplates.Language

@[expose] public section

/-!
# Effective sharp cell decomposition for the integral language
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Templates

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Volumes Counts

variable {K : ℕ → ℕ} {B L : Assignment} {G : ℕ → ℕ}

def Estimates (B : Assignment) (G : ℕ → ℕ) {b a m N r : ℕ} (Z : Family b a m N r) (F : ℕ) :=
  B (b+1) Z.graph F Z.degree ∧ B b Z.locus F Z.degree ∧
  ∀ (p : RPoly (b+1)) (d : ℕ), p.totalDegree ≤ d →
    b₀ (polynomialZeros Z.admissible Z.output p) ≤ (↑((Z.degree+d+2)^G F) : ℕ∞)

def Results (B : Assignment) (G K : ℕ → ℕ) : Prop :=
  Primrec (G ∘ K) ∧
  (∀ b a m N r (Z : Family b a m N r), Z.Price (K N) ∧ Estimates B G Z (max (K N) (b+a+r))) ∧
    ∀ b a m N (Z : Family b a m N 0), Estimates B G Z (K N)

theorem results (hs : Reduct.Sharp L B G) (hp : Primrec K)
    (hu : ∀ N, upper 255 N ≤ K N) (hi : ∀ n X F D, Integrals K n X F D → L n X F D) :
    Results B G K := by
  have ht (b a m N r) (Z : Family b a m N r) : Estimates B G Z (max (K N) (b+a+r)) := by
    have hg := hs.keep _ _ _ _ (Cost.atom (hi _ _ _ _ (.graph Z)))
    have hd := hs.keep _ _ _ _ (Cost.atom (hi _ _ _ _ (.locus Z)))
    exact ⟨hg,hd,fun p _ h => polynomial_zero_bound hs hg p h⟩
  refine ⟨hs.primitive.comp hp,fun _ _ _ _ _ Z => ⟨Z.price (hu _),ht _ _ _ _ _ Z⟩,?_⟩
  intro b a m N Z
  have hx := ht _ _ _ _ _ Z
  have hy := Z.dimension
  have hN := (ascend 255 N).trans (hu N)
  rwa [max_eq_left (show b+a+0 ≤ K N by omega)] at hx

def Conclusion (L : Assignment) (K : ℕ → ℕ) :=
  Effective L ∧ ∃ B G, Reduct.Sharp L B G ∧ Results B G K

theorem sharp (hp : Primrec K) (hu : ∀ N, upper 255 N ≤ K N)
    (hL : Bounded L) (hi : ∀ n X F D, Integrals K n X F D → L n X F D) : Conclusion L K := by
  obtain ⟨he,B,G,hs⟩ := hL.sharp
  exact ⟨he,B,G,hs,results hs hp hu hi⟩

theorem all_integrals (hp : Primrec K) (hu : ∀ N, upper 255 N ≤ K N) :
    Conclusion (Integrals K) K := sharp hp hu (bounded_integrals hu) fun _ _ _ _ h => h

def Claims : Prop :=
  Conclusion (Integrals periodFormat) periodFormat ∧
    Conclusion (Integrals (upper 255)) (upper 255)

theorem verified : Claims :=
  ⟨all_integrals periodFormat_primrec (fun _ => Counts.budget (by omega)),
    all_integrals (upper_pr _) fun _ => le_rfl⟩

end SharpPeriods.Templates
