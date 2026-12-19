module

public import PeriodTriangulation.Realize
public import PeriodTriangulation.Induction

@[expose] public section

/-!
# Simultaneous Hardt triviality with uniform bounds

Triangulate the total fibers and make the relative
part and any additional semialgebraic subsets unions
of open faces. No compactness, smoothness, or
constant fiber type is required of the input.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open Transport SharpLN.Delineation

variable {a m N j : ℕ} {X : Type} [TopologicalSpace X] {I : Type} [Fintype I]
  {B : Bundle (RealSpace a) X} {W : Set (RealSpace a)} {F : Frame X m}
  {P : I → RealSpace a → Set X}

def slotsDepth (j m : ℕ) := depth (j+7) m

theorem slotsDepth_ge (j m : ℕ) : j ≤ slotsDepth j m := by unfold slotsDepth depth; omega

/-- A common triangulation of the given loci over a piece. -/
structure Labelled (F : Frame X m) (B : Bundle (RealSpace a) X) (P : I → RealSpace a → Set X)
    (W : Set (RealSpace a)) (N j : ℕ) where
  chart : Chart W m
  description : chart.Description N j
  product : Trivialization F B chart
  relative : chart.Respects (F.image B.boundary)
  preserves : ∀ i, chart.Respects (F.image (P i))

theorem hardt (hn : Fits N j (a+m)) (hI : Fits N j (Fintype.card I))
    (hB : Low N j (· ∈ F.incidence B.locus)) (hD : Low N j (· ∈ F.incidence B.boundary))
    (hP : ∀ i, Low N j (· ∈ F.incidence (P i))) :
    ∃ s : Finset (RPoly a), ListBound s (height N (slotsDepth j m)) ∧
      ∀ W, W.Nonempty → Uniform s W → Nonempty (Labelled F B P W N (slotsDepth j m)) := by
  let Q : Option (Option I) → RealSpace a → Set X
    | none => B.locus
    | some none => B.boundary
    | some (some i) => P i
  have hQ : ∀ i, Low N (j+6) (· ∈ F.image (Q i)) := by
    intro i
    apply packed_low _ hn
    rcases i with _ | (_ | i)
    · exact hB
    · exact hD
    · exact hP i
  have hc : Fits N (j+6) (Fintype.card (Option (Option I))) := by
    simp only [Fintype.card_option]
    exact ((hI.add (Fits.one N)).add (Fits.one N)).widen (by omega)
  obtain ⟨s,hs,h⟩ := atlas_sets (hn.widen (by omega : j ≤ j+6)) hc hQ
  refine ⟨s,hs,fun W hW hu => ?_⟩
  obtain ⟨C,⟨G⟩,he⟩ := h W hW hu
  obtain ⟨u,hu⟩ := hW
  exact ⟨⟨C,G,⟨⟨u,hu⟩,he none⟩,he (some none),fun i => he (some (some i))⟩⟩

/-- The answer vector gives a finite semialgebraic partition,
without individual charges for enumerating its Boolean formulas. -/
def signature (s : Finset (RPoly a)) (t : RealSpace a) (i : s) : Bool := decide (0 < MvPolynomial.eval t i.val)

def region (s : Finset (RPoly a)) (u : s → Bool) := {t | signature s t = u}

theorem signature_eq {s : Finset (RPoly a)} {x y : RealSpace a} :
    signature s x = signature s y ↔ Agrees s x y := by
  simp only [signature,funext_iff,decide_eq_decide]
  exact ⟨fun h p hp => h ⟨p,hp⟩,fun h i => h i.val i.2⟩

theorem region_uniform (s : Finset (RPoly a)) (u : s → Bool) : Uniform s (region s u) :=
  fun _ hx _ hy => signature_eq.mp (hx.trans hy.symm)

theorem region_cost {s : Finset (RPoly a)} (h : ListBound s (height N j)) (u : s → Bool) :
    Low N j (· ∈ region s u) :=
  ⟨s,fun x y he => by change signature s x = u ↔ signature s y = u; rw [signature_eq.mpr he],h⟩

theorem region_count {s : Finset (RPoly a)} (h : ListBound s (height N j)) :
    Fits N (j+1) (Fintype.card (s → Bool)) := by
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  exact ((Fits.two N).pow (show Fits N j s.card from h.card)).widen (by omega)

def HardtClaims : Prop :=
  ∀ (a m N : ℕ) (X : Type) (_ : TopologicalSpace X) (I : Type) (_ : Fintype I)
    (F : Frame X m) (B : Bundle (RealSpace a) X) (P : I → RealSpace a → Set X),
    a+m ≤ N → Fintype.card I ≤ N → Signs (F.incidence B.locus) N →
    Signs (F.incidence B.boundary) N → (∀ i, Signs (F.incidence (P i)) N) →
    let j := slotsDepth 0 m
    ∃ s : Finset (RPoly a), ListBound s (height N j) ∧ Fits N (j+1) (Fintype.card (s → Bool)) ∧
      ∀ u, (region s u).Nonempty → ∃ L : Labelled F B P (region s u) N j,
        ∃ e : ↥(region s u) × L.product.model ≃ₜ B.total (region s u),
          (∀ z, (e z).val.1 = z.1.val ∧
            F.map (e z).val.2 = L.product.realize (Fin.append z.1.val z.2.val) ∧
            (z.2.val ∈ unionFaces L.product.relative ↔ (e z).val.2 ∈ B.boundary z.1.val) ∧
            ∀ i, (z.2.val ∈ unionFaces (L.product.parts (P i)) ↔ (e z).val.2 ∈ P i z.1.val)) ∧
          Signs (mapGraph (box (region s u) L.product.model) L.product.realize) (height N (j+8))

theorem hardt_verified : HardtClaims := by
  intro a m N X _ I _ F B P hn hI hB hD hP j
  obtain ⟨s,hs,h⟩ := hardt (Fits.start hn) (Fits.start hI) (Low.of_signs hB (Fits.start le_rfl))
    (Low.of_signs hD (Fits.start le_rfl)) (fun i => Low.of_signs (hP i) (Fits.start le_rfl))
  refine ⟨s,hs,region_count hs,fun u hu => ?_⟩
  obtain ⟨L⟩ := h (region s u) hu (region_uniform s u)
  refine ⟨L,L.product.homeo,fun z => ?_,L.product.graph L.description (region_cost hs u)
    ((Fits.start hn).widen (Nat.zero_le _))⟩
  exact ⟨rfl,(L.product.realize_eq z.1 z.2).symm,L.product.preserves L.relative z.1 z.2,
    fun i => L.product.labels (P i) (L.preserves i) z⟩


end SharpPeriods.Triangulating
