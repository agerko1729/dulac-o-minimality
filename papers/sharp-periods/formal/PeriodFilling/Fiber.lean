module

public import PeriodFilling.Filling

@[expose] public section

/-!
# Preserving the filling bound under parameter specialization
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

open Triangulating (Frame)

variable {X : Type} [TopologicalSpace X] {a m n M D : ℕ} {F : Frame X m} {B : Bundle (RealSpace a) X}

def fiberFrame (F : Frame X m) (B : Bundle (RealSpace a) X) (t : RealSpace a) : Frame (B.space t) m :=
  ⟨F.fiber B t,F.embedding.comp Topology.IsEmbedding.subtypeVal⟩

theorem fiber_range (h : Signs (F.incidence B.locus) D) (t : RealSpace a) :
    Signs (range (fiberFrame F B t).map) D := by
  have hp : PolyMap (Fin.append t : RealSpace m → RealSpace (a+m)) 1 :=
    (Tests.of_rep (fun i => Rep.const (t i) 1)).append (Tests.of_rep (fun i => Rep.var i))
  have he : range (fiberFrame F B t).map = Fin.append t ⁻¹' F.incidence B.locus := by
    ext y
    simp only [Frame.incidence,mem_preimage,mem_ofPred_eq,initial_append,suffix_append]
    exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.2,hx⟩,fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩⟩
  rw [he]
  simpa only [mul_one] using h.pull hp le_rfl

/-- Free parameters disappear by specialization and do not
contribute to the exponent of the filling bound. -/
theorem fiber_fillers (hm : m ≤ M) (hn : n ≤ M) (h : Signs (F.incidence B.locus) D)
    (t : RealSpace a) (S : Finset (Simp (B.space t) n)) (hs : S.card ≤ D)
    (ht : ∀ σ ∈ S, Signs (mapGraph (simplex n) (sample ((F.fiber B t).comp σ))) D) :
    ∃ T : Finset (Simp (B.space t) (n+1)), T.card ≤ price M D ∧
      (∀ σ ∈ T, Signs (mapGraph (simplex (n+1)) (sample ((F.fiber B t).comp σ))) (price M D)) ∧ Fillers S T :=
  bounded_fillers hm hn (fiber_range h t) S hs ht
end SharpPeriods.Filling
