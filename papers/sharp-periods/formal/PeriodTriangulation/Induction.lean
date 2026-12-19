module

public import PeriodTriangulation.Atlas
public import PeriodTriangulation.Cost

@[expose] public section

/-!
# A uniform triangulation in every dimension

Each step costs at most 25 elementary iterations
before recursion and 30 after it. The partition
of the parameters depends on the input tests alone.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open SharpLN.Delineation

variable {a m N j d : ℕ}

theorem atlas_step {s : Finset (RPoly (a+(m+1)))} (hs : ListBound s d)
    (hn : Fits N j (a+(m+1))) (hd : Fits N j d)
    (lower : ∀ t : Finset (RPoly (a+m)), ListBound t (height N (j+25)) → Atlas m t N (depth (j+25) m)) :
    Atlas (m+1) s N (depth j (m+1)) := by
  let k := depth (j+25) m
  have ge : j+25 ≤ k := by unfold k depth; omega
  have eqn : k+30 = depth j (m+1) := by unfold k depth; omega
  let I := Sheet m s d
  have hc : Fits N (j+5) (Fintype.card I) := Sheet.count_fits hs hn hd
  obtain ⟨guard,hg,he⟩ := common (fun c : I => c.valid_low hs hn hd) (hc.widen (by omega))
  have good : ∀ c : I, ∃ t, ListBound t (height N k) ∧ ∀ W : Set (RealSpace a),
      W.Nonempty → Uniform t W → ∃ C : Chart W m, Nonempty (C.Description N k) ∧
        ∀ e, C.Respects (c.signRegion e) := by
    intro c
    obtain ⟨q,hq,hq'⟩ := common (c.region_low hs hn hd) ((c.label_count hs hd).widen (by omega))
    obtain ⟨t,ht,hT⟩ := lower q hq
    refine ⟨t,ht,fun W hW h' => ?_⟩
    obtain ⟨C,hC,hp⟩ := hT W hW h'
    exact ⟨C,hC,fun e => C.respect hp (hq' e)⟩
  choose t ht hC using good
  let tables : Option I → Finset (RPoly a) := fun i => i.elim guard t
  have hq : ∀ i, ListBound (tables i) (height N k) := by
    rintro (_|i)
    · exact hg.mono ((fits_height _ _).widen (by omega))
    · exact ht i
  have hw : Fits N k (Fintype.card (Option I)) := by
    rw [Fintype.card_option]
    exact (hc.add (Fits.one N)).widen (by omega)
  obtain ⟨p,hp,htp⟩ := collect tables hq hw
  rw [← eqn]
  refine ⟨p,hp.mono ((fits_height _ _).widen (by omega)),fun W hW hu => ?_⟩
  obtain ⟨w,hw'⟩ := hW
  obtain ⟨c,hv⟩ := Sheet.exists_valid hs w
  have hG := (hu.mono (htp none)).subset (he c) hw' hv
  obtain ⟨C,⟨G⟩,h'⟩ := hC c W ⟨w,hw'⟩ (hu.mono (htp (some c)))
  let E : Extension C c := ⟨⟨w,hw'⟩,hG,h'⟩
  exact ⟨E.upper,⟨E.description G hs (hn.widen (by omega)) (hd.widen (by omega))⟩,E.respects⟩

theorem atlas {s : Finset (RPoly (a+m))} (hn : Fits N j (a+m)) (hs : ListBound s (height N j)) :
    Atlas m s N (depth j m) := by
  induction m generalizing j with
  | zero => exact atlas_zero hs
  | succ m ih =>
    refine atlas_step hs hn (fits_height N j) (fun t ht => ih ?_ ht)
    exact (Fits_smaller (by omega : a+m ≤ a+(m+1)) hn).widen (by omega)

/-- The tests can also be given separately as arbitrary
semialgebraic subsets of the family. -/
theorem atlas_sets {I : Type} [Fintype I] {Q : I → Set (RealSpace (a+m))}
    (hn : Fits N j (a+m)) (hI : Fits N j (Fintype.card I)) (hQ : ∀ i, Low N j (· ∈ Q i)) :
    ∃ t : Finset (RPoly a), ListBound t (height N (depth (j+1) m)) ∧
      ∀ W, W.Nonempty → Uniform t W → ∃ C : Chart W m,
        Nonempty (C.Description N (depth (j+1) m)) ∧ ∀ i, C.Respects (Q i) := by
  obtain ⟨s,hs,he⟩ := common hQ hI
  obtain ⟨t,ht,h⟩ := atlas (hn.widen (Nat.le_succ _)) hs
  refine ⟨t,ht,fun W hW hu => ?_⟩
  obtain ⟨C,hC,h'⟩ := h W hW hu
  exact ⟨C,hC,fun i => C.respect h' (he i)⟩


end SharpPeriods.Triangulating
