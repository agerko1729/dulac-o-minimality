module

public import PeriodTriangulation.Syntax
public import PeriodTriangulation.Shape

@[expose] public section

/-!
# A common list of tests

A union of relatively open faces is decided by
testing the individual coordinates and their sum.
Its Boolean complexity is unrestricted.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

open SharpLN.Delineation

variable {n N j : ℕ} {V : Type} [Fintype V]

theorem collect (s : V → Finset (RPoly n)) (hs : ∀ i, ListBound (s i) (height N j))
    (hv : Fits N j (Fintype.card V)) :
    ∃ t, ListBound t (height N (j+1)) ∧ ∀ i, s i ⊆ t := by
  refine ⟨Finset.univ.biUnion s,⟨?_,?_⟩,fun i p hp => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩⟩
  · refine Finset.card_biUnion_le.trans (le_trans ?_ (fits_mul hv (fits_height N j)))
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hs i).card)
  · intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact ((hs i).degree _ hi).trans ((fits_height N j).widen (Nat.le_succ j))

theorem common {f : V → Set (RealSpace n)} (h : ∀ i, Low N j (· ∈ f i))
    (hv : Fits N j (Fintype.card V)) :
    ∃ t, ListBound t (height N (j+1)) ∧ ∀ i, Decides t (f i) := by
  choose s he hs using h
  obtain ⟨t,ht,hu⟩ := collect s hs hv
  exact ⟨t,ht,fun i => (he i).mono (hu i)⟩

theorem support_low {f : RealSpace n → Vector V} (hf : ∀ i, Rep (fun x => f x i) 1)
    {S : Set (Vector V)} (hS : S ⊆ std V) (hs : Saturated S) (hv : Fits N j (Fintype.card V)) :
    Low N (j+3) (fun x => f x ∈ S) := by
  have ho : Fits N j 1 := one_le_height _ _
  let Q : Option V → Set (RealSpace n)
    | none => {x | f x ∈ std V}
    | some i => {x | f x i = 0}
  have hl : ∀ i, Low N (j+2) (· ∈ Q i) := by
    rintro (_|i)
    · exact (Low.all hv (fun i => Low.le (Rep.const 0 _) (hf i) ho)).both
        (Low.eq (Rep.sum hf) (Rep.const 1 _) ho)
    · exact (Low.eq (hf i) (Rep.const 0 _) ho).widen (by omega)
  have hc : Fits N (j+2) (Fintype.card (Option V)) := by
    rw [Fintype.card_option]
    exact (fits_add hv ho).widen (by omega)
  obtain ⟨t,ht,hh⟩ := common hl hc
  refine ⟨t,fun x y hxy => ?_,ht⟩
  have he : support (f x) = support (f y) := by
    ext i
    rw [mem_support,mem_support]
    exact (hh (some i) x y hxy).not
  have ha := hh none x y hxy
  exact ⟨fun hx => hs _ hx _ (ha.mp (hS hx)) he.symm,fun hy => hs _ hy _ (ha.mpr (hS hy)) he⟩

/-- Extend a cost on the canonical coordinate space
to arbitrary affine substitutions. -/
theorem reindex_low {a m : ℕ} {P : RealSpace a → Vector V → RealSpace m → Prop}
    (h : ∀ {r : ℕ}, r = (a+Fintype.card V)+m → ∀ {t : RealSpace r → RealSpace a}
      {x : RealSpace r → Vector V} {y : RealSpace r → RealSpace m}, PolyMap t 1 →
      (∀ i, Rep (fun z => x z i) 1) → PolyMap y 1 → Low N j (fun z => P (t z) (x z) (y z)))
    {t : RealSpace n → RealSpace a} {x : RealSpace n → Vector V} {y : RealSpace n → RealSpace m}
    (ht : PolyMap t 1) (hx : ∀ i, Rep (fun z => x z i) 1) (hy : PolyMap y 1) :
    Low N j (fun z => P (t z) (x z) (y z)) := by
  let v := Fintype.card V
  let e := Fintype.equivFin V
  have hl := Copy.left (a+v) m
  have hr := Copy.right (a+v) m
  have h₁ := (Copy.left a v).comp hl
  have h₂ := (Copy.right a v).comp hl
  have hp := h rfl (h₁.poly le_rfl) (fun i => Rep.coordinate h₂ (e i)) (hr.poly le_rfl)
  have h' := hp.linear ((ht.append (Tests.of_rep (fun i => hx (e.symm i)))).append hy)
  refine h'.iff (fun z => ?_)
  change P (initial (initial (Fin.append (Fin.append (t z) (x z ∘ e.symm)) (y z))))
    (suffix (initial (Fin.append (Fin.append (t z) (x z ∘ e.symm)) (y z))) ∘ e)
    (suffix (Fin.append (Fin.append (t z) (x z ∘ e.symm)) (y z))) ↔ _
  simp only [initial_append,suffix_append,Function.comp_def,Equiv.symm_apply_apply]


end SharpPeriods.Triangulating
