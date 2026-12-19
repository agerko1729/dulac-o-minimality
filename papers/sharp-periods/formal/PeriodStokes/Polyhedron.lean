module

public import PeriodStokes.Round

@[expose] public section

/-!
# Semialgebraic relative fillings on a finite polyhedron
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains Transport.Flags

variable {α : Type} [Fintype α] {X : Type} [TopologicalSpace X]
  {f : X → Vector α} {n : ℕ} {Z : Set X}

/-- A relative filling by semialgebraic chains. -/
def Fills (Z : Set X) (f : X → Vector α) (c : Chain X n) : Prop :=
  ∃ b ∈ supports (piecesAt f (n+1)), c - boundary X n b ∈ supports (within Z n)

omit [Fintype α] in
theorem Fills.join {c e : Chain X n} (h : Fills Z f (c-e)) (he : Fills Z f e) : Fills Z f c := by
  obtain ⟨w,hw,hw'⟩ := h
  obtain ⟨b,hb,hb'⟩ := he
  refine ⟨w+b,Submodule.add_mem _ hw hb,?_⟩
  rw [map_add,show c - (boundary X n w + boundary X n b) =
    (c - e - boundary X n w) + (e - boundary X n b) by abel]
  exact Submodule.add_mem _ hw' hb'

omit [Fintype α] in
theorem fills_refine {c : Chain X n} {v : H Z n} (hc : Represents Z n c v)
    (ht : c ∈ supports (piecesAt f n)) : Fills Z f (c - refineChain X n c) := by
  cases n with
  | zero =>
    simp only [refineChain,mesh,action_fundamental,sub_self]
    exact ⟨0,Submodule.zero_mem _,by simp⟩
  | succ n =>
    refine ⟨bridge X (n+1) c,action_at ht (connecting_at _),?_⟩
    rw [bridge_boundary,sub_sub_cancel]
    exact action_within _ (boundary_relative Z n hc)

omit [Fintype α] in
theorem fills_repeated {c : Chain X n} {v : H Z n} (hc : Represents Z n c v)
    (ht : c ∈ supports (piecesAt f n)) (k : ℕ) :
    Fills Z f (repeated X n k c) → Fills Z f c := by
  induction k with
  | zero => simp only [repeated_zero,imp_self]
  | succ k ih =>
    rw [repeated_succ]
    exact fun h => ih ((fills_refine (repeated_represents hc k) (repeated_at ht k)).join h)

variable {A B : Set (Vector α)}

/-- Injectivity on relative homology for all semialgebraic
simplices in a pair of finite polyhedra. -/
theorem polyhedron_kernel (hA : A ⊆ std α) (ha : Downward A) (hb : Downward B)
    {c : Chain A n} (ht : c ∈ supports (piecesAt (incl A) n)) :
    residue (part A B) n c = 0 ↔ Fills (part A B) (incl A) c := by
  constructor
  · intro hz
    have h : Represents (part A B) n c 0 := by rw [Represents,hz,map_zero]
    obtain ⟨k,hk⟩ := (eventually_admissible hA c).exists
    rw [repeated_natural] at hk
    obtain ⟨e,he,he',hw⟩ := round_cycle ha hb (repeated_represents h k) (repeated_at ht k) hk
    have he'' : residue (part A B) n e = 0 := he'.trans (map_zero _)
    obtain ⟨b,hb',hc⟩ := (finite_kernel hA ha hb he).mp he''
    exact fills_repeated h ht k (Fills.join hw ⟨b,finite_at hb',hc⟩)
  · rintro ⟨b,_,hb'⟩
    exact (residue_eq_zero_iff c).mpr ⟨b,hb'⟩

end SharpPeriods.Stokes
