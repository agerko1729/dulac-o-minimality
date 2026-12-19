module

public import PeriodFilling.Join
public import PeriodFilling.Select
public import PeriodStokes.Trace

@[expose] public section

/-!
# Polynomial estimates for ordinary bounding chains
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

variable {X : Type} [TopologicalSpace X] {m n p : ℕ} {N : Budget} {F : Frame X m}

def frame (n : ℕ) : Frame (Delta n) (n+1) := ⟨coordinates n,coordinates_emb n⟩

theorem Atlas.fill (A : Atlas N p F.map) (hm : m ≤ N.dimension) (hn : n+1 ≤ N.dimension)
    {c : Chain A.K n} (hc : Bounds c) (h : Cost N p (F.map ∘ A.map) c) :
    ∃ b : Chain A.K (n+1), boundary A.K n b = c ∧ Cost N (p+133*n+163) (F.map ∘ A.map) b := by
  have hu : Short N (n+2) := by unfold Short; omega
  have hv : Short N (Fintype.card (Fin m)) := by rw [Fintype.card_fin]; unfold Short; omega
  have hh := hu.down (Nat.le_succ (n+1))
  let q := p+20*n+3
  have hd := h.widen (show p ≤ q by omega)
  have h₁ := (A.ask_count hd hh (by omega) (by omega)).widen (show q+4 ≤ q+13 by omega)
  have h₂ := A.request_price hd hh hv (by omega) (by omega)
  have h₃ := (coord_low (q := q) hh).widen (show q+2 ≤ q+13 by omega)
  obtain ⟨C,hC⟩ := select (F := frame n) h₃ hn (A.request c) h₁ (A.request_compact c) h₂
  obtain ⟨b,hb,hb'⟩ := A.fill_requests hc (by omega) (h.widen (by omega)) hu hv C hC
  exact ⟨b,hb,hb'.widen (by omega)⟩

theorem Cost.trace {c : Chain X n} (h : Cost N p F.map c) (hm : m ≤ N.dimension) (hn : n ≤ N.dimension) :
    Low N (p+4) (· ∈ F.map '' Stokes.trace c.support) := by
  have hd := Stokes.trace_signs (fun σ hσ => price_graph (σ := F.map.comp σ) (h.test σ hσ))
  have hv := fits_project (show m+n ≤ 16*(N.dimension+1) by omega) (fits_height N p)
  exact Low.of_signs hd (fits_mul (h.count.widen (Nat.le_add_right _ _)) hv)

/-- Only the support of the input chain is included among the
labels. The ordinary filling used in the premise is arbitrary. -/
theorem fill (h : Low N p (· ∈ range F.map)) (hm : m ≤ N.dimension) (hn : n+1 ≤ N.dimension)
    {c : Chain X n} (hc : Bounds c) (hu : Cost N p F.map c) :
    ∃ b : Chain X (n+1), boundary X n b = c ∧ Cost N (p+64*m+133*n+188) F.map b := by
  let P : Unit → Set X := fun _ => Stokes.trace c.support
  have hd := hu.trace hm (by omega)
  obtain ⟨A,hA⟩ := select (h.widen (show p ≤ p+4 by omega)) hm P
    (Fits.const (by decide)) (fun _ => Stokes.trace_compact _) (fun _ => hd)
  have hh : c ∈ supports (within (range A.map) n) :=
    fun _ hσ x => (hA ()).covered (mem_iUnion_of_mem ⟨_,hσ⟩ (mem_range_self x))
  obtain ⟨d,hd'⟩ := Stokes.lift_chain A.embedding hh
  have he : Cost N p (F.map ∘ A.map) d := Cost.reflect A.embedding.injective (hd'.symm ▸ hu)
  obtain ⟨b,hb,hb'⟩ := A.fill hm hn (A.reflect n d (hd'.symm ▸ hc)) (he.widen (by omega))
  exact ⟨mapping A.map (n+1) b,by rw [boundary_mapping,hb,hd'],hb'.map.widen (by omega)⟩
end SharpPeriods.Filling
