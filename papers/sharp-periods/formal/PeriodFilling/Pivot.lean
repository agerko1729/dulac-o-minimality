module

public import PeriodFilling.Atlas
public import PeriodFilling.Connecting

@[expose] public section

/-!
# Lifting the straightening homotopy from each closed face
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

namespace Atlas

variable {N : Budget} {p q n : ℕ} {X : Type} [TopologicalSpace X] {β : Type}
  {u : X → Vector β} (A : Atlas N p u)

def fitsFace (n : ℕ) : Set (Simp A.K n) :=
  {σ | ∃ F ∈ A.faces, (incl A.K).comp σ ∈ within (hull F) n}

def turns (σ : Simp A.K n) :=
  connectingMap rounded n (atom ((incl A.K).comp σ))

theorem turn_lifts {σ : Simp A.K n} (h : σ ∈ A.fitsFace n) :
    ∃ w : Chain A.K (n+1), mapping (incl A.K) (n+1) w = A.turns σ := by
  obtain ⟨F,hF,hs⟩ := h
  have hh := within_mono (A.inside F hF) _ (connecting_hull hs)
  rw [← mapping_range] at hh
  exact hh

def pivot (σ : Simp A.K n) : Chain A.K (n+1) :=
  if h : σ ∈ A.fitsFace n then (A.turn_lifts h).choose else 0

theorem pivot_eq {σ : Simp A.K n} (h : σ ∈ A.fitsFace n) :
    mapping (incl A.K) (n+1) (A.pivot σ) = A.turns σ := by
  rw [pivot,dite_eq_left h]
  exact (A.turn_lifts h).choose_spec

def correct (n : ℕ) : Chain A.K n →ₗ[ℂ] Chain A.K (n+1) := extend A.pivot

theorem correct_eq {c : Chain A.K n} (h : c ∈ supports (A.fitsFace n)) :
    mapping (incl A.K) (n+1) (A.correct n c) = connectingMap rounded n (mapping (incl A.K) n c) := by
  refine supported_ext (f := (mapping (incl A.K) (n+1)).comp (A.correct n))
    (g := (connectingMap rounded n).comp (mapping (incl A.K) n)) (fun σ hσ => ?_) h
  simp only [LinearMap.comp_apply,correct,extend_atom,mapping_atom,A.pivot_eq hσ,turns]

theorem pivot_price [Fintype β] {σ : Simp A.K n} (hs : σ ∈ A.fitsFace n)
    (hp : p+3 ≤ q) (h : Priced N q (u ∘ A.map ∘ σ))
    (hn : Short N (n+2)) (hb : Short N (Fintype.card β)) :
    Cost N (q+25*n+26) (u ∘ A.map) (A.pivot σ) := by
  have he := A.pivot_eq hs
  obtain ⟨F,hF,hσ⟩ := hs
  have hw := A.restrict_price hF hσ h hp (hn.down (Nat.le_succ _)) hb
  have hg := connect_price (σ := (incl A.K).comp σ) hw hn (A.short F hF)
  change Cost _ _ _ (A.turns σ) at hg
  rw [← he] at hg
  have hd := Cost.reflect (f := incl A.K) Subtype.val_injective hg
  have hh : A.turns σ ∈ supports (within (hull F) (n+1)) := connecting_hull hσ
  rw [← he] at hh
  have hud := reflect_mapping (f := incl A.K) Subtype.val_injective hh
  refine ⟨hd.count.widen (by omega),fun τ hτ => ?_⟩
  exact (A.ambient_price hF (hud hτ) (hd.test τ hτ) (by omega) hn hb).widen (by omega)

end Atlas
end SharpPeriods.Filling
