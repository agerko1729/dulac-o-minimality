module

public import PeriodFilling.Window
public import PeriodFilling.Operations

@[expose] public section

/-!
# The straightening homotopy inside one closed face
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {α : Type} [Fintype α] {n p : ℕ} {F : Finset α} {N : Budget}

theorem line_hull (t : unitInterval) {x y : Vector α} (hx : x ∈ hull F) (hy : y ∈ hull F) :
    line t x y ∈ hull F := by
  refine ⟨mix_mem t hx.1 hy.1,fun i hi => ?_⟩
  by_contra hn
  have ha : i ∉ support x := fun he => hn (hx.2 he)
  have hb : i ∉ support y := fun he => hn (hy.2 he)
  simp only [mem_support,not_not] at ha hb
  simp [space_line,ha,hb] at hi

theorem connecting_hull {σ : Simp (Vector α) n} (h : σ ∈ within (hull F) n) :
    connectingMap rounded n (atom σ) ∈ supports (within (hull F) (n+1)) := by
  have step (j) (τ : Simp (Vector α) j) (ht : τ ∈ within (hull F) j)
      (hh : sideMap rounded j (atom τ) ∈ supports (within (hull F) j)) :
      connectingMap rounded j (atom τ) ∈ supports (within (hull F) (j+1)) := by
    rw [connecting_atom]
    have hv := ht (.single 0)
    have ha : rounded (τ (.single 0)) ∈ hull F :=
      ⟨round_std hv.1,(near_round hv.1 (near_self hv.1)).trans hv.2⟩
    exact cone_within (fun t _ => line_hull t ha)
      (Submodule.sub_mem _ (Submodule.sub_mem _ (supported_atom ht) (supported_atom (straight_hull ht).2)) hh)
  induction n with
  | zero => exact step _ _ h (Submodule.zero_mem _)
  | succ n ih =>
    apply step _ _ h
    simp only [side_succ,boundary_atom,map_sum,map_smul]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (ih (fun _ => h _)))

theorem connect_step (σ : Simp (Vector α) n) (h : Priced N p (cut F ∘ σ))
    (hn : Short N (n+2)) (hF : Short N F.card)
    (hs : Cost N (p+4) (cut F) (sideMap rounded n (atom σ))) :
    Cost N (p+16) (cut F) (connectingMap rounded n (atom σ)) := by
  have hh : Priced N (p+3) (cut F ∘ straight rounded σ) := by
    rw [straight,cut_affine]
    exact affine_price _ ((hn.down (Nat.le_succ _)).fits p)
  have g := (Cost.atom (h.widen (by omega : p ≤ p+3))).sub (Cost.atom hh)
  rw [connecting_atom]
  exact (g.sub hs).coned (cut_line F) hn (by simpa using hF) _

theorem connect_price {σ : Simp (Vector α) n} (h : Priced N p (cut F ∘ σ))
    (hn : Short N (n+2)) (hF : Short N F.card) :
    Cost N (p+25*n+16) (cut F) (connectingMap rounded n (atom σ)) := by
  induction n generalizing p with
  | zero => exact connect_step σ h hn hF Cost.zero
  | succ n ih =>
    have hj := hn.down (Nat.le_succ (n+2))
    have hc (i : Fin (n+2)) := ih (priced_facet h hj (by simpa using hF) i) hj
    have hs : Cost N (p+25*(n+1)+4) (cut F) (sideMap rounded (n+1) (atom σ)) := by
      rw [side_succ,boundary_atom,map_sum]
      refine Cost.sum _ _ (p := p+25*(n+1)+3) (by simpa using hj.fits _) (fun i _ => ?_)
      rw [map_smul]
      exact ((hc i).smul _).widen (by omega)
    exact connect_step σ (h.widen (by omega)) hn hF hs
end SharpPeriods.Filling
