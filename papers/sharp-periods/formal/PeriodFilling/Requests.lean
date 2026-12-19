module

public import PeriodFilling.Shape
public import PeriodFilling.Preimage
public import PeriodFilling.Pivot

@[expose] public section

/-!
# Adapting one subdivision to all chains and meshes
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
  {u : X → Vector β} (A : Atlas N p u) (c : Chain A.K n)

abbrev Ask := Option (Fin (n+1) ⊕ (↥c.support × ↥(mesh n).support × ↥A.faces))

/-- Record the faces of the source and the pullbacks of all
target faces through all terms of the barycentric mesh. -/
def request : A.Ask c → Set (Delta n)
  | none => univ
  | some (.inl i) => zeroFace i
  | some (.inr (σ,τ,F)) => A.pre (σ.val.comp τ.val) F.val

theorem request_compact (i : A.Ask c) : IsCompact (A.request c i) := by
  rcases i with _ | (i | ⟨σ,τ,F⟩)
  · exact isCompact_univ
  · exact zero_compact _
  · exact A.pre_compact _ _

variable {c}

theorem ask_count (hc : Cost N q (u ∘ A.map) c) (hn : Short N (n+1)) (hp : p ≤ q) (hm : 20*n+3 ≤ q) :
    Fits N (q+4) (Fintype.card (A.Ask c)) := by
  simp only [Ask,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_coe]
  have h₁ := fits_mul ((Cost.mesh_bound hn).count.widen hm) (A.size.widen hp)
  have h₂ := fits_mul (hc.count.widen (Nat.le_succ _)) h₁
  exact fits_add (fits_add (hn.fits (q+2)) h₂) (Fits.const (by decide))

theorem request_price [Fintype β] (hc : Cost N q (u ∘ A.map) c) (hn : Short N (n+1))
    (hb : Short N (Fintype.card β)) (hp : p+3 ≤ q) (hm : 20*n+3 ≤ q) (i : A.Ask c) :
    Low N (q+13) (· ∈ coordinates n '' A.request c i) := by
  rcases i with _ | (i | ⟨σ,τ,F⟩)
  · rw [request,image_univ]
    exact (coord_low (q := q) hn).widen (by omega)
  · exact (zero_low (q := q) hn i).widen (by omega)
  · have h := Priced.comp (hc.test _ σ.2) (((Cost.mesh_bound hn).widen hm).test _ τ.2) hn hn hb
    exact A.pre_price (σ := σ.val.comp τ.val) F.2 h (by omega) hn hb

theorem carried (B : Atlas N q (coordinates n)) (hb : ∀ i, B.Respects (A.request c i)) :
    action (combined (system n (B.shape (hb none))) n) c ∈ supports (A.fitsFace n) := by
  have hz (i : Fin (n+1)) := hb (some (.inl i))
  rw [combined,system_top]
  refine apply_supported _ (S := (↑c.support : Set _)) (fun σ hσ => ?_) (fun _ hi => hi)
  rw [action_atom]
  refine apply_supported ((mapping σ n).comp (action (replace n (B.shape (hb none)))))
    (S := (↑(mesh n).support : Set _)) (fun μ hμ => ?_) (fun _ hi => hi)
  rw [LinearMap.comp_apply,action_atom,← mapping_comp]
  let d := replace n (B.shape (hb none))
  refine supports_push (S := (↑d.support : Set _)) (fun τ hτ => ?_) (fun _ hi => hi)
  let x := σ (μ (τ (Chains.center n)))
  let F := support x.val
  have hF : F ∈ A.faces := A.covers _ x.2
  have hr := hb (some (.inr (⟨σ,hσ⟩,⟨μ,hμ⟩,⟨F,hF⟩)))
  have hi : τ (Chains.center n) ∈ A.pre (σ.comp μ) F := ⟨A.std x.2,le_rfl⟩
  exact ⟨F,hF,B.replace_in (hb none) hr hz hτ hi⟩

end Atlas
end SharpPeriods.Filling
