module

public import SharpPfaffian.Uniform.Tests
public import SharpLN.PrimitiveCriterion
import all SharpLN.CoverInduction

@[expose] public section

/-!
# Uniform compact covers

Use the original arity schedule with `U` alone. The final
compression transfer reads `H` at `coverTotal U F`.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity
open Presentation.CompactInduction (combine coverTotal)

set_option autoImplicit false

noncomputable section

variable {U H : ℕ → ℕ} {b f n d : ℕ} {R : Blocks} {X : Finset (Compact (n+1))}

theorem Estimates.next (h : Estimates R U H) (hb : 2 ≤ b) (hn : n+1+2 ≤ f)
    (hc : X.card ≤ size H b f) (hx : ∀ K ∈ X, Fits R H b f K) (hr : Ready R U H b n d) :
    Nonempty (Cover R H b (iter U f (3*d+32)) X (openBox (n+1))) := by
  let t := 6+d+3
  let a := iter U f t
  let u := iter U a 2
  let v := iter U u d
  let w := iter U v (2+d+5)
  have hfa : f ≤ a := iter_le U _ _
  have hau : a ≤ u := iter_le U _ _
  have huv : u ≤ v := iter_le U _ _
  have hvw : v ≤ w := iter_le U _ _
  have hav := hau.trans huv
  have hfv := hfa.trans hav
  obtain ⟨A⟩ := h.first_cover hb hn hc hx hr
  have hc' : Fintype.card A.Tests ≤ size H b u :=
    (A.tests_count U (radix_large hb H a) (hc.trans (size_mono h.monoH hb hfa))).trans
      (Nat.pow_le_pow_left (radix_mono h.monoH hb hau) _)
  have hfit := tests_cost A h hb (fun K hK => fits_mono (hx K hK) h.monoH hb hfa)
  obtain ⟨Q⟩ := hr.array le_rfl A.tests (show n+2 ≤ u by omega) hc' hfit
  let T i := stripOver (Q.part i)
  have hparts (i) : Nonempty (Cover R H b w X (T i)) := by
    by_cases ho : IsOpen (Q.part i)
    · obtain ⟨M⟩ := covers_open A Q h hb hav i ho
      exact ⟨cover_mono M h.monoH hb (iter_mono U v (show 6 ≤ 2+d+5 by omega))⟩
    · exact h.thin_cover hb (Q.piece i) ho (hc.trans (size_mono h.monoH hb hfv))
        (fun K hK => fits_mono (hx K hK) h.monoH hb hfv) hr
  have hcover (z) (hz : z ∈ openBox (n+1)) : ∃ i, z ∈ T i := by
    rw [openBox_strip] at hz
    obtain ⟨i,hi⟩ := Q.covers _ hz.1
    exact ⟨i,hi,hz.2⟩
  obtain ⟨M⟩ := combine U (radix_large hb H w) (Q.count.trans (size_mono h.monoH hb hvw)) T hcover hparts
  have he : iter U f (t+2+d+(2+d+5)+1) = grow U w := by
    rw [iter_next,iter_append,iter_append U f (t+2) d,iter_append U f t 2]
  have hh : grow U w ≤ iter U f (3*d+32) := by
    rw [← he]
    exact iter_mono U f (by unfold t; omega)
  exact ⟨move_cover M hh
    ((Nat.pow_le_pow_left (radix_mono h.monoH hb (grow_le U w)) _).trans
      (size_mono h.monoH hb hh))⟩

theorem Estimates.ready (h : Estimates R U H) (hb : 2 ≤ b) (n : ℕ) :
    Ready R U H b n (depth n) := by
  induction n with
  | zero =>
    intro k hk f hf X _ _
    have he : k = 0 := by omega
    subst k
    exact CompactInduction.start (radix_large hb H _) (hf.trans (iter_le U _ _)) X
  | succ n ih =>
    intro k hk f hf X hc hx
    rcases lt_or_eq_of_le hk with hk | rfl
    · obtain ⟨P⟩ := ih k (by omega) f hf X hc hx
      exact ⟨cover_mono P h.monoH hb (iter_mono U f (depth_mono (Nat.le_succ n)))⟩
    · obtain ⟨P⟩ := h.next hb hf hc hx ih
      exact ⟨cover_mono P h.monoH hb (iter_mono U f (depth_next n))⟩

/-- The format is independent of the degree rates of both the
source estimate and the primitive walls. A common upper bound
for those rates is read only at the final format. -/
theorem covers_of_primitive_walls (src : SourceEstimate R H) (walls : PrimitiveWalls R U H)
    (hu : Monotone U) (hh : Monotone H) :
    CoverBounds (sources R) compress (coverTotal U)
      (fun F => rate (coverTotal U F) (H (coverTotal U F))) := by
  intro n F D hn X hc hx
  have est : Estimates R U H := ⟨hu,hh,src,walls⟩
  have hb : 2 ≤ D+2 := by omega
  have hp : D ≤ size H (D+2) (F+2) := by
    have hi := power_le (radix_large hb H (F+2)) (show 1 ≤ F+2 by omega)
    rw [pow_one] at hi
    exact (Nat.le_add_right D 2).trans ((le_radix hb H (F+2)).trans hi)
  obtain ⟨P⟩ := est.ready hb (F+1) (n+1) (by omega) (F+2) (by omega) X
    (hc.trans hp) (fun K hK => ⟨by omega,family_mono (by omega) hp (hx K hK)⟩)
  let g := total U (F+1)
  let k := coverTotal U F
  have hk : g ≤ k := grow_le U g
  let Q := move_cover P le_rfl (Nat.pow_le_pow_left (radix_mono hh hb hk) g)
  change ∃ m ≤ (D+2)^rate k (H k),
    Nonempty (TableCover (sources R) compress X m k ((D+2)^rate k (H k)))
  rw [← size_eq]
  exact Q.table U (radix_large hb H k)

end

end SharpLN.Uniform
