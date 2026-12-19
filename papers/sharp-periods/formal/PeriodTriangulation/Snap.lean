module

public import PeriodTriangulation.Heights
public import PeriodTriangulation.Linear

@[expose] public section

/-!
# Linear sections over barycentric flags

Ties at a point persist at the smaller faces by
continuity. The largest face of a flag detects every
strict inequality. Thus averaging heights sampled at
barycenters preserves the complete pattern of ties.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {V : Type} [Fintype V] {k : ℕ} {K : Set (Vector V)}
  {W : Type} [TopologicalSpace W]

namespace Levels

variable (H : Levels (W × K) k) (u : W) (hd : Downward K) (hs : K ⊆ std V)

def ConstantTies : Prop :=
  ∀ z y : W × K, support z.2.val = support y.2.val → ∀ i j,
    H.val i z = H.val j z ↔ H.val i y = H.val j y

def samples : Heights (Face V) k where
  val i F := if h : F ∈ faces K then H.val i (u,⟨center F,centers hd F h⟩) else if i = 0 then -1 else 1
  left F := by split <;> simp only [H.left,ite_true]
  right i hi F := by
    split
    · exact H.right i hi _
    · exact ite_eq_right (by omega)
  step i F := by
    by_cases h : F ∈ faces K
    · simp only [dite_eq_left h]
      exact H.step _ _
    · simp only [dite_eq_right h]
      cases i <;> norm_num

theorem samples_at (i : ℕ) (F : Face V) (h : F ∈ faces K) :
    (H.samples u hd).val i F = H.val i (u,⟨center F,centers hd F h⟩) := dite_eq_left h

abbrev flags (K : Set (Vector V)) := core (faces K)

theorem flags_sub (K : Set (Vector V)) : flags K ⊆ std (Face V) := fun _ h => h.1

def liftBase : W × flags K ≃ₜ W × K := (Homeomorph.refl W).prodCongr (subdivide hd hs)

def linearize : Levels (W × flags K) k :=
  ((H.samples u hd).sections (flags_sub K)).pull continuous_snd

def original : Levels (W × flags K) k := H.pull (liftBase hd hs).continuous

include hd hs in
theorem ConstantTies.smaller {H : Levels (W × K) k} (h : H.ConstantTies) {z y : W × K}
    (he : support y.2.val ⊆ support z.2.val) {i j : ℕ} (hz : H.val i z = H.val j z) :
    H.val i y = H.val j y := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compact_downward hd hs)
  let E : Set K := {x | H.val i (y.1,x) = H.val j (y.1,x)}
  have hu : Continuous (fun x : K => (y.1,x)) := continuous_const.prodMk continuous_id
  have hc : IsClosed E := isClosed_eq ((H.continuous i).comp hu) ((H.continuous j).comp hu)
  have hc' : IsClosed (Subtype.val '' E) := (hc.isCompact.image continuous_subtype_val).isClosed
  have hm : {x ∈ std V | support x = support z.2.val} ⊆ Subtype.val '' E := by
    rintro x ⟨hx,he⟩
    let v : K := ⟨x,hd _ z.2.2 x hx he.subset⟩
    exact ⟨v,(h z (y.1,v) he.symm i j).mp hz,rfl⟩
  obtain ⟨v,hv,he'⟩ := closure_minimal hm hc' (support_of_std (hs z.2.2) (hs y.2.2) he)
  have : v = y.2 := Subtype.ext he'
  subst v
  exact hv

theorem ConstantTies.average {H : Levels (W × K) k} (h : H.ConstantTies)
    (z : W × flags K) {i j : ℕ} (hij : i ≤ j) :
    (H.linearize u hd).val i z = (H.linearize u hd).val j z ↔
      (H.original hd hs).val i z = (H.original hd hs).val j z := by
  let w := liftBase hd hs z
  have he : w.2.val = blend z.2.val := subdivide_val hd hs z.2
  let R := H.samples u hd
  have hx := z.2.property.1
  change Triangulating.average z.2.val (R.val i) = Triangulating.average z.2.val (R.val j) ↔
    H.val i w = H.val j w
  rw [Triangulating.average.eq_iff hx.1 (fun F _ => R.mono F hij)]
  constructor
  · intro h'
    obtain ⟨F,hF⟩ := exists_last hx z.2.property.2.1
    have hs' := h' F hF.1
    have hc := z.2.property.2.2 F hF.1
    simp only [R,samples_at _ _ _ _ _ hc] at hs'
    have hh : support w.2.val = support (center F) := by rw [he,last_support hx.1 hF,center_support]
    exact (h w (u,⟨center F,centers hd F hc⟩) hh i j).mpr hs'
  · intro h' F hF
    have hc := z.2.property.2.2 F hF
    simp only [R,samples_at _ _ _ _ _ hc]
    have hh : support (center F) ⊆ support w.2.val := by rw [he,center_support]; exact face_sub hx.1 hF
    exact h.smaller hd hs (z := w) (y := (u,⟨center F,centers hd F hc⟩)) hh h'

theorem ConstantTies.aligned {H : Levels (W × K) k} (h : H.ConstantTies) :
    (H.linearize u hd).Aligned (H.original hd hs) := by
  intro z i j
  rcases le_total i j with h' | h'
  · exact h.average u hd hs z h'
  · exact eq_comm.trans ((h.average u hd hs z h').trans eq_comm)

end Levels


end SharpPeriods.Triangulating
