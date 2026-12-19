module

public import SharpLN.CollectWalls

@[expose] public section

/-!
# The first base cover (§8.1)

Decompose compatibly with the null exceptional sets.
Open pieces are necessarily disjoint from all of
them. Over each such piece the ordered sections of
the compact limits give a bounded array of walls.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Set Arity MeasureTheory

set_option autoImplicit false

noncomputable section

variable {H E U V : ℕ → ℕ} {b f n d : ℕ} {R : Blocks} {X : Finset (Compact (n+1))}

structure ArrayCover (R : Blocks) (b f : ℕ) (X : Finset (Compact (n+1))) where
  m : ℕ
  count : m ≤ b^f
  part : Fin m → Set (RealSpace n)
  data : ∀ i, Piece R b f (part i)
  covers : ∀ x ∈ openBox n, ∃ i, x ∈ part i
  array : ∀ i, IsOpen (part i) → Nonempty (WallArray R X (part i) b f)

theorem Estimates.first_cover (h : Estimates R H E U V) (hb : 2 ≤ b) (hn : n+1+2 ≤ f)
    (hc : X.card ≤ b^f) (hx : ∀ K ∈ X, Fits R b f K) (hr : Ready R H b n d) :
    Nonempty (ArrayCover R b (iter H f (6+d+3)) X) := by
  classical
  let a := iter H f 6
  let g := iter H a d
  let t := iter H g 2
  have hfa : f ≤ a := iter_le H f 6
  have hag : a ≤ g := iter_le H a d
  have hgt : g ≤ t := iter_le H g 2
  have hft : f ≤ t := hfa.trans (hag.trans hgt)
  choose Z hz hnull hwall using fun K : X => h.open_estimate hb (hx K.val K.property)
  have hcnt : Fintype.card X ≤ b^a := by simpa using hc.trans (power_le hb hfa)
  obtain ⟨P⟩ := hr.array le_rfl Z (show n+2 ≤ a by omega) hcnt hz
  have hget (i : Fin P.m) (ho : IsOpen (P.part i)) : Nonempty (WallArray R X (P.part i) b (grow H t)) := by
    have hdis (K : X) : Disjoint (P.part i) (Z K : Set (RealSpace n)) := by
      rcases P.compatible i (Z K) (mem_testFamily Z K) with hu | hu
      · have hv := measure_mono_null hu (hnull K)
        have hp := ho.measure_pos volume (P.piece i).connected.1
        rw [hv] at hp
        exact hp.false.elim
      · exact hu
    have hwi (K : X) : Nonempty (WallList R K.val (P.part i) t (b^t)) :=
      hwall K _ g hag (P.piece i).levels (P.piece i).connected (hdis K)
    exact collect_walls H hb (hn.trans hft) (hc.trans (power_le hb hft)) (P.piece i).inside
      (fun K => (hwi K).some)
  have he : iter H f (6+d+3) = grow H t := by rw [iter_append,iter_append H f 6 d]; rfl
  rw [he]
  have hu := hgt.trans (grow_le H t)
  exact ⟨⟨P.m,P.count.trans (power_le hb hu),P.part,fun i => (P.piece i).mono hb hu,P.covers,hget⟩⟩

end

end SharpLN.Presentation.CompactInduction
