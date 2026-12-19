module

public import SharpLN.CoverTests
public import SharpLN.ThinCover

@[expose] public section

/-!
# Induction for compatible compact covers (§8)

Two successive base covers precede the parallel
constructions over individual pieces. On a thin
piece one more lower-arity invocation is needed.
This bounds the number of serial steps in terms
of the target arity alone.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Filtration Set Arity

set_option autoImplicit false

noncomputable section

variable {H E U V : ℕ → ℕ} {b f n d : ℕ} {R : Blocks} {X : Finset (Compact (n+1))}

theorem Estimates.next (h : Estimates R H E U V) (hb : 2 ≤ b) (hn : n+1+2 ≤ f)
    (hc : X.card ≤ b^f) (hx : ∀ K ∈ X, Fits R b f K) (hr : Ready R H b n d) :
    Nonempty (Cover R b (iter H f (3*d+32)) X (openBox (n+1))) := by
  let t := 6+d+3
  let a := iter H f t
  let u := iter H a 2
  let v := iter H u d
  let w := iter H v (2+d+5)
  have hfa : f ≤ a := iter_le H _ _
  have hau : a ≤ u := iter_le H _ _
  have huv : u ≤ v := iter_le H _ _
  have hvw : v ≤ w := iter_le H _ _
  have hav := hau.trans huv
  have hfv := hfa.trans hav
  obtain ⟨A⟩ := h.first_cover hb hn hc hx hr
  have hc' := A.tests_count H hb (hc.trans (power_le hb hfa))
  have hfit := A.tests_cost h hb (fun K hK => (hx K hK).mono hb hfa)
  obtain ⟨Q⟩ := hr.array le_rfl A.tests (show n+2 ≤ u by omega) hc' hfit
  let T i := stripOver (Q.part i)
  have hparts (i) : Nonempty (Cover R b w X (T i)) := by
    by_cases ho : IsOpen (Q.part i)
    · obtain ⟨M⟩ := A.covers_open Q h hb hav i ho
      exact ⟨M.mono hb (iter_mono H v (show 6 ≤ 2+d+5 by omega))⟩
    · exact h.thin_cover hb (Q.piece i) ho (hc.trans (power_le hb hfv))
        (fun K hK => (hx K hK).mono hb hfv) hr
  have hcover (z) (hz : z ∈ openBox (n+1)) : ∃ i, z ∈ T i := by
    rw [openBox_strip] at hz
    obtain ⟨i,hi⟩ := Q.covers _ hz.1
    exact ⟨i,hi,hz.2⟩
  obtain ⟨M⟩ := combine H hb (Q.count.trans (power_le hb hvw)) T hcover hparts
  have he : iter H f (t+2+d+(2+d+5)+1) = grow H w := by
    rw [iter_next,iter_append,iter_append H f (t+2) d,iter_append H f t 2]
  have hh : grow H w ≤ iter H f (3*d+32) := by
    rw [← he]
    exact iter_mono H f (by unfold t; omega)
  exact ⟨M.mono hb hh⟩

private theorem start (hb : 2 ≤ b) (hf : 2 ≤ f) (X : Finset (Compact 0)) :
    Nonempty (Cover R b f X (openBox 0)) := by
  let B : Set (RealSpace 0) := univ
  let K : Compact 0 := closedBox 0 1
  have he : (K : Set (RealSpace 0)) = B := by
    ext z
    exact iff_of_true ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ (mem_univ z)
  have hp := index_le_power hb f
  have hK : K ∈ family (sources R) 0 f (b^f) :=
    family_mono (by omega) (by omega) (box_family 0 1 (by simp))
  have hn : (⊥ : Compact 0) ∈ family (sources R) 0 f (b^f) :=
    subset_closure (primitive_empty (by omega) (by omega))
  have hB : Piece R b f B := by
    refine ⟨hf,fun _ _ i => Fin.elim0 i,isConnected_univ,⟨0,⟨.ofOpen isOpen_univ⟩⟩,
      ⟨fun _ => K,monotone_const,fun _ => hK,?_⟩,⊥,⟨hf,hn⟩,?_⟩
    · simp only [he,iUnion_const]
    · ext; simp [B]
  refine ⟨⟨1,by omega,fun _ => B,fun _ => hB,fun _ => trivial,
    fun z _ => ⟨0,mem_univ z⟩,?_⟩⟩
  intro _ L _
  rcases (L : Set (RealSpace 0)).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · exact .inr (by rw [h]; simp)
  · exact .inl (fun y _ => Subsingleton.elim x y ▸ hx)

theorem Estimates.ready (h : Estimates R H E U V) (hb : 2 ≤ b) (n : ℕ) :
    Ready R H b n (depth n) := by
  induction n with
  | zero =>
    intro k hk f hf X _ _
    have he : k = 0 := by omega
    subst k
    exact start hb (hf.trans (iter_le H _ _)) X
  | succ n ih =>
    intro k hk f hf X hc hx
    rcases lt_or_eq_of_le hk with hk | rfl
    · obtain ⟨P⟩ := ih k (by omega) f hf X hc hx
      exact ⟨P.mono hb (iter_mono H f (depth_mono (Nat.le_succ n)))⟩
    · obtain ⟨P⟩ := h.next hb hf hc hx ih
      exact ⟨P.mono hb (iter_mono H f (depth_next n))⟩

end

end SharpLN.Presentation.CompactInduction
