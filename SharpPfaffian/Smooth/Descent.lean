module

public import SharpPfaffian.Smooth.Growth

@[expose] public section

/-!
# A uniform finite descent to smooth, rank-labeled pieces

At each step bound the list size and the cost of the intrinsically
defined residual set. A complete descent has at most m+1 steps
in ambient dimension m, regardless of the number of components.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Triangular

namespace Smooth

variable {m k F D : ℕ} {W S : Set (RealSpace m)} {P : Model W}
variable {L A : Assignment} {H : ℕ → ℕ}

def nextDegree (m D : ℕ) := D + (choices m+1)*((D+1)*width m)

theorem degree_bound (m D : ℕ) : nextDegree m D+1 ≤ (D+1)*gain m := by
  unfold nextDegree gain
  calc
    _ = (D+1)*(1 + (choices m+1)*width m) := by ring
    _ ≤ _ := by gcongr <;> omega

def controlled (A : Assignment) (F D : ℕ) (T : Patch P) : Prop :=
  IsLocallyClosed T.source ∧ Cost A m T.source F D

theorem controlled_mono {T : Patch P} {F' D' : ℕ} (ht : controlled A F D T)
    (hf : F ≤ F') (hd : D ≤ D') : controlled A F' D' T :=
  ⟨ht.1, ht.2.enlarge hf hd⟩

/-- All coordinates and all mobility colors are included. There is
no need to name connected components of the regular loci. -/
theorem peel (h : Sharp L A H) (hk : k ≤ m) (hs : S ⊆ W) (hc : Cost A m S F D)
    (hn : m+m ≤ F) (hr : Kernels A P F D) (hl : Small S (k+1)) :
    ∃ s : Finset (Patch P), ∃ X : Set (RealSpace m),
      s.card ≤ gain m ∧ X ⊆ S ∧ Small X k ∧ S = (⋃ T ∈ s, T.source) ∪ X ∧
      Cost A m X (F+gain m) (nextDegree m D) ∧
      ∀ T ∈ s, controlled A (F+gain m) (nextDegree m D) T := by
  classical
  choose K hK he using hr
  have hkernel : givesRows K P := he
  have hs' : Test A F D 2 (fun z => z ∈ S) := Test.atom hc (by omega) id
  have hk' (i) : Test A F D 2 (fun z => z ∈ K i) := Test.atom (hK i) hn id
  let Q (e : Fin k ↪ Fin m) := colorSet S e K
  have ht (e : Fin k ↪ Fin m) (b) : Test A F D (colorWeight m) (fun x => x ∈ Q e b) :=
    color_test e hs' hk' b
  have hl' : Small (residual S Q) k := dimension_drop h ⟨_, _, hc⟩ hl Q
    (fun e b => ⟨_, _, (ht e b).cost⟩) (fun e x _ => color_covers e K x)
  let I := (Fin k ↪ Fin m) × Color m
  let p (i : I) := patch hs hkernel i.1 i.2
  let s := Finset.univ.image p
  have hcard : s.card ≤ choices m := Finset.card_image_le.trans (choices_bound hk)
  have hge := gain_ge m
  have hp (T : Patch P) (hT : T ∈ s) : controlled A (F+gain m) ((D+1)*width m) T := by
    obtain ⟨⟨e, b⟩, _, rfl⟩ := Finset.mem_image.mp hT
    have hh := (piece_test e hs' (ht e b)).cost
    exact ⟨piece_closed S e (Q e b), hh.enlarge (by unfold width at hge; omega)
      (Nat.mul_le_mul_left _ (by unfold width; omega))⟩
  let Y := ⋃ T ∈ s, T.source
  have hy : Y = ⋃ e, ⋃ b, piece S e (Q e b) := by
    ext x
    constructor
    · intro hx
      obtain ⟨T, hT, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨⟨e, b⟩, _, rfl⟩ := Finset.mem_image.mp hT
      exact mem_iUnion₂.mpr ⟨e, b, hx⟩
    · intro hx
      obtain ⟨e, b, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨p (e,b), Finset.mem_image_of_mem _ (Finset.mem_univ _), hx⟩
  have hsub : Y ⊆ S := by
    rw [hy]
    exact iUnion₂_subset fun _ _ _ hx => hx.1
  have hX : residual S Q = S \ Y := by rw [hy]; rfl
  have hd : (D+1)*width m ≤ nextDegree m D :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos (choices m))).trans (Nat.le_add_left _ _)
  refine ⟨s, residual S Q, hcard.trans hge.1, sdiff_subset, hl', ?_, ?_,
    fun T hT => controlled_mono (hp T hT) le_rfl hd⟩
  · change S = Y ∪ residual S Q
    rw [hX]
    exact (union_sdiff_cancel hsub).symm
  · rw [hX]
    have hy' : Cost A m Y (F+gain m) (s.card*((D+1)*width m)) :=
      finite_union s Patch.source (by omega) (fun T hT => (hp T hT).2)
    exact (hc.inter hy'.compl).enlarge (by omega)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hcard.trans (Nat.le_succ _))) D)

/-- Simultaneous linear degree and degree-independent cardinality bounds. -/
theorem partition (h : Sharp L A H) (hs : S ⊆ W) (hc : Cost A m S F D)
    (hn : m+m ≤ F) (hr : Kernels A P F D) (hk : k ≤ m+1) (hl : Small S k) :
    ∃ s : Finset (Patch P), s.card ≤ k * gain m ∧ S = (⋃ T ∈ s, T.source) ∧
      ∀ T ∈ s, controlled A (F+k*gain m) ((D+1)*(gain m)^k) T := by
  classical
  induction k generalizing S F D with
  | zero =>
    refine ⟨∅, by simp, ?_, by simp⟩
    simp [small_zero hl]
  | succ k ih =>
    obtain ⟨s, X, hs', hx, hl', he, hd, hp⟩ := peel h (by omega) hs hc hn hr hl
    have hnext : D ≤ nextDegree m D := Nat.le_add_right _ _
    obtain ⟨t, ht, he', hq⟩ := ih (hx.trans hs) hd (by omega)
      (hr.mono (by omega) hnext) (by omega) hl'
    have hf : F+gain m+k*gain m = F+(k+1)*gain m := by rw [Nat.succ_mul]; omega
    have hd' : (nextDegree m D + 1) * gain m ^ k ≤ (D+1)*gain m^(k+1) := by
      calc
        _ ≤ (D+1)*gain m * gain m ^ k := Nat.mul_le_mul_right _ (degree_bound m D)
        _ = _ := by rw [pow_succ]; ring
    have he'' : nextDegree m D ≤ (D+1)*gain m^(k+1) := by
      apply le_trans _ hd'
      have hge := gain_ge m
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
    refine ⟨s ∪ t, ?_, ?_, ?_⟩
    · have hb := Finset.card_union_le s t
      rw [Nat.succ_mul]
      omega
    · rw [Finset.set_biUnion_union, ← he', ← he]
    · intro T hT
      rcases Finset.mem_union.mp hT with hi | hi
      · exact controlled_mono (hp T hi) (by omega) he''
      · exact controlled_mono (hq T hi) hf.le hd'

end Smooth

end SharpLN.Extension
