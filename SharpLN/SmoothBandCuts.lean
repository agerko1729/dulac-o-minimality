module

public import SharpLN.SmoothCrossingExtension
public import SharpLN.SmoothSignGap

@[expose] public section

/-!
# Regular cuts preserving an open condition

On the compact set each realized sign profile is
contained in a member of the given open cover.
Insert quadratically many transverse level cuts.
The closed profile determined by any point then
lies in one member of the cover on the compact set.
-/

namespace SharpLN.SmoothSA

open Function Set Bands

noncomputable section

set_option autoImplicit false

variable {m d D : ℕ} {ι β : Type} [Fintype ι] {P : Patch m d} {f : ι → Pol m} {a : ℕ → ℕ}

theorem Bands.zone_same {s : Sign} {x y : ℝ} (hx : x ∈ zone s) (hy : y ∈ zone s) :
    (0 < x ↔ 0 < y) ∧ (x = 0 ↔ y = 0) := by
  cases s <;> simp only [zone,mem_Ioi,mem_Iio,mem_singleton_iff] at hx hy <;> grind

def weakProfile {τ : Type} (p : τ → Pol m) (x y : Space m) : Prop :=
  ∀ i, weak (MvPolynomial.eval x (p i)) (MvPolynomial.eval y (p i))

def levels (D : ℕ) := D*(D+2)*2

theorem Patch.Crossing.band_cuts [Nonempty β] (h : P.Crossing f) (ha : SmoothCover a) (hq : QE)
    {K : Set (Space m)} (hK : IsCompact K) (p : Finset (Pol m)) (hn : p.card ≤ D)
    (hd : ∀ g ∈ p, g.totalDegree ≤ D) (U : β → Set (Space m)) (ho : ∀ b, IsOpen (U b))
    (hs : ∀ x ∈ K, ∃ b, ∀ y ∈ K, SameSigns p x y → y ∈ U b) :
    ∃ n ≤ levels D, ∃ g : Fin n → Pol m, (∀ i, (g i).totalDegree ≤ D) ∧
      P.Crossing (Sum.elim f g) ∧ ∀ x, ∃ b, ∀ y ∈ K, weakProfile g x y → y ∈ U b := by
  classical
  let F := fun (i : ↥p) x => MvPolynomial.eval x i.val
  have hF (i : ↥p) : Continuous (F i) := (smooth_polynomial _).continuous
  have hu (s : ↥p → Sign) : ∃ b, K ∩ region F s ⊆ U b := by
    rcases (K ∩ region F s).eq_empty_or_nonempty with he | ⟨x,hx,hx'⟩
    · exact ⟨Classical.arbitrary β,he.symm ▸ empty_subset _⟩
    obtain ⟨b,hb⟩ := hs x hx
    exact ⟨b,fun y hy => hb y hy.1 fun t ht => zone_same (hx' ⟨t,ht⟩) (hy.2 ⟨t,ht⟩)⟩
  choose b hb using hu
  obtain ⟨t,ht⟩ := scales hK hF (U ∘ b) (fun s => ho _) hb
  let V := Levels ↥p
  let q (i : V) := i.1.val
  obtain ⟨c,hc,hc'⟩ := h.extend_block ha hq q (permitted t) (permitted_infinite t (fun n => (ht n).1))
  let e := (Fintype.equivFin V).symm
  let g (i : V) := offset (q i) (c i)
  refine ⟨Fintype.card V,?_,g ∘ e,?_,hc'.reindex_right e,?_⟩
  · simp only [V,Levels,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,levels,← mul_assoc]
    gcongr
  · exact fun i => (offset_degree _ _).trans (hd _ (e i).1.prop)
  · intro x
    obtain ⟨n,_,s,hs'⟩ := gap_box (fun n => ⟨(ht n).1,(ht n).2.1⟩) F c hc x
    refine ⟨b s,fun y hy hy' => (ht n).2.2 s ⟨hy,hs' y ?_⟩⟩
    intro i
    simpa [offset_eval,g,shifted,q,F] using hy' (e.symm i)

end
end SharpLN.SmoothSA
