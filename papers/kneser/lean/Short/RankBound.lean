import Short.TailBound

/-! Repeat the contraction on a strictly smaller family until all that
remains is a tuple of positive infinite times. -/
noncomputable section
open scoped Classical
namespace Short
open Flat
variable {R : Type*} [CommRing R] (g : R →+* Hyperreal) (p : ℕ)

def TerminalBound : Prop := ∀ {h : ℕ}, 0 < h → ∀ {x : Hyperreal}, 2 ≤ x →
  (∀ a, Mod x (g a)) → ∀ (t : Fin h → Hyperreal), (∀ i, Mod x (t i)) →
  (∀ i c, Hyperreal.ofReal c ≤ t i) → height x g t < (p+h : ℕ∞)

variable [IsNoetherianRing R] [Algebra ℚ R]

theorem rank_bound (ht : TerminalBound g p) (hg : Bounded g) {d : ℕ}
    {B : Type} [Fintype B] [Nonempty B] (W : B → Stream d) (hs : Separated W) (k : B → ℕ) :
    rank W k g < (p + Fintype.card B : ℕ∞) := by
  suffices H : ∀ n : ℕ, ∀ (C : Type) [Fintype C] [Nonempty C],
      Fintype.card C = n → ∀ (V : C → Stream d), Separated V → ∀ l,
        rank V l g < (p + n : ℕ∞) from H _ B rfl W hs k
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C _ _ hn V hV l
    obtain ⟨m,T,hm⟩ := makeTail V l
    obtain ⟨N,hN⟩ := T.bound g hV hg
    have h1 : rank V l g ≤ rank V (T.atDepth 0) g := by
      rw [hm]
      exact rank_prefix g hV hg l m
    let x := T.sizeAt N
    have hx : 2 ≤ x := scale_two _ _
    have hc : ∀ a, Mod x (g a) := hg.mod (scale_large _ _)
    have heq : T.h + Fintype.card T.Cold = n := T.card_split.trans hn
    have hpos := T.positive
    apply lt_of_le_of_lt (h1.trans hN)
    change height x g T.frozen < _
    cases isEmpty_or_nonempty T.Cold
    · have : IsEmpty (Vars d T.coldK) := ⟨by
        rintro (⟨b,r⟩ | (b | ⟨b,hb⟩)) <;> exact isEmptyElim b⟩
      have he : height x g T.frozen = height x g T.times := by
        apply height_congr x g (Equiv.sumEmpty _ _)
        rintro (i | v)
        · rfl
        · exact isEmptyElim v
      rw [he, ← heq, Fintype.card_eq_zero, add_zero]
      exact ht hpos hx hc T.times (T.mod_times N) (fun i => (V (T.ix i).val).grows)
    · have hsmall : Fintype.card T.Cold < n := by omega
      have hs' : Separated T.coldW := fun i j hij =>
        hV i.val j.val (fun he => hij (Subtype.ext he))
      have hlt := ih _ hsmall T.Cold rfl T.coldW hs' T.coldK
      let y := scale T.coldW T.coldK
      have hy : 2 ≤ y := scale_two _ _
      have hyx : y ≤ x := T.cold_le N (largest T.coldW T.coldK)
      have hu : height x g T.frozen ≤ rank T.coldW T.coldK g + (T.h : ℕ∞) := by
        simpa only [Tail.frozen, rank, Nat.card_fin] using
          drop hy hyx g T.times (values T.coldW T.coldK) hc (T.mod_times N)
            (mod_values _ _ (T.cold_le N))
      apply hu.trans_lt
      rw [← heq, Nat.cast_add, add_comm (T.h : ℕ∞), ← add_assoc]
      exact (ENat.add_lt_add_iff_right (by simp)).mpr hlt

end Short
