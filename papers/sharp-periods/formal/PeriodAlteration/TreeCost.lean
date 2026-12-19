module

public import PeriodAlteration.Carry

@[expose] public section

/-!
# Cost and order through repeated two-coordinate blowups
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The equations of a cluster after removing a common coordinate
-/

section CarryRoots

namespace Circuit

open Blow

variable {n k l t : ℕ} {J : Type} {s : Finset J} {f : J → Space n → ℂ}
    {C : Palette} {o : Space n}

structure Table (C : Palette) (o : Space n) (k l : ℕ) (s : Finset J) (f : J → Space n → ℂ) : Prop where
  point : ∀ j ∈ s, Point C l o (f j)
  gap : ∀ i ∈ s, ∀ j ∈ s, Null (fun x => f i x - f j x) 0 ∨ Marked o k (fun x => f i x - f j x)

theorem Table.bare (h : Table C o k l s f) : Separated k s f :=
  ⟨fun j hj => (h.point j hj).regular,fun i hi j hj => (h.gap i hi j hj).imp_right And.left⟩

theorem Table.restrict (h : Table C o k l s f) {t : Finset J} (ht : t ⊆ s) : Table C o k l t f :=
  ⟨fun i hi => h.point i (ht hi),fun i hi j hj => h.gap i (ht hi) j (ht hj)⟩

theorem Table.shift (h : Table C o k l s f) (i : J) (hi : i ∈ s) :
    Table C o k (l+l+2) s (fun j x => f j x - f i x) :=
  ⟨fun j hj => (h.point j hj).sub (h.point i hi),
    fun p hp q hq => by simpa only [sub_sub_sub_cancel_right] using h.gap p hp q hq⟩

theorem Table.step (h : Table C o k l s f) (he : ∀ j ∈ s, f j 0 = 0)
    (hw : ∀ j ∈ s, Null (f j) 0 ∨ Marked o k (f j)) (hn : ∃ j ∈ s, ¬ Null (f j) 0) :
    ∃ A : AxisStep k s f, o A.i = 0 ∧ Table C o (k-1) (3*l) s A.b := by
  obtain ⟨A⟩ := h.bare.step he (fun j hj => (hw j hj).imp_right And.left) hn
  have hi : o A.i = 0 := by
    obtain ⟨j,hj,hj'⟩ := hn
    by_contra h'
    apply ((hw j hj).resolve_left hj').2 _ h'
    filter_upwards [(wipe_cont A.i).eventually (A.eqn j hj)] with x hx
    simpa [wipe] using hx
  have hv j (hj : j ∈ s) := (h.point j hj).divide (A.sep.reg j hj) hi (A.eqn j hj)
  refine ⟨A,hi,hv,fun j hj p hp => ?_⟩
  rcases A.sep.gap j hj p hp with hz | hz
  · exact .inl hz
  refine .inr ⟨hz,?_⟩
  have hh : (fun x => f j x - f p x) =ᶠ[𝓝 0] fun x => (A.b j x-A.b p x)*axis A.i x := by
    filter_upwards [A.eqn j hj,A.eqn p hp] with x h₁ h₂
    rw [h₁,h₂,← mul_sub,mul_comm]
    rfl
  have hn' : ¬ Null (fun x => f j x-f p x) 0 := fun ha =>
    nonzero_mul hz.1.regular ((axis_poly A.i).regular 0) hz.1.nonzero (axis_nonzero A.i) (hh.symm.trans ha)
  exact (((h.gap j hj p hp).resolve_left hn').2.congr hh).factor

def blowCost (k t : ℕ) := 16^(k+1)*(t+2)

def sideCost (k t : ℕ) := 16^k*(3*(t+t+2)+2)+1

theorem blow_step (hk : 0 < k) : blowCost (k-1) (3*(t+t+2))+1 = sideCost k t := by
  unfold blowCost sideCost; rw [Nat.sub_add_cancel hk]

theorem blow_finish (k t : ℕ) : sideCost k t + (t+1) ≤ blowCost k t := by
  unfold sideCost blowCost
  calc
    _ = 16^k*(3*(t+t+2)+2)+(t+2) := by omega
    _ ≤ 16^k*(3*(t+t+2)+2)+16^k*(t+2) := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by positivity)) _
    _ ≤ _ := by rw [← Nat.mul_add,pow_succ,mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)

end Circuit

end CarryRoots

/-!
## Terminal monomials on the second blowup chart
-/

section CarryMixed

namespace Circuit

open Blow

variable {n k l : ℕ} {J : Type} {s : Finset J} {f : J → Space n → ℂ} {g : Space n → ℂ}
  {I : Type} {U : Ultrafilter I} {v : I → Cyl n} {C : Palette} {o : Space n}

theorem mixed (A : AxisStep k s f) (hv : Tendsto v U (𝓝 (0,0))) (hg : Marked o l g) :
    Carry C (n+1) U v (0,0) (offset o) (fun p => g (mix A.i p).1 * lin s f (mix A.i p)) (limit k s.card l) 0 := by
  obtain ⟨e,u,hu,hn,he⟩ := hg.1.1
  have hd := hg.1.degree hu hn he
  have hi : e A.i ≤ degree e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ A.i)
  let w (p : Cyl n) := (mix A.i p).1
  have hw : Regular w (0,0) := (mix_regular A.i _).post .fst
  have hz : w (0,0) = 0 := by simp [w,mix_zero]
  have ht : Tendsto w (𝓝 (0,0)) (𝓝 0) := by simpa [hz] using hw.analytic.continuousAt.tendsto
  let h p := u (w p) * A.remainder p
  have hh : Regular h (0,0) := ((show Regular u (w (0,0)) by rwa [hz]).comp hw).mul A.regular
  have hn' : h (0,0) ≠ 0 := by simpa [h,hz] using hn
  have h' := (Circuit.stack (C := C) hv (Marked.mon (hg.2.fits he)) (e A.i+s.card)).unit hh hn'
  refine (h'.mono (by unfold limit; omega) le_rfl).congr ?_
  filter_upwards [ht.eventually he,A.expand] with p hp hh'
  change g (w p) = mon e (w p) * u (w p) at hp
  change _ = g (w p) * _
  rw [hp,hh',pow_add]
  unfold h w
  rw [mon_mix]
  ring

end Circuit

end CarryMixed

/-!
## Cost and order through repeated two-coordinate blowups
-/

section CarryTree

namespace Circuit

open Blow

variable {n k l t : ℕ} {J : Type} {s : Finset J} {f : J → Space n → ℂ} {g : Space n → ℂ}
  {I : Type} {U : Ultrafilter I} {v : I → Cyl n} {b : ℂ} {C : Palette} {o : Space n}

def BlowEstimate (C : Palette) (o : Space n) (U : Ultrafilter I) (J : Type) (k : ℕ) :=
  ∀ (l t : ℕ) (v : I → Cyl n) (b : ℂ), Tendsto v U (𝓝 (0,b)) →
    ∀ (s : Finset J) (f : J → Space n → ℂ) (g : Space n → ℂ),
      Table C o k t s f → Marked o l g →
        Carry C (n+1) U v (0,b) (offset o) (fun p => g p.1 * lin s f p) (limit k s.card l) (blowCost k t)

private theorem center_cost (ih : ∀ j < k, BlowEstimate C o U J j) (hv : Tendsto v U (𝓝 (0,0)))
    (hg : Marked o l g) (hf : Table C o k (t+t+2) s f) (h₀ : ∀ j ∈ s, f j 0 = 0)
    (hw : ∀ j ∈ s, Null (f j) 0 ∨ Marked o k (f j)) :
    Carry C (n+1) U v (0,0) (offset o) (fun p => g p.1 * lin s f p) (limit k s.card l) (sideCost k t) := by
  by_cases hz : ∀ j ∈ s, Null (f j) 0
  · refine ((Circuit.stack hv hg s.card).mono (by unfold limit; omega) (Nat.zero_le _)).congr ?_
    filter_upwards [lin_zero hz 0] with p hp
    rw [hp]
  push Not at hz
  obtain ⟨A,hi,hA⟩ := hf.step h₀ hw hz
  rcases blowup_lifts A.i hv with ⟨b,B,hB⟩ | ⟨B,hB⟩
  · let G x := g x * x A.i^s.card
    have hG : Marked o (l+s.card) G := by simpa only [one_mul,axis] using hg.mul ((Marked.axis hi).pow s.card)
    have hh := ih (k-1) (Nat.sub_one_lt A.pos.ne') _ _ B.seq b B.tends s A.b G hA hG
    rw [limit_step _ A.pos] at hh
    rw [← blow_step A.pos]
    apply carry_change B (p := offset o) (q := scaling (axis A.i)) _ ((Map.scaling A.i).tag _)
      (fun w => by rw [hB]; exact scaling_eq _ hi w)
    apply hh.congr
    filter_upwards [A.shrink b] with p hp
    rw [hB,hp]
    simp only [G,scaling,mul_assoc]
  · refine (Carry.mono (h := 1) ?_ le_rfl (Nat.succ_le_succ (Nat.zero_le _)))
    apply carry_change B (h := 0) (p := offset o) (q := mix A.i) _ ((Map.mix A.i).tag _)
      (fun w => by rw [hB]; exact mix_eq _ hi w)
    rw [hB]
    exact Circuit.mixed A B.tends hg

private theorem meet_cost (ih : ∀ j < k, BlowEstimate C o U J j) (hv : Tendsto v U (𝓝 (0,b)))
    (hg : Marked o l g) (hf : Table C o k t s f) (h₀ : ∀ j ∈ s, f j 0 = b) :
    Carry C (n+1) U v (0,b) (offset o) (fun p => g p.1 * lin s f p) (limit k s.card l) (blowCost k t) := by
  by_cases h : s.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa [lin] using (Circuit.stack (C := C) hv hg 0).mono
      (l := limit k 0 l) (by unfold limit; omega) (Nat.zero_le (blowCost k t))
  obtain ⟨i,hi⟩ := h
  let B := Passage.shifted hv (hf.bare.reg _ hi) (h₀ _ hi)
  let F j x := f j x-f i x
  have hF : ∀ j ∈ s, F j 0 = 0 := by intro j hj; simp [F,h₀ j hj,h₀ i hi]
  have hh := center_cost ih B.tends hg (hf.shift _ hi) hF (fun j hj => hf.gap j hj i hi)
  refine Carry.mono ?_ le_rfl (blow_finish k t)
  have htag : Tag C (t+1) (shift (fun z => f i (z-o))) (offset o (0,0)) := by
    simpa [offset] using (hf.point i hi).shift 0
  apply carry_change B _ htag (fun w => shift_eq (f i) w)
  refine hh.congr (.of_forall fun p => ?_)
  change _ = g p.1 * lin s f (shift (f i) p)
  rw [lin_shift]

theorem blow_estimate (C : Palette) (o : Space n) (U : Ultrafilter I) (J : Type) (k : ℕ) :
    BlowEstimate C o U J k := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro l a v b hv s f g hf hg
    let t := s.filter (fun i => f i 0 = b)
    let u := s.filter (fun i => f i 0 ≠ b)
    have ht : t ⊆ s := Finset.filter_subset ..
    have hu : u ⊆ s := Finset.filter_subset ..
    have h₁ : ∀ i ∈ t, f i 0 = b := fun _ h => (Finset.mem_filter.mp h).2
    have h₂ : ∀ i ∈ u, b ≠ f i 0 := fun _ h => Ne.symm (Finset.mem_filter.mp h).2
    have hs := (meet_cost ih hv hg (hf.restrict ht) h₁).mono (limit_restrict (Finset.card_le_card ht)) le_rfl
    apply (hs.unit ((hf.bare.restrict hu).product b) (lin_ne h₂)).congr
    refine .of_forall fun p => ?_
    change g p.1 * lin t f p * lin u f p = g p.1 * lin s f p
    rw [mul_assoc]
    exact congrArg (g p.1 * ·) (Finset.prod_filter_mul_prod_filter_not s _ _)

end Circuit

end CarryTree

end
end SharpPeriods.Alteration
