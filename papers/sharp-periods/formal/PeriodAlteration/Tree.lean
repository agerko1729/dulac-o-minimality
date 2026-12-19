module

public import PeriodAlteration.Bounded

@[expose] public section

/-!
# A bounded blowup tree for a family of linear factors
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Removing one common coordinate factor from a cluster
-/

section DivideGroup

namespace Blow

variable {n k : ℕ} {J : Type} {s : Finset J} {f : J → Space n → ℂ}

structure Separated (k : ℕ) (s : Finset J) (f : J → Space n → ℂ) : Prop where
  reg : ∀ j ∈ s, Regular (f j) 0
  gap : ∀ i ∈ s, ∀ j ∈ s, Null (fun x => f i x - f j x) 0 ∨ Bounded k (fun x => f i x - f j x)

theorem Separated.restrict (h : Separated k s f) {t : Finset J} (ht : t ⊆ s) : Separated k t f :=
  ⟨fun i hi => h.reg i (ht hi),fun i hi j hj => h.gap i (ht hi) j (ht hj)⟩

theorem Separated.translated (h : Separated k s f) {g : Space n → ℂ} (hg : Regular g 0) :
    Separated k s (fun i x => f i x-g x) :=
  ⟨fun j hj => (h.reg j hj).sub hg,fun i hi j hj => by simpa only [sub_sub_sub_cancel_right] using h.gap i hi j hj⟩

theorem Separated.compare (h : Separated k s f) {i j : J} (hi : i ∈ s) (hj : j ∈ s)
    (A : Term (f i)) (B : Term (f j)) : A.e ≤ B.e ∨ B.e ≤ A.e := by
  have he : (fun x => f i x - f j x) =ᶠ[𝓝 0] binomial A.e B.e A.u B.u := by
    filter_upwards [A.eqn,B.eqn] with t h₁ h₂
    exact congrArg₂ (· - ·) h₁ h₂
  have hg : Weak (fun x => f i x - f j x) := (h.gap i hi j hj).imp_right And.left
  exact compare_exp A.regular B.regular A.nonzero B.nonzero (hg.congr he)

theorem Separated.common_axis (h : Separated k s f) (he : ∀ j ∈ s, f j 0 = 0)
    (hw : ∀ j ∈ s, Null (f j) 0 ∨ Bounded k (f j)) (hn : ∃ j ∈ s, ¬ Null (f j) 0) :
    ∃ i : Fin n, ∀ j ∈ s, Null (fun x => f j (wipe i x)) 0 := by
  classical
  let L := {j : s // ¬ Null (f j) 0}
  obtain ⟨a,ha,h₀⟩ := hn
  have : Nonempty L := ⟨⟨⟨a,ha⟩,h₀⟩⟩
  let A (j : L) := Classical.choice ((hw _ j.1.2).resolve_left j.2).1.term
  obtain ⟨p,hp⟩ := least_of_total (fun i j : L => (A i).e ≤ (A j).e)
    (fun i j => h.compare i.1.2 j.1.2 _ _) (fun _ _ _ h h' => h.trans h')
  obtain ⟨i,b,hb⟩ := split_exp ((A p).positive (he p.1 p.1.2))
  have hi : 0 < (A p).e i := by simp [hb]
  refine ⟨i,fun j hj => ?_⟩
  by_cases hn : Null (f j) 0
  · exact (wipe_cont i).eventually hn
  let q : L := ⟨⟨j,hj⟩,hn⟩
  have hi' := (hi.trans_le (hp q i)).ne'
  filter_upwards [(wipe_cont i).eventually (A q).eqn] with x hx
  rw [mon_vanish hi' (axis_wipe i x),zero_mul] at hx
  exact hx

structure AxisStep (k : ℕ) (s : Finset J) (f : J → Space n → ℂ) where
  i : Fin n
  b : J → Space n → ℂ
  pos : 0 < k
  sep : Separated (k-1) s b
  eqn : ∀ j ∈ s, ∀ᶠ x in 𝓝 0, f j x = x i * b j x

theorem Separated.quotient (h : Separated k s f)
    (hw : ∀ j ∈ s, Null (f j) 0 ∨ Bounded k (f j)) (hn : ∃ j ∈ s, ¬ Null (f j) 0)
    {i : Fin n} {b : J → Space n → ℂ} (hr : ∀ j ∈ s, Regular (b j) 0)
    (hb : ∀ j ∈ s, ∀ᶠ x in 𝓝 0, f j x = x i*b j x) :
    0 < k ∧ Separated (k-1) s b := by
  obtain ⟨j,hj,hn⟩ := hn
  have hd := ((hw _ hj).resolve_left hn).congr (hb _ hj)
  refine ⟨(hd.cancel_axis (hr _ hj)).1,hr,fun p hp q hq => ?_⟩
  have he : (fun x => f p x - f q x) =ᶠ[𝓝 0] fun x => x i * (b p x - b q x) := by
    filter_upwards [hb _ hp,hb _ hq] with x h₁ h₂
    rw [h₁,h₂,mul_sub]
  have hv := (hr _ hp).sub (hr _ hq)
  rcases h.gap p hp q hq with hz | hz
  · have hh : Null (fun x => x i * (b p x - b q x)) 0 := he.symm.trans hz
    exact .inl ((null_mul ((axis_poly i).analytic _) hv.analytic hh).resolve_left (axis_nonzero i))
  exact .inr (((hz.congr he).cancel_axis hv).2)

theorem Separated.step (h : Separated k s f) (he : ∀ j ∈ s, f j 0 = 0)
    (hw : ∀ j ∈ s, Null (f j) 0 ∨ Bounded k (f j)) (hn : ∃ j ∈ s, ¬ Null (f j) 0) :
    Nonempty (AxisStep k s f) := by
  classical
  obtain ⟨i,hi⟩ := h.common_axis he hw hn
  have hh (j : J) : ∃ b : Space n → ℂ, Regular b 0 ∧ (j ∈ s → ∀ᶠ x in 𝓝 0, f j x = x i * b x) := by
    by_cases hj : j ∈ s
    · obtain ⟨b,hb,hb'⟩ := (h.reg _ hj).divide_axis i (hi _ hj)
      exact ⟨b,hb,fun _ => hb'⟩
    exact ⟨fun _ => 0,.const _ _,fun h => (hj h).elim⟩
  choose b hb he using hh
  obtain ⟨hk,hs⟩ := h.quotient hw hn (fun j _ => hb j) he
  exact ⟨⟨i,b,hk,hs,he⟩⟩

end Blow

end DivideGroup

/-!
## Two substitutions in a product of linear factors
-/

section LinearProduct

namespace Blow

variable {n k l : ℕ} {J : Type} {s : Finset J} {f : J → Space n → ℂ}

def lin (s : Finset J) (f : J → Space n → ℂ) (p : Cyl n) := ∏ i ∈ s, (p.2 - f i p.1)

theorem Separated.product (h : Separated k s f) (b : ℂ) : Regular (lin s f) (0,b) :=
  Regular.prod _ fun i hi => (PolyMap.snd.regular _).sub ((h.reg i hi).pre (f := Prod.fst) .fst)

theorem lin_ne {b : ℂ} (h : ∀ i ∈ s, b ≠ f i 0) : lin s f (0,b) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (h i hi)

theorem lin_shift (g : Space n → ℂ) (p : Cyl n) :
    lin s f (shift g p) = lin s (fun i x => f i x-g x) p := by
  apply Finset.prod_congr rfl
  intro i _
  unfold shift
  ring

theorem lin_zero (h : ∀ i ∈ s, Null (f i) 0) (b : ℂ) :
    ∀ᶠ p in 𝓝 ((0,b) : Cyl n), lin s f p = p.2^s.card := by
  have hh : ∀ᶠ x in 𝓝 0, ∀ i ∈ s, f i x = 0 := (eventually_all_finset _).mpr h
  filter_upwards [continuousAt_fst.eventually hh] with p hp
  rw [lin,← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => by rw [hp i hi,sub_zero]

variable (A : AxisStep k s f)

theorem AxisStep.shrink (b : ℂ) :
    ∀ᶠ p in 𝓝 ((0,b) : Cyl n),
      lin s f (scaling (axis A.i) p) = (p.1 A.i)^s.card * lin s A.b p := by
  have hh : ∀ᶠ x in 𝓝 0, ∀ i ∈ s, f i x = x A.i * A.b i x := (eventually_all_finset _).mpr A.eqn
  filter_upwards [continuousAt_fst.eventually hh] with p hp
  rw [lin,lin,← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => by simp [scaling,axis,hp i hi,mul_sub]

def AxisStep.remainder (p : Cyl n) := ∏ j ∈ s, (1 - p.1 A.i * A.b j (mix A.i p).1)

theorem AxisStep.regular : Regular A.remainder (0,0) := by
  have he := (mix_regular A.i (0,0)).post PolyMap.fst
  refine Regular.prod _ fun j hj => (Regular.const _ _).sub
    ((((axis_poly A.i).comp .fst).regular _).mul ?_)
  have h : Regular (A.b j) (mix A.i (0,0)).1 := by rw [mix_zero]; exact A.sep.reg j hj
  exact h.comp (f := fun y => (mix A.i y).1) he

@[simp] theorem AxisStep.center : A.remainder (0,0) = 1 := by simp [AxisStep.remainder]

theorem AxisStep.expand : ∀ᶠ p in 𝓝 ((0,0) : Cyl n),
    lin s f (mix A.i p) = p.2^s.card * A.remainder p := by
  have hh : ∀ᶠ x in 𝓝 0, ∀ i ∈ s, f i x = x A.i * A.b i x := (eventually_all_finset _).mpr A.eqn
  have h : Tendsto (fun p => (mix A.i p).1) (𝓝 (0,0)) (𝓝 0) := by
    simpa [mix_zero] using ((mix_regular A.i (0,0)).post PolyMap.fst).analytic.continuousAt.tendsto
  filter_upwards [h.eventually hh] with p hp
  rw [lin,AxisStep.remainder,← Finset.prod_const,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have he : f j (mix A.i p).1 = (mix A.i p).1 A.i * A.b j (mix A.i p).1 := hp j hj
  rw [he,show (mix A.i p).1 A.i = p.1 A.i*p.2 by simp [mix]]
  change p.2 - _ = _
  ring

end Blow

end LinearProduct

/-!
## The terminal chart of a two-coordinate blowup
-/

section Mixed

namespace Blow

variable {n k l : ℕ} {J : Type} {s : Finset J} {f : J → Space n → ℂ} {g : Space n → ℂ}
  {I : Type} {U : Ultrafilter I} {v : I → Cyl n}

def limit (k r l : ℕ) := 2*(l+k*r)+r

theorem limit_restrict {a b : ℕ} (h : a ≤ b) : limit k a l ≤ limit k b l :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)) h

theorem limit_step (r : ℕ) (h : 0 < k) : limit (k-1) r (l+r) = limit k r l := by
  cases k with
  | zero => omega
  | succ k => simp [limit,Nat.succ_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem mixed (A : AxisStep k s f) (hv : Tendsto v U (𝓝 (0,0))) (hg : Bounded l g) :
    Solved (n+1) U v (0,0) (fun p => g (mix A.i p).1 * lin s f (mix A.i p)) (limit k s.card l) := by
  obtain ⟨e,u,hu,hn,he⟩ := hg.1
  have hd := hg.degree hu hn he
  have hi : e A.i ≤ degree e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ A.i)
  let w (p : Cyl n) := (mix A.i p).1
  have hw : Regular w (0,0) := (mix_regular A.i _).post .fst
  have hz : w (0,0) = 0 := by simp [w,mix_zero]
  have ht : Tendsto w (𝓝 (0,0)) (𝓝 0) := by simpa [hz] using hw.analytic.continuousAt.tendsto
  let h p := u (w p) * A.remainder p
  have hh : Regular h (0,0) := ((show Regular u (w (0,0)) by rwa [hz]).comp hw).mul A.regular
  have hn' : h (0,0) ≠ 0 := by simpa [h,hz] using hn
  have h' := (stack hv (Bounded.mon e) (e A.i+s.card)).unit hh hn'
  refine (h'.mono (by unfold limit; omega)).congr ?_
  filter_upwards [ht.eventually he,A.expand] with p hp hh'
  change g (w p) = mon e (w p) * u (w p) at hp
  change _ = g (w p) * _
  rw [hp,hh',pow_add]
  unfold h w
  rw [mon_mix]
  ring

end Blow

end Mixed

/-!
## A bounded blowup tree for a family of linear factors
-/

section BoundedTree

namespace Blow

variable {n k l : ℕ} {J : Type} {s : Finset J} {f : J → Space n → ℂ} {g : Space n → ℂ}
  {I : Type} {U : Ultrafilter I} {v : I → Cyl n} {b : ℂ}

def Separates (n : ℕ) (U : Ultrafilter I) (J : Type) (k : ℕ) :=
  ∀ (l : ℕ) (v : I → Cyl n) (b : ℂ), Tendsto v U (𝓝 (0,b)) →
    ∀ (s : Finset J) (f : J → Space n → ℂ) (g : Space n → ℂ),
      Separated k s f → Bounded l g →
        Solved (n+1) U v (0,b) (fun p => g p.1 * lin s f p) (limit k s.card l)

private theorem centered (ih : ∀ j < k, Separates n U J j) (hv : Tendsto v U (𝓝 (0,0)))
    (hg : Bounded l g) (hf : Separated k s f) (h₀ : ∀ j ∈ s, f j 0 = 0)
    (hw : ∀ j ∈ s, Null (f j) 0 ∨ Bounded k (f j)) :
    Solved (n+1) U v (0,0) (fun p => g p.1 * lin s f p) (limit k s.card l) := by
  by_cases hz : ∀ j ∈ s, Null (f j) 0
  · refine ((stack hv hg s.card).mono (by unfold limit; omega)).congr ?_
    filter_upwards [lin_zero hz 0] with p hp
    rw [hp]
  push Not at hz
  obtain ⟨A⟩ := hf.step h₀ hw hz
  rcases blowup_lifts A.i hv with ⟨b,B,hB⟩ | ⟨B,hB⟩
  · let G x := g x * x A.i^s.card
    have hG : Bounded (l+s.card) G := by
      simpa only [one_mul,axis] using hg.mul ((Bounded.axis A.i).pow s.card)
    have hh := ih (k-1) (Nat.sub_one_lt A.pos.ne') _ B.seq b B.tends s A.b G A.sep hG
    rw [limit_step _ A.pos] at hh
    apply solve B
    apply hh.congr
    filter_upwards [A.shrink b] with p hp
    rw [hB,hp]
    simp only [G,scaling,mul_assoc]
  · apply solve B
    rw [hB]
    exact mixed A B.tends hg

private theorem meeting (ih : ∀ j < k, Separates n U J j) (hv : Tendsto v U (𝓝 (0,b)))
    (hg : Bounded l g) (hf : Separated k s f) (h₀ : ∀ j ∈ s, f j 0 = b) :
    Solved (n+1) U v (0,b) (fun p => g p.1 * lin s f p) (limit k s.card l) := by
  by_cases h : s.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa [lin] using (stack hv hg 0).mono (l := limit k 0 l) (by unfold limit; omega)
  obtain ⟨i,hi⟩ := h
  let B := Passage.shifted hv (hf.reg _ hi) (h₀ _ hi)
  let F j x := f j x - f i x
  have hF : ∀ j ∈ s, F j 0 = 0 := by intro j hj; simp [F,h₀ j hj,h₀ i hi]
  have hh := centered ih B.tends hg (hf.translated (hf.reg _ hi)) hF (fun j hj => hf.gap j hj i hi)
  apply solve B
  refine hh.congr (.of_forall fun p => ?_)
  change _ = g p.1 * lin s f (shift (f i) p)
  rw [lin_shift]

theorem separates (n : ℕ) (U : Ultrafilter I) (J : Type) (k : ℕ) : Separates n U J k := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro l v b hv s f g hf hg
    let t := s.filter (fun i => f i 0 = b)
    let u := s.filter (fun i => f i 0 ≠ b)
    have ht : t ⊆ s := Finset.filter_subset ..
    have hu : u ⊆ s := Finset.filter_subset ..
    have h₁ : ∀ i ∈ t, f i 0 = b := fun _ h => (Finset.mem_filter.mp h).2
    have h₂ : ∀ i ∈ u, b ≠ f i 0 := fun _ h => Ne.symm (Finset.mem_filter.mp h).2
    have hs := (meeting ih hv hg (hf.restrict ht) h₁).mono (limit_restrict (Finset.card_le_card ht))
    apply (hs.unit ((hf.restrict hu).product b) (lin_ne h₂)).congr
    refine .of_forall fun p => ?_
    change g p.1 * lin t f p * lin u f p = g p.1 * lin s f p
    rw [mul_assoc]
    exact congrArg (g p.1 * ·) (Finset.prod_filter_mul_prod_filter_not s _ _)

end Blow

end BoundedTree

end
end SharpPeriods.Alteration
