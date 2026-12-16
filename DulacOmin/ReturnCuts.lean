module

public import DulacOmin.ReturnChain

@[expose] public section

/-! # Splitting a regular trajectory at vertical velocities -/

noncomputable section
open Set Filter Topology Dulac
namespace DulacOmin.Returns

variable {X : Plane → Plane} {H : Set Plane} {γ : ℝ → Plane} {a b : ℝ}

theorem Segment.chain_cuts (hX : Continuous X) (s : Finset ℝ)
    (h : Segment X H γ a b) (hs : ∀ t ∈ Icc a b, (X (γ t)).1 = 0 → t ∈ s) :
    Chain X H (2*s.card) (γ a) (γ b) := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    apply Leg.chain
    exact h.leg true (fun t ht he => by simpa using hs t ht he)
  | @insert c s hc ih =>
    rw [Finset.card_insert_of_notMem hc, Nat.mul_add, Nat.mul_one]
    have outside {t} (ht : t ∈ Icc a b) (hne : t ≠ c) (he : (X (γ t)).1 = 0) : t ∈ s :=
      (Finset.mem_insert.mp (hs t ht he)).resolve_left hne
    by_cases hi : c ∈ Icc a b ∧ (X (γ c)).1 = 0
    swap
    · exact (ih h (fun t ht he => outside ht (by rintro rfl; exact hi ⟨ht,he⟩) he)).next.next
    have hy : (X (γ c)).2 ≠ 0 := fun he => h.regular c hi.1 (Prod.ext hi.2 he)
    have hv := (hX.continuousAt.comp (h.deriv c hi.1).continuousAt).snd.eventually_ne hy
    obtain ⟨e,he,he'⟩ := Metric.mem_nhds_iff.mp hv
    let l := max a (c-e/2)
    let r := min b (c+e/2)
    have hl : a ≤ l := le_max_left _ _
    have hr : r ≤ b := min_le_left _ _
    have hle : c-e/2 ≤ l := le_max_right _ _
    have hre : r ≤ c+e/2 := min_le_right _ _
    have hL : l ≤ c := max_le hi.1.1 (by linarith)
    have hR : c ≤ r := le_min hi.1.2 (by linarith)
    have hgap : l < r := max_lt (lt_min h.lt (by linarith [hi.1.1]))
      (lt_min (by linarith [hi.1.2]) (by linarith))
    have middle : Chain X H (2*s.card) (γ l) (γ r) := by
      apply Leg.chain
      apply (h.restrict hl hgap hr).leg false
      intro t ht
      apply he'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1,ht.2]
    have start : Chain X H (2*s.card+1) (γ a) (γ r) := by
      rcases hl.eq_or_lt with hz | hil
      · rw [hz]; exact middle.next
      have hlc : l < c := max_lt (hil.trans_le hL) (by linarith)
      have hu := hgap.trans_le hr
      have lhs := ih (h.restrict le_rfl hil hu.le) (fun t ht =>
        outside ⟨ht.1,ht.2.trans hu.le⟩ (ht.2.trans_lt hlc).ne)
      exact lhs.join middle (h.inside _ ⟨hil,hu⟩)
    rcases hr.eq_or_lt with hz | hir
    · rw [← hz]; exact start.next
    have hcr : c < r := lt_min (hR.trans_lt hir) (by linarith)
    have hu := hl.trans_lt hgap
    have rhs := ih (h.restrict hu.le hir le_rfl) (fun t ht =>
      outside ⟨hu.le.trans ht.1,ht.2⟩ (hcr.trans_le ht.1).ne')
    exact start.join rhs.next (h.inside _ ⟨hu,hir⟩)

/-- A uniform depth for every positive-length subsegment lets a marked
point be included as an extra joint, even if it was not a cut. -/
def Bounded (X : Plane → Plane) (H : Set Plane) (γ : ℝ → Plane) (t : ℝ) (n : ℕ) :=
  ∀ a b, 0 ≤ a → a < b → b ≤ t → Chain X H n (γ a) (γ b)

theorem Segment.bounded_of_cuts {t : ℝ} (h : Segment X H γ 0 t) (hc : Continuous X)
    {n : ℕ} (hb : {u ∈ Ioo 0 t | (X (γ u)).1 = 0}.encard ≤ n) :
    Bounded X H γ t (2*(n+2)) := by
  classical
  let Z := {u ∈ Ioo 0 t | (X (γ u)).1 = 0}
  have hz : Z.Finite := finite_of_encard_le_coe hb
  let s := insert 0 (insert t hz.toFinset)
  have hn : hz.toFinset.card ≤ n := by
    have hbound : Z.encard ≤ n := hb
    rw [hz.encard_eq_coe_toFinset_card] at hbound
    exact_mod_cast hbound
  have hs : s.card ≤ n+2 := by
    unfold s
    have h₁ := Finset.card_insert_le 0 (insert t hz.toFinset)
    have h₂ := Finset.card_insert_le t hz.toFinset
    omega
  intro a b ha hab hb'
  apply Chain.mono _ (Nat.mul_le_mul_left 2 hs)
  apply Segment.chain_cuts hc s (h.restrict ha hab hb')
  intro x hx hzero
  simp only [s, Finset.mem_insert, Set.Finite.mem_toFinset]
  by_cases h₁ : x = 0
  · exact .inl h₁
  by_cases h₂ : x = t
  · exact .inr (.inl h₂)
  exact .inr (.inr ⟨⟨lt_of_le_of_ne (ha.trans hx.1) (Ne.symm h₁), lt_of_le_of_ne (hx.2.trans hb') h₂⟩,hzero⟩)

end DulacOmin.Returns
