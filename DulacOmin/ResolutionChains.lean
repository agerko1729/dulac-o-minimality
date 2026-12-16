module

public import DulacOmin.Cone
public import DulacOmin.FamiliesDefinable

@[expose] public section

/-!
# From a finite set of frontier meetings to a bounded chain

In the resolution argument for individual saddles, it suffices to
count the distinct points on the segment that belong to some chart
frontier. At the first exit from a chart we may skip directly to the
last visit to the same point. This avoids any hypothesis on the
number of visits. Each such point costs at most three local steps.
-/

noncomputable section
open Set Function Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge

namespace DulacOmin.Resolution

def compose (R S : Set (Plane × Plane)) : Set (Plane × Plane) :=
  {w | ∃ z, (w.1,z) ∈ R ∧ (z,w.2) ∈ S}

/-- Up to `3*n+1` local steps, padded by equalities. -/
def chain (R : Set (Plane × Plane)) : ℕ → Set (Plane × Plane)
  | 0 => R
  | n+1 => compose R (compose R (compose R (chain R n)))

variable {T : Set Atom} {R S : Set (Plane × Plane)} {F : Plane → ℝ}

theorem compose_definable (hr : Definable T R) (hs : Definable T S) :
    Definable T (compose R S) := by
  let j := DefMap.var (T := T) (X := (Plane × Plane) × Plane)
  exact (((j.fst.fst.pair j.snd).test hr).inter ((j.snd.pair j.fst.snd).test hs)).ex

theorem chain_definable (hr : Definable T R) (n : ℕ) : Definable T (chain R n) := by
  induction n with
  | zero => exact hr
  | succ n ih => exact compose_definable hr (compose_definable hr (compose_definable hr ih))

theorem chain_preserves (he : ∀ p ∈ R, F p.1 = F p.2) (n : ℕ) :
    ∀ p ∈ chain R n, F p.1 = F p.2 := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rintro ⟨x,y⟩ ⟨a,ha,b,hb,c,hc,hd⟩
    exact (he _ ha).trans ((he _ hb).trans ((he _ hc).trans (ih _ hd)))

theorem single (he : ∀ x, (x,x) ∈ R) {x y : Plane} (h : (x,y) ∈ R) (n : ℕ) :
    (x,y) ∈ chain R n := by
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨x,he x,x,he x,x,he x,ih⟩

variable {ι : Type} {V : Plane → Plane} {C : ι → Set Plane}
  {f : ℝ → Plane} {a b c : ℝ} {U : Set Plane}

private theorem before (hf : ContinuousOn f (Icc a b)) (hc : c ∈ Ioc a b)
    (ho : IsOpen U) (hm : f c ∈ U) : ∃ d ∈ Ico a c, MapsTo f (Icc d c) U := by
  have hh := hf c (Ioc_subset_Icc_self hc) (ho.mem_nhds hm)
  obtain ⟨l,r,hlr,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_nhdsWithin_iff.mp hh)
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hc.1 hlr.1)
  refine ⟨d,⟨(le_max_left ..).trans hd.le,hd'⟩,?_⟩
  exact fun t ht => hs ⟨((le_max_right ..).trans_lt hd).trans_le ht.1,ht.2.trans_lt hlr.2⟩
    ⟨((le_max_left ..).trans hd.le).trans ht.1,ht.2.trans hc.2⟩

private theorem after (hf : ContinuousOn f (Icc a b)) (hc : c ∈ Ico a b)
    (ho : IsOpen U) (hm : f c ∈ U) : ∃ d ∈ Ioc c b, MapsTo f (Icc c d) U := by
  have hh := hf c (Ico_subset_Icc_self hc) (ho.mem_nhds hm)
  obtain ⟨l,r,hlr,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_nhdsWithin_iff.mp hh)
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hc.2 hlr.2)
  refine ⟨d,⟨hd,hd'.le.trans (min_le_left ..)⟩,?_⟩
  exact fun t ht => hs ⟨hlr.1.trans_le ht.1,ht.2.trans_lt (hd'.trans_le (min_le_right ..))⟩
    ⟨hc.1.trans ht.1,ht.2.trans (hd'.le.trans (min_le_left ..))⟩

theorem frontier_chain (ho : ∀ i, IsOpen (C i)) (he : ∀ x, (x,x) ∈ R)
    (hR : ∀ i x y, Runs V (C i) x y → (x,y) ∈ R)
    (hab : a ≤ b) (hd : ∀ t ∈ Icc a b, HasDerivAt f (V (f t)) t)
    (hm : ∀ t ∈ Icc a b, ∃ i, f t ∈ C i)
    (P : Finset Plane) (hp : ∀ t ∈ Icc a b, ∀ i, f t ∈ frontier (C i) → f t ∈ P)
    {n : ℕ} (hn : P.card ≤ n) : (f a,f b) ∈ chain R n := by
  classical
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hstep {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) (hst : s ≤ t) (i)
      (hi : MapsTo f (Icc s t) (C i)) : (f s,f t) ∈ R := by
    rcases hst.eq_or_lt with rfl | hlt
    · exact he _
    exact hR i _ _ (Cone.subarc hlt fun w hw => ⟨hd w (Icc_subset_Icc hs ht hw),hi hw⟩)
  suffices H : ∀ k (Q : Finset Plane), Q.card ≤ k → ∀ s ∈ Icc a b,
      (∀ t ∈ Icc s b, ∀ i, f t ∈ frontier (C i) → f t ∈ Q) → (f s,f b) ∈ chain R k by
    exact H n P hn a (left_mem_Icc.mpr hab) hp
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Q hQ s hs hmem
    obtain ⟨i,hi⟩ := hm s hs
    have hc' := hc.mono (Icc_subset_Icc_left hs.1)
    have hcompact (U : Set Plane) (hU : IsClosed U) : IsCompact (Icc s b ∩ f ⁻¹' U) :=
      isCompact_Icc.of_isClosed_subset (hc'.preimage_isClosed_of_isClosed isClosed_Icc hU)
        inter_subset_left
    by_cases hall : (Icc s b ∩ f ⁻¹' (C i)ᶜ).Nonempty
    swap
    · exact single he (hstep hs.1 le_rfl hs.2 i (fun t ht => by
        by_contra h; exact hall ⟨t,ht,h⟩)) k
    obtain ⟨t,⟨ht,hout⟩,ht'⟩ := (hcompact _ (ho i).isClosed_compl).exists_isLeast hall
    have hst : s < t := ht.1.lt_of_ne (fun h => hout (h ▸ hi))
    have hin : MapsTo f (Ico s t) (C i) := by
      intro u hu
      by_contra h
      exact hu.2.not_ge (ht' ⟨⟨hu.1,hu.2.le.trans ht.2⟩,h⟩)
    have hfr : f t ∈ frontier (C i) := by
      refine ⟨?_,fun h => hout (interior_subset h)⟩
      by_contra h
      obtain ⟨d,hd',hb⟩ := before hc' ⟨hst,ht.2⟩ isClosed_closure.isOpen_compl h
      exact hb (left_mem_Icc.mpr hd'.2.le) (subset_closure (hin hd'))
    have hqt := hmem t ht i hfr
    obtain ⟨j,hj⟩ := hm t ⟨hs.1.trans ht.1,ht.2⟩
    obtain ⟨d,hd',hJ⟩ := before hc' ⟨hst,ht.2⟩ (ho j) hj
    have hsd := hstep hs.1 (hd'.2.le.trans ht.2) hd'.1 i
      (fun _ hu => hin ⟨hu.1,hu.2.trans_lt hd'.2⟩)
    have hdt := hstep (hs.1.trans hd'.1) ht.2 hd'.2.le j hJ
    obtain ⟨r,⟨hr,hr'⟩,hmax⟩ := (hcompact {f t} isClosed_singleton).exists_isGreatest ⟨t,ht,rfl⟩
    change f r = f t at hr'
    have hk : 0 < k := (Finset.card_pos.mpr ⟨_,hqt⟩).trans_le hQ
    cases k with
    | zero => exact (lt_irrefl _ hk).elim
    | succ m =>
      refine ⟨f d,hsd,f t,hdt,?_⟩
      rcases hr.2.eq_or_lt with h | h
      · rw [h] at hr'
        rw [← hr']
        exact ⟨f b,he _,single he (he _) m⟩
      obtain ⟨e,he',hE⟩ := after hc' ⟨hr.1,h⟩ (ho j) (hr'.symm ▸ hj)
      have hre := hstep (hs.1.trans hr.1) he'.2 he'.1.le j hE
      rw [hr'] at hre
      have hcard : (Q.erase (f t)).card ≤ m := by
        have := Finset.card_erase_add_one hqt
        omega
      have hse : s ≤ e := hr.1.trans he'.1.le
      refine ⟨f e,hre,ih m (Nat.lt_succ_self m) _ hcard e ⟨hs.1.trans hse,he'.2⟩ ?_⟩
      intro u hu j hj
      have hus := Icc_subset_Icc_left hse hu
      exact Finset.mem_erase.mpr ⟨fun h => (he'.1.trans_le hu.1).not_ge (hmax ⟨hus,h⟩),
        hmem u hus j hj⟩

end DulacOmin.Resolution
