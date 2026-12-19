module

public import PeriodElimination.Growth
public import PeriodDomains.Formulas

@[expose] public section

/-!
# A sign tower over the integers with simultaneous height and degree bounds
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Elimination

open scoped BigOperators

open SharpLN.Delineation SharpPeriods.Height Finset Set SharpLN SharpLN.LN SharpPeriods.Boxes

open SharpLN.SmoothSA (Pol)

variable {n D b u : ℕ}

def Heights (s : Finset (Pol n)) (a : ℕ) := ∀ p ∈ s, Bound p a

theorem Heights.mono {s : Finset (Pol n)} {a c : ℕ} (h : Heights s a) (he : a ≤ c) :
    Heights s c := fun p hp => (h p hp).mono he

theorem tower_heights {s : Finset (Pol (n+1))} {t : Finset (Pol n)} {a : ℕ}
    (h : Valid u b) (hd : 4*D+8 ≤ b) (hs : ListBound s D)
    (hu : Heights s u) (ht : Heights t a) (ha : cap u b 12 ≤ a) : Heights (tower s D t) a := by
  intro p hp
  simp only [tower,Finset.mem_union,Finset.mem_image] at hp
  rcases hp with (hp | ⟨f,hf,rfl⟩) | ⟨g,hg,rfl⟩
  · exact (hu _ hp).mono ((h.lower _).trans ha)
  · exact ((lift_tall hs.degree hu hf).flat (lifting_degree hs.degree hf).vertical).mono
      ((flat_growth h hd).trans ha)
  · exact rename_bound _ (ht _ hg)

private theorem tower_image {s : Finset (Pol (n+1))} {t : Finset (Pol n)}
    (hs : ListBound s D) (ht : project (lifting s D) (D+1) ⊆ t) (hc : SharpLN.Delineation.Cylindrical t)
    (z : RealSpace (n+1)) :
    Fin.init '' region (tower s D t) z = region t (Fin.init z) := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (tower_mem.mp hw).1
  · intro hy
    obtain ⟨v, hv⟩ := tower_lift hs ht (hc.connected _) hy (z (Fin.last n))
    rw [Fin.snoc_init_self] at hv
    exact ⟨_, hv, Fin.init_snoc _ _⟩


theorem build {N : ℕ} (s : Finset (Pol N)) (hs : ListBound s D) (hu : Heights s u)
    (hv : Valid u b) (hbig : 4*Delineation.price N D+8 ≤ b) :
    ∃ T : SignTower N, s ⊆ T.tests N ∧ ∀ k ≤ N,
      ListBound (T.tests k) (Delineation.price N D) ∧ Heights (T.tests k) (cap u b (12*N)) := by
  classical
  induction N generalizing D u with
  | zero =>
    let t := Function.update (fun k => (∅ : Finset (Pol k))) 0 s
    have ht : t 0 = s := Function.update_self ..
    let T : SignTower 0 := ⟨t, fun k hk => by obtain rfl := Nat.eq_zero_of_le_zero hk; exact .point _,
      fun _ hk => by omega⟩
    refine ⟨T, by change s ⊆ t 0; rw [ht], ?_⟩
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp only [T,ht,mul_zero,cap_zero]
    exact ⟨hs.mono (by simp [Delineation.price,Delineation.power]),hu⟩
  | succ n ih =>
    let P := project (lifting s D) (D+1)
    have h := project_budget hs.card hs.degree
    have hh := price_step n D
    have hd : 4*D+8 ≤ b := by omega
    have ha : Heights P (cap u b 12) := fun _ hq =>
      (project_bound hs.degree hu hq).mono (project_growth hv hd)
    obtain ⟨T,ht,hb⟩ := ih P ⟨h.1,h.2⟩ ha (hv.grow 12) (by omega)
    rw [cap_add,show 12+12*n = 12*(n+1) by omega] at hb
    let t := Function.update T.tests (n+1) (tower s D (T.tests n))
    have htop : t (n+1) = tower s D (T.tests n) := Function.update_self ..
    have hbase (k) (hk : k ≤ n) : t k = T.tests k := Function.update_of_ne (by omega) ..
    have hc (k : ℕ) (hk : k ≤ n+1) : SharpLN.Delineation.Cylindrical (t k) := by
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · rw [htop]
        exact .step hs ht (T.cylindrical n le_rfl)
      · rw [hbase k (by omega)]
        exact T.cylindrical k (by omega)
    have hi (k : ℕ) (hk : k < n+1) (x) :
        Fin.init '' region (t (k+1)) x = region (t k) (Fin.init x) := by
      rw [hbase k (by omega)]
      rcases Nat.eq_or_lt_of_le (show k ≤ n by omega) with rfl | hk
      · rw [htop]
        exact tower_image hs ht (T.cylindrical _ le_rfl) x
      · rw [hbase (k+1) (by omega)]
        exact T.init_image k hk x
    refine ⟨⟨t,hc,hi⟩,?_,?_⟩
    · change s ⊆ t (n+1)
      rw [htop]
      exact tower_subset _ _ _
    · intro k hk
      change ListBound (t k) _ ∧ Heights (t k) _
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · rw [htop]
        exact ⟨(tower_bound hs (hb n le_rfl).1).mono hh,
          tower_heights hv hd hs hu (hb n le_rfl).2 (hv.mono (by omega))⟩
      · rw [hbase k (by omega)]
        exact ⟨(hb k (by omega)).1.mono (by omega),(hb k (by omega)).2⟩

end SharpPeriods.Elimination
