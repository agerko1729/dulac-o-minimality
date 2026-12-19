module

public import PeriodDomains.Signs

@[expose] public section

/-!
# A simultaneous cylindrical refinement at all prefix lengths

One construction in dimension N also supplies the test families
at every level from zero to N. Projection of each sign region onto
an earlier level gives an entire region at that level.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Delineation
open SharpLN.SmoothSA (Pol)

namespace SharpPeriods.Boxes

variable {n k N D : ℕ}

/-- The projection property is stated at adjacent levels. -/
structure SignTower (N : ℕ) where
  tests : (k : ℕ) → Finset (Pol k)
  cylindrical : ∀ k ≤ N, Cylindrical (tests k)
  init_image : ∀ k < N, ∀ x,
    Fin.init '' region (tests (k+1)) x = region (tests k) (Fin.init x)

namespace SignTower

theorem image (T : SignTower N) (h : k ≤ n) (hn : n ≤ N) (x : RealSpace n) :
    Formula.front h '' region (T.tests n) x = region (T.tests k) (Formula.front h x) := by
  induction n, h using Nat.le_induction with
  | base =>
    have he : Formula.front (le_rfl : k ≤ k) = id := rfl
    rw [he, image_id]
    rfl
  | succ n h ih =>
    have he : Formula.front (show k ≤ n + 1 by omega) = Formula.front h ∘ Fin.init := rfl
    rw [he, image_comp, T.init_image _ (by omega), ih (by omega)]
    rfl

private theorem tower_image {s : Finset (Pol (n+1))} {t : Finset (Pol n)}
    (hs : ListBound s D) (ht : project (lifting s D) (D+1) ⊆ t) (hc : Cylindrical t)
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

/-- The input is enlarged at the top. All levels obey the very
same bound, including levels with no original input tests. -/
theorem build (s : Finset (Pol N)) (hs : ListBound s D) :
    ∃ T : SignTower N, s ⊆ T.tests N ∧ ∀ k ≤ N, ListBound (T.tests k) (Delineation.price N D) := by
  classical
  induction N generalizing D with
  | zero =>
    let t := Function.update (fun k => (∅ : Finset (Pol k))) 0 s
    have ht : t 0 = s := Function.update_self ..
    let T : SignTower 0 := ⟨t, fun k hk => by obtain rfl := Nat.eq_zero_of_le_zero hk; exact .point _,
      fun _ hk => by omega⟩
    refine ⟨T, by change s ⊆ t 0; rw [ht], ?_⟩
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    change ListBound (t 0) _
    rw [ht]
    exact hs.mono (by simp [Delineation.price, power])
  | succ n ih =>
    let P := project (lifting s D) (D+1)
    have h := project_budget hs.card hs.degree
    obtain ⟨T, ht, hb⟩ := ih P ⟨h.1, h.2⟩
    let t := Function.update T.tests (n+1) (tower s D (T.tests n))
    have htop : t (n+1) = tower s D (T.tests n) := Function.update_self ..
    have hbase (k) (hk : k ≤ n) : t k = T.tests k := Function.update_of_ne (by omega) ..
    have hc (k : ℕ) (hk : k ≤ n+1) : Cylindrical (t k) := by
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
    refine ⟨⟨t, hc, hi⟩, ?_, ?_⟩
    · change s ⊆ t (n+1)
      rw [htop]
      exact tower_subset _ _ _
    · intro k hk
      change ListBound (t k) _
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · rw [htop]
        exact (tower_bound hs (hb n le_rfl)).mono (price_step n D)
      · rw [hbase k (by omega)]
        exact (hb k (by omega)).mono ((Nat.le_add_left _ _).trans (price_step n D))

/-- Total cost in §5.1, with repetitions counted across cells and levels. -/
def total (T : SignTower N) := ∑ k ∈ Finset.range (N+1), levelCost (T.tests k)

theorem total_le (T : SignTower N) (h : ∀ k ≤ N, ListBound (T.tests k) (Delineation.price N D)) :
    2 * T.total ≤ (D + 2)^cadExponent N := by
  apply Nat.le_of_mul_le_mul_left (c := N + 1) _ (by omega)
  unfold total
  rw [Finset.mul_sum, Finset.mul_sum]
  have he := Finset.sum_le_sum (s := Finset.range (N+1)) (fun k hk =>
    levelCost_le (show k ≤ N by have := Finset.mem_range.mp hk; omega)
      (h k (by have := Finset.mem_range.mp hk; omega)))
  simpa using he

end SignTower

end SharpPeriods.Boxes
