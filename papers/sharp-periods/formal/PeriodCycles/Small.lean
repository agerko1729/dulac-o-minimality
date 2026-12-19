module

public import PeriodCycles.Mesh
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Uniformly small representatives

For any open relation containing the diagonal, all
sufficiently fine subdivisions of a chain have each
simplex contained pointwise in that relation. Only
compactness of the domain simplex is needed.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Filter
open scoped Topology

namespace Chains

variable {p n : ℕ} {D : ℝ} {X : Type} [TopologicalSpace X]

def small (R : Set (X × X)) (n : ℕ) : Set (Simp X n) := {σ | ∀ x y, (σ x,σ y) ∈ R}

theorem width_dist {σ : Simp (Delta p) n} (h : Width σ D) (x y : Delta n) :
    dist (coordinates p (σ x)) (coordinates p (σ y)) ≤ D := by
  refine (dist_pi_le_iff (width_nonneg h)).mpr (fun i => ?_)
  rw [Real.dist_eq,abs_le]
  exact ⟨by change -D ≤ (σ x).weights i - (σ y).weights i; linarith [h y x i],h x y i⟩

theorem separation {R : Set (X × X)} (hR : IsOpen R) (hd : ∀ x : X, (x,x) ∈ R) (σ : Simp X n) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, dist (coordinates n x) (coordinates n y) < r → (σ x,σ y) ∈ R := by
  let B : Set (Delta n × Delta n) := {z | (σ z.1,σ z.2) ∉ R}
  have hB : IsCompact B := (hR.isClosed_compl.preimage (σ.continuous.prodMap σ.continuous)).isCompact
  let f (z : Delta n × Delta n) := dist (coordinates n z.1) (coordinates n z.2)
  have hf : Continuous f := ((coordinates n).continuous.comp continuous_fst).dist
    ((coordinates n).continuous.comp continuous_snd)
  by_cases hne : B.Nonempty
  · obtain ⟨z,hz,hm⟩ := hB.exists_isMinOn hne hf.continuousOn
    have hp : 0 < f z := dist_pos.mpr (fun he => hz (by rw [(coordinates_emb n).injective he]; exact hd _))
    refine ⟨f z,hp,fun x y h => by_contra fun hn => ?_⟩
    exact (not_lt_of_ge (hm (show (x,y) ∈ B from hn))) h
  exact ⟨1,zero_lt_one,fun x y _ => by_contra fun hn => hne ⟨(x,y),hn⟩⟩

theorem small_atom {R : Set (X × X)} (hR : IsOpen R) (hd : ∀ x : X, (x,x) ∈ R) (σ : Simp X n) :
    ∀ᶠ k in atTop, repeated X n k (atom σ) ∈ supports (small R n) := by
  obtain ⟨r,hr,h⟩ := separation hR hd σ
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg n) (ratio_lt_one n)
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with k hk
  have he : atom σ = mapping σ n (fundamental n) := by simp [fundamental]
  rw [he,repeated_natural]
  refine supports_push ?_ (repeated_narrow n k)
  exact fun τ hτ x y => h _ _ ((width_dist hτ.2 x y).trans_lt hk)

theorem small_chain {R : Set (X × X)} (hR : IsOpen R) (hd : ∀ x : X, (x,x) ∈ R) (c : Chain X n) :
    ∀ᶠ k in atTop, repeated X n k c ∈ supports (small R n) := by
  have h : ∀ᶠ k in atTop, ∀ σ ∈ c.support, repeated X n k (atom σ) ∈ supports (small R n) :=
    (eventually_all_finset c.support).mpr fun σ _ => small_atom hR hd σ
  exact h.mono fun _ hk => apply_supported _ (S := ↑c.support) hk (fun _ hi => hi)

theorem small_representative {A : Set X} {R : Set (X × X)} (hR : IsOpen R) (hd : ∀ x : X, (x,x) ∈ R)
    (v : H A n) : ∃ c ∈ supports (small R n), Represents A n c v := by
  obtain ⟨c,hc⟩ := representative A n v
  obtain ⟨k,hk⟩ := (small_chain hR hd c).exists
  exact ⟨_,hk,repeated_represents hc k⟩

end Chains

end SharpPeriods.Cycles
