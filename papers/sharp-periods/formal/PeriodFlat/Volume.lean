module

public import PeriodFlat.Theorem
public import PeriodFlat.Output

@[expose] public section

/-!
# Flat equations for the moving-volume approximation

Only the nonvanishing of one bounded-degree polynomial is
required in addition to admissibility. The vector consists of
actual moments with some coordinates set to zero. The output
is recovered by rational functions with that same denominator.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Volumes Set


namespace Volume

variable {m d l : ℕ}

abbrev Sys (m d l : ℕ) := Data (arity m d l) (J m d l)

def interior (D : Sys m d l) := D.regular ∩ decode ⁻¹' admissible m d l

def finalSize (m d l : ℕ) := 4^count m d (l+2) * inputSize m d l

structure Certified (D : Sys m d l) (s : Finset (J m d l)) (L : Values m d l) : Prop where
  degree : D.size (finalSize m d l)
  flat : D.ZeroCurvature
  generic : Dense D.regular
  opens : IsOpen (interior D)
  solution : D.Solution (interior D) (cut s moments)
  outputs : ∀ i, (L i).totalDegree ≤ l+1+finalSize m d l
  identity : ∀ x ∈ interior D, eval x D.den * approximation (decode x) = pairing L x (cut s moments x)

def Claims : Prop :=
  ∀ m d l, 0 < d → rank m d l ≤ count m d (l+2) ∧
    ∃ (D : Sys m d l) (s : Finset (J m d l)) (L : Values m d l), Certified D s L

theorem flat_volume : Claims := by
  intro m d l hd
  obtain ⟨T⟩ := exists_pivot m d (l+2) hd
  obtain ⟨A, hA⟩ := T.has_system hd (by omega)
  obtain ⟨h, hh, he⟩ := T.discriminant_degree (index m d l)
  have ht : ∀ x, eval x h = T.discriminant (decode x) := he
  have hn : h ≠ 0 := by
    let x := flatten T.base ∘ (index m d l).symm
    have he' : decode x = T.base := by funext i j; simp [decode, x, flatten]
    intro h'
    have hb := ht x
    rw [he', h', map_zero] at hb
    exact T.regular_base hb.symm
  let B := base A h hn
  have hb := degree hA hn (hh.trans (rows_le _ _ _))
  have hr := states_le m d (l+2)
  obtain ⟨E, hf, hk, ho, hu⟩ := rational_reduction _ _ B _ hb
  have hlim : E.bounded (finalSize m d l) := by
    refine Stage.enlarge hk (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ?_))
    simpa only [J, rank, Fintype.card_fin] using hr
  let U := interior E.system
  have ha : IsOpen U := ho.inter ((admissible_open m d l).preimage (reading m d l).continuous)
  have hs : U ⊆ E.system.regular := inter_subset_left
  have h₀ := solution hA hn ht (hs.trans E.valid) (fun x hx => Transport.admissible_boundary hx.2)
  obtain ⟨hv, hrec⟩ := E.transport ha hs h₀
  obtain ⟨L, hl, hL⟩ := output T
  refine ⟨hr, E.system, E.active, push L E.back, hlim.2.1, hf.1, hu, ha, hv,
    push_degree hl hlim.2.2, fun x hx => ?_⟩
  have hx' : decode x ∈ T.regular := by
    have he' := E.valid hx.1
    rw [show B.regular = _ from base_regular hn] at he'
    change T.discriminant (decode x) ≠ 0
    rwa [← ht]
  have he' := hrec x hx
  unfold times scaled at he'
  rw [push_value, he', pairing_scale, hL _ hx' hx.2]

end Volume

end SharpPeriods.Flat
