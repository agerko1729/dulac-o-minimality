module

public import PeriodHeight.System
public import PeriodHeight.Reduction

@[expose] public section

/-!
# Bounded integer data for the weighted volume

The curvature is zero over the polynomial ring. The
retained coordinates are actual Lebesgue moments and
recover the weighted volume by a rational row over the integers.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset Set MvPolynomial Volumes Flat Flat.Volume

variable {m d l : ℕ}

def degree (m d l : ℕ) := 4^rank m d l * deg m d (l+2)

def height (m d l : ℕ) := heightCap (rank m d l) (deg m d (l+2)) (rawSize m d l)

def charge (m d l : ℕ) := (1 + rank m d l * outSize m d l) * height m d l

theorem degree_le (m d l : ℕ) : degree m d l ≤ finalSize m d l :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (states_le m d (l+2))) (deg_le ..)

structure IntegralData (D : Sys m d l) (s : Finset (J m d l)) (L : Values m d l) : Prop where
  data : Certified D s L
  numerators : D.size (degree m d l)
  constants : Arithmetic D (charge m d l)
  row : ∀ i, Good (L i) (l+1+degree m d l) (charge m d l)

def Claims : Prop :=
  ∀ m d l, 0 < d → ∃ (D : Sys m d l) (s : Finset (J m d l)) (L : Values m d l), IntegralData D s L

theorem integer_volume : Claims := by
  intro m d l hd
  obtain ⟨B, hB⟩ := source (m := m) (l := l) hd
  obtain ⟨E, hf, hk, hs, ho, hu⟩ := integer_reduction _ _ B _ _ hB.degree hB.height
  have hh : E.bounded (degree m d l) := by simpa only [J, Fintype.card_fin, degree] using hk
  have ht : Scale E (height m d l) := by simpa only [J, Fintype.card_fin, height] using hs
  have hlim := Stage.enlarge hh (degree_le m d l)
  let U := Flat.Volume.interior E.system
  have ha : IsOpen U := ho.inter ((admissible_open m d l).preimage (reading m d l).continuous)
  have hsub : U ⊆ E.system.regular := inter_subset_left
  have hr : U ⊆ Flat.Volume.interior B := fun _ hx => ⟨E.valid hx.1, hx.2⟩
  obtain ⟨hv, hrec⟩ := E.transport ha hsub (hB.solution.restrict hr)
  obtain ⟨L, hl, hL⟩ := Height.output (m := m) (d := d) (l := l)
  have hg : ∀ i, (L i).totalDegree ≤ l+1 := fun i => (hl i).1
  have hcert : Certified E.system E.active (push L E.back) := by
    refine ⟨hlim.2.1, hf.1, hu, ha, hv, push_degree hg hlim.2.2, fun x hx => ?_⟩
    have hden : eval x (denom m d l) ≠ 0 := by rw [← hB.den_eq]; exact E.valid hx.1
    have he := hrec x hx
    unfold Flat.times Flat.scaled at he
    rw [push_value, he, pairing_scale, hL x hden hx.2]
  refine ⟨E.system, E.active, push L E.back, hcert, hh.2.1,
    ht.current.mono (Nat.le_mul_of_pos_left _ (by omega)), fun i =>
      ⟨push_degree hg hh.2.2 i, ?_⟩⟩
  refine (Bound.sum univ (fun k _ => (hl k).2.mul (ht.back k i))).mono ?_
  simp only [card_univ, J, Fintype.card_fin, charge, add_mul, one_mul, mul_assoc]
  exact Nat.le_add_left ..

end SharpPeriods.Height
