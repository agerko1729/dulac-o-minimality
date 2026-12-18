-- The finite sum identity is adapted from Chernikov's RealTransferJetSubstitution
-- (acf1a5a, Apache 2.0).
import Short.HermiteGerm
import AbelFormalization.CentralPolynomialEquiv

noncomputable section

namespace AbelFormalization

open Set Filter
open scoped Topology

def stirJet (A : ℝ → ℝ) (u : ℝ) {d : ℕ} (r : Fin d) : ℝ :=
  ∑ j : Fin d, centralSignedStirlingMatrix ℝ d r j * iteratedDeriv (j.val + 1) A u

theorem stirJet_eq_sum (A : ℝ → ℝ) (u : ℝ) {d : ℕ} (r : Fin d) :
    stirJet A u r = ∑ j ∈ Finset.range (r.val + 2),
      (signedStirling (r.val + 1) j : ℝ) * iteratedDeriv j A u := by
  classical
  symm
  unfold stirJet centralSignedStirlingMatrix
  rw [Finset.sum_range_succ']
  have hrpos : 1 ≤ r.val + 1 := by omega
  simp only [signedStirling_zero hrpos, Int.cast_zero, zero_mul, add_zero]
  have hfin :
      (∑ j : Fin d,
        (if j ≤ r then
            (signedStirling (r.val + 1) (j.val + 1) : ℝ)
          else 0) *
        iteratedDeriv (j.val + 1) A u) =
      ∑ j ∈ Finset.range d,
        if j ≤ r.val then
          (signedStirling (r.val + 1) (j + 1) : ℝ) *
            iteratedDeriv (j + 1) A u
        else 0 := by
    simpa using (Fin.sum_univ_eq_sum_range
      (fun j => if j ≤ r.val then
        (signedStirling (r.val + 1) (j + 1) : ℝ) *
          iteratedDeriv (j + 1) A u
        else 0) d)
  rw [hfin, ← Finset.sum_filter]
  have hfilter :
      (Finset.range d).filter (fun j => j ≤ r.val) =
        Finset.range (r.val + 1) := by
    ext j
    simp
    omega
  rw [hfilter]

theorem IsAbel.stirJet_transport {A : ℝ → ℝ} (hA : IsAbel A)
    {u : ℝ} (hu : 0 < u) {d : ℕ} (r : Fin d) :
    (E u) ^ (r.val + 1) * iteratedDeriv (r.val + 1) A (E u) = stirJet A u r := by
  have h := hA.iteratedDeriv_transport_normalized (r.val + 1) (by omega) u hu
  rw [polynomialJet_descPochhammer, Real.exp_nat_mul] at h
  rw [stirJet_eq_sum]
  exact h

def jetEstimate (A : ℝ → ℝ) (x : ℕ → ℝ) {d : ℕ}
    (Y : Fin d → ℕ → ℝ) : Prop :=
  ∀ r, ∃ C : ℝ, ∀ᶠ n in atTop,
    |x n ^ (r.val + 1) * Y r n - stirJet A (L (x n)) r| ≤ C * (1 + L (x n)) / x n

theorem IsAbel.pureJetEstimate {A : ℝ → ℝ} (hA : IsAbel A) {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop) (d : ℕ) :
    jetEstimate A x (fun (r : Fin d) n => iteratedDeriv (r.val + 1) A (x n)) := by
  intro r
  refine ⟨0,?_⟩
  filter_upwards [hx.eventually (eventually_gt_atTop 1)] with n hn
  have h := hA.stirJet_transport (u := L (x n)) (Real.log_pos hn) r
  rw [E_L (by linarith)] at h
  simp [h]

/-- Hyperreal evaluation of the positive order Stirling matrix. -/
theorem hyper_stirJet (A : ℝ → ℝ) (u : ℕ → ℝ) {d : ℕ} (r : Fin d) :
    Hyperreal.ofSeq (fun n => stirJet A (u n) r) =
      ∑ j : Fin d, centralSignedStirlingMatrix Hyperreal d r j *
        Hyperreal.ofSeq (fun n => iteratedDeriv (j.val + 1) A (u n)) := by
  let φ : (ℕ → ℝ) →+* Hyperreal := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
  let f : Fin d → ℕ → ℝ := fun j n =>
    centralSignedStirlingMatrix ℝ d r j * iteratedDeriv (j.val + 1) A (u n)
  have he : (fun n => stirJet A (u n) r) = ∑ j : Fin d, f j := by
    funext n
    simp [f, stirJet]
  rw [he]
  change φ (∑ j, f j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (centralSignedStirlingMatrix ℝ d r j : Hyperreal) *
    Hyperreal.ofSeq (fun n => iteratedDeriv (j.val + 1) A (u n)) = _
  have heq : (centralSignedStirlingMatrix ℝ d r j : Hyperreal) =
      centralSignedStirlingMatrix Hyperreal d r j := by
    by_cases h : j ≤ r
    · simp only [centralSignedStirlingMatrix, ite_eq_left h]
      exact map_intCast Hyperreal.coeRingHom _
    · simp [centralSignedStirlingMatrix,h]
  rw [heq]

theorem jetEstimate.hyper {A : ℝ → ℝ} {x : ℕ → ℝ} {d : ℕ}
    {Y : Fin d → ℕ → ℝ} (h : jetEstimate A x Y) (r : Fin d) :
    ∃ C : ℝ,
      |(Hyperreal.ofSeq x) ^ (r.val + 1) * Hyperreal.ofSeq (Y r) -
       ∑ j : Fin d, centralSignedStirlingMatrix Hyperreal d r j *
        Hyperreal.ofSeq (fun n => iteratedDeriv (j.val + 1) A (L (x n)))| ≤
      (C : Hyperreal) * (1 + Hyperreal.ofSeq (fun n => L (x n))) / Hyperreal.ofSeq x := by
  obtain ⟨C,hC⟩ := h r
  refine ⟨C,?_⟩
  rw [← hyper_stirJet, abs_le]
  have h' := hC.filter_mono Nat.hyperfilter_le_atTop
  have he : (Hyperreal.ofSeq x) ^ (r.val + 1) =
      Hyperreal.ofSeq (fun n => x n ^ (r.val + 1)) := by
    exact (map_pow (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) x (r.val+1)).symm
  rw [he]
  exact ⟨Hyperreal.ofSeq_le_ofSeq.mpr (h'.mono fun _ h' => (abs_le.mp h').1),
    Hyperreal.ofSeq_le_ofSeq.mpr (h'.mono fun _ h' => (abs_le.mp h').2)⟩

end AbelFormalization
