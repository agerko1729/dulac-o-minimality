import Short.DescentLie
import Short.DescentStepHeight

/-!
# Removing the recurrent jet blocks

Once the coefficient contraction stabilizes, the full moving ideal is
its extension. This loses no height and requires no bound on when a
given block is next selected.
-/

noncomputable section
open MvPolynomial AbelFormalization

namespace Short.Descent

variable {R : Type*} [CommRing R] [Algebra ℚ R] {h : ℕ} (d : Fin h → ℕ)

theorem stationary_extension {H : ℕ → Ideal (Jets R d)} {P : Ideal R}
    (hP : ∀ n, (H n).comap C = P) {pick : ℕ → Fin h}
    (hrecur : ∀ i n, ∃ m ≥ n, pick m = i) (hc : Carries d pick H)
    (hcan : ∀ n, Cancels d (H n)) : H 0 = P.map C := by
  by_contra hne
  obtain ⟨n, p, hp, hn, hf, a, ha⟩ := quotient_fixed_point d hP hrecur hc hne
  obtain ⟨c, hcz, k, hk⟩ := fixed_point_certificate d hp hn hf ha
  exact hcz (cancels_reduce d (hP n) (hcan n) hk)

theorem eventual_extension [IsNoetherianRing R] (H : ℕ → Ideal (Jets R d))
    (hmono : Monotone (fun n => (H n).comap C)) {pick : ℕ → Fin h}
    (hrecur : ∀ i n, ∃ m ≥ n, pick m = i) (hc : Carries d pick H)
    (hcan : ∀ n, Cancels d (H n)) :
    ∃ N, ∀ n ≥ N, H n = ((H N).comap C).map C := by
  obtain ⟨N, hN⟩ := coeff_stabilizes _ hmono
  refine ⟨N, fun n hn => ?_⟩
  let H' := fun m => H (n+m)
  let pick' := fun m => pick (n+m)
  have hp : ∀ m, (H' m).comap C = (H N).comap C :=
    fun m => hN (n+m) (by omega)
  have hr : ∀ i k, ∃ m ≥ k, pick' m = i := by
    intro i k
    obtain ⟨m, hm, hi⟩ := hrecur i (n+k)
    exact ⟨m-n, by omega, by simpa only [pick', Nat.add_sub_of_le (show n ≤ m by omega)] using hi⟩
  have hc' : Carries d pick' H' := by
    intro m p hp'
    simpa only [pick', H', Nat.add_assoc] using hc (n+m) p hp'
  exact stationary_extension d hp hr hc' (fun m => hcan (n+m))

theorem contraction_height [IsNoetherianRing R] (H : ℕ → Ideal (Jets R d))
    (hmono : Monotone (fun n => (H n).comap C)) {pick : ℕ → Fin h}
    (hrecur : ∀ i n, ∃ m ≥ n, pick m = i) (hc : Carries d pick H)
    (hcan : ∀ n, Cancels d (H n)) :
    ∃ N, (H 0).height ≤ ((H N).comap C).height := by
  obtain ⟨N, hN⟩ := eventual_extension d H hmono hrecur hc hcan
  refine ⟨N, (hc.heights (Nat.zero_le N)).trans_eq ?_⟩
  exact (congrArg Ideal.height (hN N le_rfl)).trans (mvPolynomial_height_map_C _)

end Short.Descent
