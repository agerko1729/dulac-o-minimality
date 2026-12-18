import Short.DescentHeight
import Short.DescentTransfer

/-!
# Height transfer through all recurrent blocks

The block schedule, the ordered-field scales, the scaling factors, and
the old and new evaluations in each step are all explicit.
-/

noncomputable section
open MvPolynomial

namespace Short.Descent
open Short.Flat

variable {R K : Type*} [CommRing R] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {h : ℕ} (d : Fin h → ℕ)

abbrev first (i : Fin h) : JetIndex d := Sum.inl ⟨i, (0 : Fin (d i + 1))⟩

lemma moderate_prod {ι : Type*} (s : Finset ι) {x : K} (hx : 2 ≤ x) (f : ι → K)
    (hm : ∀ i ∈ s, Mod x (f i)) : Mod x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Mod.one x
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hm i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))) hx

theorem cancel_first {x : K} (hx : 2 ≤ x)
    (F : Jets R d →+* K) (hm : ∀ p, Mod x (F p))
    (hn : ∀ i, F (X (first d i)) ≠ 0)
    (hi : ∀ i, Mod x (F (X (first d i)))⁻¹) :
    Cancels d (ideal x hx F hm) := by
  intro c k hp
  have hpn : F (firstProduct R d) ≠ 0 := by
    rw [firstProduct, map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  have hpi : Mod x (F (firstProduct R d))⁻¹ := by
    rw [firstProduct, map_prod, ← Finset.prod_inv_distrib]
    exact moderate_prod _ hx _ (fun i _ => hi i)
  change Negl x (F (C c * firstProduct R d ^ k)) at hp
  rw [map_mul, map_pow] at hp
  have hz := hp.mul_mod (hpi.pow k hx) hx
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hpn, one_pow, mul_one] at hz
  exact hz

/-- Recurrent transport for general ring-homomorphism evaluations. -/
theorem recurrent_flat_height [IsNoetherianRing R] [Algebra ℚ R]
    (pick : ℕ → Fin h) (hrecur : ∀ i n, ∃ m ≥ n, pick m = i)
    (x q : ℕ → K) (hx : ∀ n, 2 ≤ x n) (hdec : ∀ n, x (n+1) ≤ x n)
    (hq : ∀ n, q n ≠ 0) (hmq : ∀ n, Mod (x n) (q n))
    (hiq : ∀ n, Negl (x (n+1)) (q n)⁻¹)
    (F : ℕ → Jets R d →+* K) (hm : ∀ n p, Mod (x n) (F n p))
    (hC : ∀ n c, F n (C c) = F (n+1) (C c))
    (hX : ∀ n v, q n ^ Wt (size d) (pick n) v * F n (X v) =
      F (n+1) (stirBlock (size d) (pick n) (X v)))
    (hn : ∀ n i, F n (X (first d i)) ≠ 0)
    (hi : ∀ n i, Mod (x n) (F n (X (first d i)))⁻¹) :
    ∃ N, (ideal (x 0) (hx 0) (F 0) (hm 0)).height ≤
      ((ideal (x N) (hx N) (F N) (hm N)).comap C).height := by
  let H := fun n => ideal (x n) (hx n) (F n) (hm n)
  have hc : Carries d pick H := fun n _ hp =>
    flat_block_transfer d (pick n) (hx (n+1)) (hdec n) (hq n) (hmq n) (hiq n)
      (F n) (F (n+1)) (hm (n+1)) (hC n) (hX n) hp
  have hmono : Monotone (fun n => (H n).comap C) := by
    apply monotone_nat_of_le_succ
    intro n c hc'
    change Negl (x n) (F n (C c)) at hc'
    change Negl (x (n+1)) (F (n+1) (C c))
    rw [← hC n]
    exact hc'.mono (hx (n+1)) (hdec n)
  exact contraction_height d H hmono hrecur hc
    (fun n => cancel_first d (hx n) (F n) (hm n) (hn n) (hi n))

end Short.Descent
