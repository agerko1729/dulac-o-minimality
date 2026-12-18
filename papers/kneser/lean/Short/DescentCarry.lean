import Short.DescentQuotient
import Short.DescentStirling

/-! Passing one-block propagation and cancellation to the coefficient quotient. -/

noncomputable section
open MvPolynomial AbelFormalization

namespace Short.Descent

variable {R : Type*} [CommRing R] {h : ℕ}

abbrev size (d : Fin h → ℕ) (i : Fin h) := d i + 1
abbrev JetIndex (d : Fin h → ℕ) := CentralPolynomialIndex (Fin h) (size d) Empty
abbrev Jets (R : Type*) [CommRing R] (d : Fin h → ℕ) := MvPolynomial (JetIndex d) R

def firstProduct (R : Type*) [CommRing R] (d : Fin h → ℕ) : Jets R d :=
  ∏ b : Fin h, X (Sum.inl ⟨b, (0 : Fin (d b + 1))⟩)

variable (d : Fin h → ℕ)

lemma reduce_firstProduct (P : Ideal R) :
    reduce P (firstProduct R d) = firstProduct (R ⧸ P) d := by
  simp [firstProduct, reduce]

abbrev blockStep (i : Fin h) (p : Jets R d) : Jets R d :=
  stirBlock (size d) i (low (Wt (size d) i) p)

def Carries (pick : ℕ → Fin h) (H : ℕ → Ideal (Jets R d)) : Prop :=
  ∀ n p, p ∈ H n → blockStep d (pick n) p ∈ H (n+1)

def Cancels (I : Ideal (Jets R d)) : Prop :=
  ∀ c k, C c * firstProduct R d ^ k ∈ I → C c ∈ I

theorem carries_reduce {H : ℕ → Ideal (Jets R d)} {P : Ideal R}
    (hle : ∀ n, P ≤ (H n).comap C) {pick : ℕ → Fin h} (hc : Carries d pick H) :
    Carries d pick (fun n => (H n).map (reduce P)) := by
  intro n q hq
  obtain ⟨p, hp, he, hs⟩ := exists_lift_same_support (hle n) hq
  have hl := reduce_low_of_support (P := P) (Wt (size d) (pick n)) p (he.symm ▸ hs)
  have he' : reduce P (blockStep d (pick n) p) = blockStep d (pick n) q := by
    unfold blockStep
    rw [show reduce P (stirBlock (size d) (pick n) (low (Wt (size d) (pick n)) p)) =
        stirBlock (size d) (pick n) (reduce P (low (Wt (size d) (pick n)) p)) from
        map_stirBlock _ _ _ _, hl, he]
  rw [← he']
  exact Ideal.mem_map_of_mem _ (hc n p hp)

theorem cancels_reduce {I : Ideal (Jets R d)} {P : Ideal R} (he : I.comap C = P)
    (hc : Cancels d I) {c : R ⧸ P} {k : ℕ}
    (hm : C c * firstProduct (R ⧸ P) d ^ k ∈ I.map (reduce P)) : c = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← he]
  apply hc a k
  apply (reduce_mem_iff he.ge _).mp
  simpa only [map_mul, map_pow, reduce_firstProduct, reduce, map_C] using hm

/-- In a stationary coefficient quotient any failure of extension
produces a homogeneous global Stirling invariant. -/
theorem quotient_fixed_point {H : ℕ → Ideal (Jets R d)} {P : Ideal R}
    (hP : ∀ n, (H n).comap C = P) {pick : ℕ → Fin h}
    (hrecur : ∀ i n, ∃ m ≥ n, pick m = i) (hc : Carries d pick H)
    (hne : H 0 ≠ P.map C) :
    ∃ n p, p ∈ (H n).map (reduce P) ∧ p ≠ 0 ∧
      terminalGlobalStirlingEquiv (R ⧸ P) (Fin h) (size d) Empty p = p ∧
      ∃ a, IsWeightedHomogeneous (terminalGlobalWeight (Fin h) (size d) Empty) p a := by
  have hne' : (H 0).map (reduce P) ≠ ⊥ :=
    fun hh => hne (eq_extension_of_map_eq_bot (hP 0).ge hh)
  obtain ⟨p, hp, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
  exact stir_descent (R := R ⧸ P) (K := Empty) (size d) pick hrecur
    (fun n => ↑((H n).map (reduce P)))
    (carries_reduce d (fun n => (hP n).ge) hc) hp hn

end Short.Descent
