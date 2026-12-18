import Short.Perturb
import AbelFormalization.WeightedDeformation

/-! Removal of a centre variable by Laurent inversion and specialization. -/

noncomputable section
open AbelFormalization
namespace Short.Flat

variable {K D : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [CommRing D]

def specialized (e : LaurentPolynomial D ≃+* LaurentPolynomial D)
    (I : Ideal (Polynomial D)) : Ideal D :=
  (((I.map Polynomial.toLaurent).map e.toRingHom).comap Polynomial.toLaurent).map
    (Polynomial.evalRingHom 0)

theorem specialized_height [IsNoetherianRing D]
    (e : LaurentPolynomial D ≃+* LaurentPolynomial D)
    (I : Ideal (Polynomial D)) : I.height ≤ (specialized e I).height := by
  let J := I.map Polynomial.toLaurent
  let U := J.map e.toRingHom
  calc
    I.height ≤ (J.comap Polynomial.toLaurent).height :=
      Ideal.height_mono Ideal.le_comap_map
    _ = J.height := idealHeight_localization_under (Submonoid.powers (Polynomial.X : Polynomial D)) J
    _ = U.height := (e.height_map J).symm
    _ = (U.comap Polynomial.toLaurent).height :=
      (idealHeight_localization_under (Submonoid.powers (Polynomial.X : Polynomial D)) U).symm
    _ ≤ _ := polynomial_height_le_eval_zero_of_saturated _ (laurentPolynomial_comap_cancel_X U)

theorem polynomial_mod {x t : K} (hx : 2 ≤ x) (f : D →+* K)
    (hf : ∀ a, Mod x (f a)) (ht : Mod x t) (p : Polynomial D) :
    Mod x (Polynomial.eval₂ f t p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact hp.add hq hx
  | monomial n c => rw [Polynomial.eval₂_monomial]; exact (hf c).mul (ht.pow n hx) hx

theorem polynomial_at_zero {x t : K} (hx : 2 ≤ x) (f : D →+* K)
    (hf : ∀ a, Mod x (f a)) (ht : Negl x t) (p : Polynomial D) :
    Negl x (Polynomial.eval₂ f t p - f (p.eval 0)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, Polynomial.eval_add, map_add]; exact hp.diff_add hq hx
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, Polynomial.eval_monomial]
    cases n with
    | zero => simp only [pow_zero, mul_one, sub_self]; exact Negl.zero _
    | succ n =>
      rw [zero_pow (Nat.succ_ne_zero _), mul_zero, map_zero, sub_zero, pow_succ]
      exact (hf c).mul_negl ((ht.mod.pow n hx).mul_negl ht hx) hx

theorem laurent_mod {x : K} (hx : 2 ≤ x) (f : D →+* K)
    (hf : ∀ a, Mod x (f a)) (t : Kˣ) (ht : Mod x (t : K)) (hi : Mod x (↑(t⁻¹) : K))
    (p : LaurentPolynomial D) : Mod x (LaurentPolynomial.eval₂ f t p) := by
  induction p using LaurentPolynomial.induction_on_mul_T with | _ p n
  rw [map_mul, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T_neg_n]
  exact (polynomial_mod hx f hf ht p).mul (hi.pow n hx) hx

theorem laurent_transfer [IsNoetherianRing D]
    (e : LaurentPolynomial D ≃+* LaurentPolynomial D) {x y : K}
    (hy : 2 ≤ y) (hyx : y ≤ x) (f : D →+* K) (hf : ∀ a, Mod y (f a))
    (t : Kˣ) (ht : Negl y (t : K)) (hi : Mod x (↑(t⁻¹) : K)) :
    (hspan x ((LaurentPolynomial.eval₂ f t).comp
      (e.toRingHom.comp Polynomial.toLaurent))).height ≤ (hspan y f).height := by
  let L := LaurentPolynomial.eval₂ f t
  let I := hspan x (L.comp (e.toRingHom.comp Polynomial.toLaurent))
  let hx := hy.trans hyx
  let hm := laurent_mod hx f (fun c => (hf c).mono hy hyx) t (ht.mod.mono hy hyx) hi
  have hu : (I.map Polynomial.toLaurent).map e.toRingHom ≤ ideal x hx L hm := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    intro p hp
    exact hp
  apply (specialized_height e I).trans
  apply Ideal.height_mono
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  have hh : Negl x (LaurentPolynomial.eval₂ f t (Polynomial.toLaurent p)) := hu hp
  rw [LaurentPolynomial.eval₂_toLaurent] at hh
  change p.eval 0 ∈ hspan y f
  apply Ideal.subset_span
  change Negl y (f (p.eval 0))
  simpa only [sub_sub_cancel] using
    (hh.mono hy hyx).sub (polynomial_at_zero hy f hf ht p) hy

end Short.Flat
