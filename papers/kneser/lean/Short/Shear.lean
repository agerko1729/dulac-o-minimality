import Short.Blowup

noncomputable section
open AbelFormalization MvPolynomial
namespace Short.Flat
variable {K R σ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [CommRing R]
local notation "D" => MvPolynomial σ R

def shear (w : σ → ℕ) : LaurentPolynomial D ≃+* LaurentPolynomial D :=
  LaurentPolynomial.invert.toRingEquiv.trans
    (laurentWeightRescaling (fun i => (w i : ℤ))).toRingEquiv

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eval_shear (w : σ → ℕ) (g : R →+* K) (z : σ → K)
    (u : Kˣ) :
    (LaurentPolynomial.eval₂ (eval₂Hom g (fun i => (u : K)^w i * z i)) u⁻¹).comp
      ((shear w).toRingHom.comp Polynomial.toLaurent) =
      Polynomial.eval₂RingHom (eval₂Hom g z) (u : K) := by
  let F := LaurentPolynomial.eval₂ (eval₂Hom g (fun i => (u : K)^w i * z i)) u⁻¹
  let e := laurentWeightRescaling (R := R) (fun i => (w i : ℤ))
  have hh : (F.comp e.toRingHom).comp LaurentPolynomial.C = eval₂Hom g z := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change F (e (LaurentPolynomial.C (C c))) = _
      simp [F, e, LaurentPolynomial.eval₂_C]
    · intro i
      change F (e (LaurentPolynomial.C (X i))) = _
      simp only [F, e, laurentWeightRescaling_C_X, map_mul, LaurentPolynomial.eval₂_C,
        LaurentPolynomial.eval₂_T_n, eval₂Hom_X', Units.val_inv_eq_inv_val, inv_pow]
      rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ u.ne_zero), one_mul]
  apply Polynomial.ringHom_ext
  · intro c
    change F (e (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C c)))) = _
    rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
    simpa using DFunLike.congr_fun hh c
  · change F (e (LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X))) = _
    rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
    simp [F, e, LaurentPolynomial.eval₂_T]

theorem enlarge [IsNoetherianRing R] [Finite σ]
    (x : K) (g : R →+* K) (z : σ → K) :
    height x g z ≤ height x g (fun i : Option σ => i.elim x z) := by
  rw [height_option]
  let I := hspan x (eval₂Hom g z)
  have hh : I.map Polynomial.C ≤ hspan x (Polynomial.eval₂RingHom (eval₂Hom g z) x) := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    intro a ha
    apply Ideal.subset_span
    simpa using ha
  exact (polynomialIdeal_height_map_C I).symm.le.trans (Ideal.height_mono hh)

theorem peel_height [IsNoetherianRing R] [Finite σ]
    {x y : K} (hy : 2 ≤ y) (hyx : y ≤ x) (hi : Negl y x⁻¹)
    (w : σ → ℕ) (g : R →+* K) (z v : σ → K) (S : D ≃ₐ[R] D)
    (hg : ∀ a, Mod y (g a)) (hv : ∀ i, Mod y (v i))
    (he : ∀ i, Negl y (x^w i * z i - eval₂Hom g v (S (X i)))) :
    height x g (fun i : Option σ => i.elim x z) ≤ height y g v := by
  have hx := hy.trans hyx
  let u := Units.mk0 x (ne_of_gt (show 0 < x by linarith))
  let f := eval₂Hom g (fun i => x^w i * z i)
  let F := (eval₂Hom g v).comp S.toRingHom
  have hF : ∀ p, Mod y (F p) := fun p => eval_moderate hy g hg v hv _
  have hd : ∀ p, Negl y (f p - F p) := by
    apply perturb hy f F hF
    · intro a
      have h : S (C a) = C a := S.commutes a
      simp [f, F, h]
    · intro i; simpa [f, F] using he i
  have hf : ∀ p, Mod y (f p) := fun p => by
    simpa only [sub_add_cancel] using (hd p).mod.add (hF p) hy
  have ht : Negl y (↑(u⁻¹) : K) := by simpa [u] using hi
  have hm : Mod x (↑((u⁻¹)⁻¹) : K) := by simpa [u] using Mod.self hx
  have hl := laurent_transfer (shear (R := R) w) hy hyx f hf u⁻¹ ht hm
  have ht' : (LaurentPolynomial.eval₂ f u⁻¹).comp
      ((shear w).toRingHom.comp Polynomial.toLaurent) =
      Polynomial.eval₂RingHom (eval₂Hom g z) x := eval_shear w g z u
  rw [ht', hspan_perturb hy f F hd] at hl
  rw [height_option]
  exact hl.trans_eq (span_height_comp y S.toRingEquiv _)

end Short.Flat
