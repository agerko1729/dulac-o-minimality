import Short.Flat
import AbelFormalization.IdealHeight
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Height of negligible polynomial evaluations. Using a span in the
definition makes changes of indexing independent of bound witnesses. -/

noncomputable section
open MvPolynomial
namespace Short.Flat

variable {K R S σ τ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [CommRing R] [CommRing S]

def hspan (x : K) (f : R →+* K) : Ideal R := Ideal.span {p | Negl x (f p)}

theorem hspan_eq (x : K) (hx : 2 ≤ x) (f : R →+* K) (hm : ∀ p, Mod x (f p)) :
    hspan x f = ideal x hx f hm := by
  change Ideal.span (↑(ideal x hx f hm) : Set R) = _
  exact Ideal.span_eq _

theorem span_height_comp (x : K) (e : R ≃+* S) (f : S →+* K) :
    (hspan x (f.comp e.toRingHom)).height = (hspan x f).height := by
  have he : (hspan x (f.comp e.toRingHom)).map e.toRingHom = hspan x f := by
    unfold hspan
    rw [Ideal.map_span]
    congr 1
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro ha
      obtain ⟨b, rfl⟩ := e.surjective a
      exact ⟨b, ha, rfl⟩
  rw [← he]
  exact (e.height_map _).symm

def height (x : K) (g : R →+* K) (z : σ → K) : ℕ∞ :=
  (hspan x (eval₂Hom g z)).height

theorem height_eq (x : K) (hx : 2 ≤ x) (g : R →+* K) (z : σ → K)
    (hm : ∀ p, Mod x (eval₂Hom g z p)) :
    height x g z = (ideal x hx (eval₂Hom g z) hm).height := by
  rw [height, hspan_eq x hx _ hm]

theorem height_congr (x : K) (g : R →+* K) (e : σ ≃ τ) (z : σ → K) (v : τ → K)
    (he : ∀ i, z i = v (e i)) : height x g z = height x g v := by
  have hf : eval₂Hom g z = (eval₂Hom g v).comp (renameEquiv R e).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [he i]
  unfold height
  rw [hf]
  exact span_height_comp x (renameEquiv R e).toRingEquiv _

theorem height_sum (x : K) (g : R →+* K) (z : σ → K) (r : τ → K) :
    height x g (Sum.elim z r) = height x (eval₂Hom g r) z := by
  have hf : eval₂Hom g (Sum.elim z r) =
      (eval₂Hom (eval₂Hom g r) z).comp (sumAlgEquiv R σ τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · rintro (i | i) <;> simp
  unfold height
  rw [hf]
  exact span_height_comp x (sumAlgEquiv R σ τ).toRingEquiv _

theorem height_option (x : K) (g : R →+* K) (z : σ → K) :
    height x g (fun i : Option σ => i.elim x z) =
      (hspan x (Polynomial.eval₂RingHom (eval₂Hom g z) x)).height := by
  have hf : eval₂Hom g (fun i : Option σ => i.elim x z) =
      (Polynomial.eval₂RingHom (eval₂Hom g z) x).comp (optionEquivLeft R σ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · rintro (_ | i) <;> simp
  unfold height
  rw [hf]
  exact span_height_comp x (optionEquivLeft R σ).toRingEquiv _

theorem drop [IsNoetherianRing R] [Finite σ] [Finite τ]
    {x y : K} (hy : 2 ≤ y) (hyx : y ≤ x)
    (g : R →+* K) (z : σ → K) (r : τ → K)
    (hg : ∀ a, Mod x (g a)) (hz : ∀ i, Mod x (z i)) (hr : ∀ j, Mod x (r j)) :
    height x g (Sum.elim z r) ≤ height y g r + Nat.card σ := by
  let hx := hy.trans hyx
  let f := eval₂Hom g r
  let hm := eval_moderate hx f (eval_moderate hx g hg r hr) z hz
  let I := ideal x hx (eval₂Hom f z) hm
  have hh : I.comap C ≤ hspan y f := by
    intro a ha
    change Negl x (eval₂Hom f z (C a)) at ha
    simp only [eval₂Hom_C] at ha
    exact Ideal.subset_span (ha.mono hy hyx)
  rw [height_sum, height_eq x hx f z hm]
  exact (AbelFormalization.mvPolynomial_height_le_comap_add_card I).trans
    (add_le_add_left (Ideal.height_mono hh) _)

end Short.Flat
