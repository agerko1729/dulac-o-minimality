import Short.Measure

noncomputable section
open MvPolynomial
namespace Short.Flat
variable {K R σ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [CommRing R] {x : K}

theorem Negl.diff_add {a b c d : K} (h : Negl x (a - b)) (h' : Negl x (c - d))
    (hx : 2 ≤ x) : Negl x ((a+c)-(b+d)) := by
  rw [add_sub_add_comm]
  exact h.add h' hx

theorem Negl.diff_mul {a b c d : K} (h : Negl x (a - b)) (h' : Negl x (c - d))
    (hb : Mod x b) (hc : Mod x c) (hx : 2 ≤ x) : Negl x (a*c - b*d) := by
  rw [show a*c - b*d = (a-b)*c + b*(c-d) by ring]
  exact (h.mul_mod hc hx).add (hb.mul_negl h' hx) hx

theorem perturb (hx : 2 ≤ x) (F G : MvPolynomial σ R →+* K)
    (hG : ∀ p, Mod x (G p)) (hC : ∀ c, F (C c) = G (C c))
    (hX : ∀ i, Negl x (F (X i) - G (X i))) (p : MvPolynomial σ R) :
    Negl x (F p - G p) := by
  have hf : ∀ i, Mod x (F (X i)) := by
    intro i
    simpa only [sub_add_cancel] using (hX i).mod.add (hG (X i)) hx
  induction p using MvPolynomial.induction_on with
  | C c => rw [hC, sub_self]; exact Negl.zero _
  | add a b ha hb => rw [map_add, map_add]; exact ha.diff_add hb hx
  | mul_X a i ha =>
    rw [map_mul, map_mul]
    exact ha.diff_mul (hX i) (hG _) (hf i) hx

theorem hspan_perturb (hx : 2 ≤ x) (F G : R →+* K)
    (he : ∀ p, Negl x (F p - G p)) : hspan x F = hspan x G := by
  unfold hspan
  congr 1
  ext p
  change Negl x (F p) ↔ Negl x (G p)
  constructor
  · intro hp
    simpa only [sub_sub_cancel] using hp.sub (he p) hx
  · intro hp
    simpa only [sub_add_cancel] using (he p).add hp hx

end Short.Flat
