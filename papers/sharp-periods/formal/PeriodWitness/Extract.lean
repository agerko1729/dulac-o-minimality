module

public import PeriodWitness.Recover
public import PeriodPacking.Projective

@[expose] public section

/-!
# Extracting polynomial identities from a local logarithmic model
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart Horizontal Packing MvPolynomial Metric Set

variable {n a j r l : ℕ} {A : Affine n a} {B : Ordinary j r}
  {P : CPoly j} {C : Ordinary.Numerators j r}

def gauge (M : A.Model B l) : Gauge n a r l := ⟨M.rows,M.left,M.recover⟩

def neighborhood (D : A.Disc) (R : ℝ) : Neighborhood n a := ⟨D.center,R,D.R,D.ρ⟩

namespace Source

variable (W : Source n a j) {V : Neighborhood n a}

theorem params (he : A.eqs = W.eqs) : W.u = A.u := by
  unfold u Affine.u
  rw [he]

theorem part_eq (he : A.eqs = W.eqs) (hd : A.domain = V.domain) : W.part V = A.part := by
  unfold part Affine.part
  rw [he,hd]

theorem good_eq (he : A.eqs = W.eqs) (hd : A.domain = V.domain) : W.good V = A.good := by
  unfold good Affine.good
  rw [W.part_eq he hd,W.params he]

variable (M : A.Model B l)

theorem of_model (he : A.eqs = W.eqs) (hd : A.domain = V.domain) (hm : M.map = W.map)
    (hb : B.OnPrincipal P C) (hi : ∀ y ∈ B.base, eval y P ≠ 0) : W.valid (gauge M) V P C := by
  unfold valid
  rw [W.part_eq he hd,W.good_eq he hd,← hd]
  refine ⟨?_,M.left_regular,?_⟩
  · intro y hy
    rw [← he]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (A.nonsingular y hy)).ne_zero
  intro y hy
  have hh : ∀ i, (W.map i).regular y := by rw [← hm]; exact M.map_regular y hy
  have hp : eval (point W.map y) P ≠ 0 := by rw [← hm]; exact hi _ (M.into hy)
  have hr := M.row_regular y hy
  refine ⟨hh,hp,hr,M.identity y hy,fun i => ?_⟩
  rw [W.row_eq (G := gauge M) he hr,W.connection_eq he hb hh hp,← hm]
  exact M.compatible y hy i

theorem of_disc (he : A.eqs = W.eqs) (D : A.Disc) {R : ℝ} (hd : A.domain = ball D.center R) :
    W.selects (neighborhood D R) D.order ⟨D.s,Nat.lt_succ_of_le D.axes⟩ := by
  unfold selects
  rw [W.part_eq he (show A.domain = (neighborhood D R).domain from hd), W.params he]
  refine ⟨D.inside,D.radius,D.scale,D.first,?_,D.safe,fun z hz => ?_⟩
  · exact D.sub.trans hd.subset
  rw [target_eq he,← he]
  exact D.select z hz

theorem of_estimates (he : A.eqs = W.eqs) (D : A.Disc) {T : ℕ} (h : Estimates M D T) (R : ℝ) :
    W.estimates (gauge M) (neighborhood D R) D.order T := by
  refine ⟨?_,fun i t q => ⟨(h.num i t q).2,(h.den i t q).2⟩,h.center,h.radius,h.scale,?_⟩
  · rw [← he]
    exact fun i => (h.equations i).2
  unfold inverse
  simp only [W.params he,target_eq he,← he]
  exact h.inverse

end Source

end SharpPeriods.Witness
