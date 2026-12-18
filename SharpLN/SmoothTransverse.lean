module

public import SharpLN.SmoothWallCoordinates
public import SharpLN.SmoothSignFace

@[expose] public section

/-!
# Transversality from a projected tangent bound

The projection kills all rays of the word. A linear
combination of rays killed by the active cut gradients
then gives a tangent vector violating the angle bound
unless all its coefficients vanish.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Degree Ordinary

noncomputable section

set_option autoImplicit false

variable {m q k n D d : ℕ} {ι : Type} [DecidableEq ι] {a : ι → ℕ}
  {p : Piece m k} {b η : ℝ} (c : Presentation q b η D p) (P : Patch m d)
  (f : ι → Pol m) (u : Word a n) (v : Finset ι → Finset ι → E k)

structure WordProjection where
  proj : E k →L[ℝ] E (k-n)
  contract : ∀ w, ‖proj w‖ ≤ ‖w‖
  kills : ∀ t, proj (u.rays v t) = 0
  independent : Injective (u.rays v)
  inclined : ∀ x ∈ P.source, x ∈ u.closed (values f) → ∀ w ∈ P.plane x,
    (∀ i, gradient (f (u.pick i)) x w = 0) →
    FlagRecursion.angle k n b * ‖c.B (point x) (point w)‖ ≤ ‖proj (c.L (c.B (point x) (point w)))‖

variable {c P f u v} {x : p.source} (C : P.Target c x)

theorem Patch.Target.cuts_ker (w : E k)
    (hz : fderiv ℝ (u.cuts (wall p f) ∘ C.inv) (p.map x) w = 0) (i : Fin n) :
    gradient (f (u.pick i)) (coords x.val) (coords (C.Dinv w)) = 0 := by
  let g (j : ι) := if j ∈ u.neg then -f j else f j
  have he : u.cuts (wall p f) ∘ C.inv = fun y j => wall p g (u.pick j) (C.inv y) := by
    funext y j
    by_cases h : u.pick j ∈ u.neg <;> simp [Word.cuts,Word.signed,wall,g,h]
  have hh := congrFun hz i
  rw [he,C.walls_deriv,Pi.zero_apply] at hh
  by_cases hi : u.pick i ∈ u.neg
  · have hf (q : Pol m) (y : Space m) : gradient (-q) y = -gradient q y := by
      ext z
      simp [gradient_apply,Finset.sum_neg_distrib]
    simpa [g,hi,hf] using hh
  · simpa [g,hi] using hh

theorem WordProjection.transverse (H : WordProjection c P f u v) (hs : p.source = P.sourceE)
    (h : x ∈ u.closed (wall p f)) (ht : η < FlagRecursion.angle k n b) :
    Injective ((fderiv ℝ (u.cuts (wall p f) ∘ C.inv) (p.map x)).comp (u.rays v)) := by
  let F := (fderiv ℝ (u.cuts (wall p f) ∘ C.inv) (p.map x)).comp (u.rays v)
  intro i j he
  let w := u.rays v (i-j)
  have hz : F (i-j) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr he)
  have hv := C.cuts_ker (u := u) (f := f) w hz
  have hx : x.val ∈ P.sourceE := hs ▸ x.prop
  have ha := H.inclined _ hx h _ (C.Dinv_mem w) hv
  let L := H.proj.comp c.L
  have hL (z) : ‖L z‖ ≤ ‖z‖ := (H.contract _).trans (c.projection z)
  have hk : L (c.A x.val (c.B x.val (C.Dinv w))) = 0 := by
    change H.proj (c.L (c.A x.val (c.B x.val (C.Dinv w)))) = 0
    rw [C.Dinv_project]
    exact H.kills _
  have hh := projection_zero c L hL ht (c.included x.prop) (c.B x.val (C.Dinv w)) ha hk
  have hw := C.Dinv_project w
  rw [hh,map_zero,map_zero] at hw
  apply H.independent
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans hw.symm)

include C in
theorem Patch.Target.word_length (hs : p.source = P.sourceE) (hf : P.Crossing f)
    (h : x ∈ u.closed (wall p f)) : n ≤ k := by
  have hz := closed_zero u _ h
  have he := C.crossing f hs hf u.pick u.unique hz
  have hh := LinearMap.finrank_le_finrank_of_surjective (f :=
    (fderiv ℝ (fun y j => wall p f (u.pick j) (C.inv y)) (p.map x)).toLinearMap) he
  simpa [E] using hh

end
end SharpLN.SmoothSA
