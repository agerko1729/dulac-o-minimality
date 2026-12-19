module

public import PeriodGauges.ActionRate
public import PeriodGauges.BallModel
public import PeriodKatz.Theorem
public import PeriodPacking.Projective

@[expose] public section

/-!
# Bounded local equations on the projective atlas

Given stable height-one extensions, the abstract
lattice supplies stability of the hull. Its effective
presentation supplies the actual ball model.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice
open SharpPeriods.AlgebraicChart SharpPeriods.Horizontal

namespace SharpPeriods.Hermann

def modelRate (k : ℕ) := gaugeRate (actionRate k)

theorem model_pr : Primrec modelRate := gauge_pr.comp action_pr

def windowRate (n r d : ℕ) := modelRate (r + d + Alteration.Bounds.atlasRate n d)

theorem window_pr {α : Type} [Primcodable α] {n r d : α → ℕ}
    (hn : Primrec n) (hr : Primrec r) (hd : Primrec d) :
    Primrec (fun x => windowRate (n x) (r x) (d x)) :=
  model_pr.comp (prAdd (prAdd hr hd) (Alteration.Bounds.atlasRate_pr.comp hn hd))

end SharpPeriods.Hermann

namespace SharpPeriods.Alteration.Projective.Window

open Affine.Disc

variable {n r k : ℕ} {P : CPoly n} (W : Window P) {C : Ordinary.Numerators n r} {B : Ordinary n r}
    (h : B.OnPrincipal P C) (hw : W.B.A.Small k) (he : W.p.k = P.totalDegree)
    (hr : r ≤ k) (hp : P.totalDegree ≤ k) (hC : ∀ i t q, (C i t q).totalDegree ≤ k)

include h hw he hr hp hC in
theorem bounded_of_lattices (D : W.V.Disc) (hb : D.BoundaryLattices (W.action D C)) :
    ∃ R > 0, Metric.ball D.center R ⊆ W.V.domain ∧ ∃ l ≤ modelRate k,
      ∃ M : (W.V.cut (Metric.ball D.center R) Metric.isOpen_ball).Model B l,
        M.map = W.map ∧ (∀ t q, (M.rows t q).Degrees (modelRate k)) ∧
        (∀ i t q, (M.left i t q).Degrees (modelRate k)) := by
  obtain ⟨G,_,_⟩ := D.gauge (W.supported D) (W.linked D C h) hb
  obtain ⟨H⟩ := W.present hw hp C hC D he hr
  obtain ⟨K⟩ := H.regularGauge G.stable
  exact K.model (fun _ hx => W.regular hx) (fun _ hx => h.into (W.into hx))
    (W.supported D) (W.linked D C h)

end SharpPeriods.Alteration.Projective.Window

end

/-!
## Effective logarithmic gauges for a nilpotent system

Each small projective window has a locally dominant
rational ball model at every point. Its width and all
rational degrees have primitive recursive bounds.
Compactness then gives a uniform neighborhood scale.
-/

noncomputable section

set_option autoImplicit false

open Set Filter MvPolynomial SharpPeriods.Boxes SharpPeriods.Hermann SharpPeriods.Lattice
open SharpPeriods.AlgebraicChart SharpPeriods.Horizontal

namespace SharpPeriods.Alteration.Projective.Window

open Affine.Disc

variable {n r k : ℕ} {P : CPoly n} (W : Window P) {C : Ordinary.Numerators n r} {B : Ordinary n r}
    (hP : P ≠ 0) (h : B.OnPrincipal P C) (N : Principal.NilModel P C)
    (hw : W.B.A.Small k) (he : W.p.k = P.totalDegree) (hr : r ≤ k)
    (hp : P.totalDegree ≤ k) (hC : ∀ i t q, (C i t q).totalDegree ≤ k)

include hP h N hw he hr hp hC in
theorem local_bounded {x : Space (n+W.a)} (hx : x ∈ W.V.part) :
    ∃ R > 0, Metric.ball x R ⊆ W.V.domain ∧ ∃ l ≤ modelRate k,
      ∃ M : (W.V.cut (Metric.ball x R) Metric.isOpen_ball).Model B l,
        M.map = W.map ∧ (∀ t q, (M.rows t q).Degrees (modelRate k)) ∧
        (∀ i t q, (M.left i t q).Degrees (modelRate k)) := by
  obtain ⟨D,rfl⟩ := W.V.disc_exists hx
  have ht := (W.projection D C).tame hP h N
  exact W.bounded_of_lattices h hw he hr hp hC D (D.lattices_of_tame _ (W.commuting D C h hP) ht)

include hP h N hw he hr hp hC in
theorem shaped {x : Space (n+W.a)} (hx : x ∈ W.V.part) :
    ∃ v : (Packing.source W).Window B, v.Shape (modelRate k) ∧ v.D.center = x := by
  obtain ⟨R,hR,hs,l,hl,M,hm,hf,ha⟩ := W.local_bounded hP h N hw he hr hp hC hx
  let A := W.V.cut (Metric.ball x R) Metric.isOpen_ball
  have hd : A.Dominant M.map := by rw [hm]; exact W.dominates.cut Metric.isOpen_ball
  have hg : MapsTo (point M.map) A.good {x | eval x P ≠ 0} := by
    rw [hm]
    exact fun _ hy => W.into (Affine.cut_good.mp hy).1
  have hc := M.circles_of_nil hP h N hg hd
  exact Packing.RawChart.model_window (W := Packing.source W) hR (inter_eq_right.mpr hs)
    (Affine.cut_part.mpr ⟨hx,Metric.mem_ball_self hR⟩) rfl M hm hc hd hl hf ha

end SharpPeriods.Alteration.Projective.Window

namespace SharpPeriods.Packing

variable {n r d : ℕ} {P : CPoly n} {C : Ordinary.Numerators n r} {B : Ordinary n r}
    (hP : P ≠ 0) (h : B.OnPrincipal P C) (N : Principal.NilModel P C)
    (hp : P.totalDegree ≤ d) (hC : ∀ i t q, (C i t q).totalDegree ≤ d)

include hP h N hp hC in
theorem shaped_of_nil (A : Alteration.Projective.Atlas P) (hA : A.Small d) (i : Fin A.count)
    (x : SharpLN.LN.Space (n+(A.W i).a)) (hx : x ∈ (A.W i).V.part) :
    ∃ v : (sources A i).Window B, v.Shape (windowRate n r d) ∧ v.D.center = x := by
  let k := r+d+Alteration.Bounds.atlasRate n d
  have hd : d ≤ k := by unfold k; omega
  have hw := (hA.window i).mono (show Alteration.Bounds.atlasRate n d ≤ k from Nat.le_add_left ..)
  exact (A.W i).shaped hP h N hw (hA.power i) (by unfold k; omega) (hp.trans hd)
    (fun i t q => (hC i t q).trans hd) hx

include hP h N hp hC in
theorem projective_of_nil (hi : ∀ x ∈ B.base, eval x P ≠ 0) :
    ∃ t ≤ Alteration.Bounds.atlasRate n d, ∃ W : Fin t → RawChart n,
      (∀ i, (W i).Small (Alteration.Bounds.atlasRate n d)) ∧
      ∀ᶠ T : ℕ in atTop, CoversBy W B (fun _ v => v.Shape (windowRate n r d)) T :=
  projective hP hp hi (shaped_of_nil hP h N hp hC)

end SharpPeriods.Packing