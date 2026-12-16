module

public import DulacOmin.Cuts
public import DulacOmin.FamiliesAnchor
public import DulacOmin.FamiliesPolynomial
public import Hilbert16.Interior.BridgeAtlas
public import Hilbert16.Interior.Partition

@[expose] public section

/-!
# Covering every segment in the unit square

The partition and its ordinary coefficients are those of Hilbert16.
Use the uniform list of edge tests for the noninterior points. Inside
each open cell use the actual parameter of the field and the written
rules of the terminal library.
-/

noncomputable section
open Set Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly Hilbert16.Interior
open Hilbert16.Interior.Bridge
namespace DulacOmin.Monotone

variable {A P : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {d m : ℕ} {T : Set Atom} {V : A × Plane → Plane}

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem regular_field (hp : PolynomialFamily d V) (a : A) {x : Plane} (hx : (V (a, x)).1 ≠ 0) :
    ∃ q : RegularField (2 * d), (fun y => V (a, y)) = q.V := by
  obtain ⟨P, Q, hP, hQ, he⟩ := hp.polys a
  have hn : P ≠ 0 := by
    rintro rfl
    exact hx (by rw [show V (a, x) = field 0 Q x from congrFun he x]; simp [field, eval])
  exact ⟨⟨(P, Q), hP, hQ, hn⟩, he⟩

theorem partition_covers (hc : ComponentTheorem T)
    (hp : PolynomialFamily d V) (hv : DefMap T univ V)
    (H : Partition (2 * d) P) (hw : ∀ i, WrittenEntry (defAtoms T) (H.chart i).entry)
    (D : Monotone.Tests T V)
    (hedge : ∀ (a : A) (q : RegularField (2 * d)) (i : Fin H.count),
      ∃ (b : D.label.X) (e : Fin m → Set Plane),
        (∀ j, Cuts.Edge (fun y => V (a, y)) (D.points a b) (e j)) ∧
        ∀ y ∈ Geometry.rim (H.set (i, q)), (V (a, y)).1 ≠ 0 → ∃ j, y ∈ e j) :
    ∃ E : Monotone.Tests T V,
      E.Covers (ContinuousLinearMap.fst ℝ ℝ ℝ) {w | w.2 ∈ Metric.ball 0 1} := by
  classical
  let R := rules H.chart (2 * d)
  have hR : ∀ i, Written (defAtoms T) (R i) := written_rules hw
  let B := anchor hc hv hR
  let n := H.count * m
  let E := (D.copies H.count).union
    (((Tests.singleton T V).copies (2*n+2)).union (B.copies (2*n+1)))
  refine ⟨E, ?_⟩
  intro a u t ht hu
  let F := fun y => V (a, y)
  have harc : Cuts.RegularArc F u 0 t := fun s hs => ⟨(hu s hs).1, (hu s hs).2.2⟩
  obtain ⟨q, hq⟩ := regular_field hp a (harc 0 (left_mem_Icc.mpr ht.le)).2
  change F = q.V at hq
  choose b e he he' using hedge a q
  let Z := (D.copies H.count).points a b
  let φ : Fin H.count × Fin m ≃ Fin n := finProdFinEquiv
  let S := fun i : Fin n => e (φ.symm i).1 (φ.symm i).2
  let C := fun i => interior (H.set (i, q))
  have hS : ∀ j, Cuts.Edge F Z (S j) := by
    intro j
    apply Cuts.Edge.mono (he (φ.symm j).1 (φ.symm j).2)
    rw [show Z = ⋃ i, D.points a (b i) from Tests.copies_points ..]
    exact subset_iUnion (fun i => D.points a (b i)) (φ.symm j).1
  have hcover (s) (hs : s ∈ Icc 0 t) : (∃ i, u s ∈ C i) ∨ ∃ i, u s ∈ S i := by
    rcases H.cover q (u s) (hu s hs).2.1 with h₀ | ⟨i, hi⟩
    · rw [← hq] at h₀
      exact ((harc s hs).2 (congrArg Prod.fst h₀)).elim
    by_cases h : u s ∈ C i
    · exact .inl ⟨i, h⟩
    obtain ⟨j, hj⟩ := he' i (u s) ⟨hi, h⟩ (harc s hs).2
    exact .inr ⟨φ (i, j), by simpa [S] using hj⟩
  obtain ⟨f, g, hfg⟩ := Cuts.anchors harc hS (fun i => isOpen_interior (s := H.set (i, q)))
    (H.disjoint q) hcover
  let p := param (2 * d) P H.ordinary q.val.1 q.val.2
  have hphysical (j) (x y) (hr : Runs F (C j) x y) :
      ∃ i z, Nonempty (Physical (R i) p F (x, y) z) := by
    rw [hq] at hr ⊢
    obtain ⟨U, hU, hfits⟩ := H.fits q j x y hr
    exact serves _ _ hfits (runs_mono hU hr)
  let v : Fin (2*n+1) → B.label.X := fun i => (g i, p, g i)
  refine ⟨(b, f, v), fun s hs => ?_⟩
  have hE : E.points a (b, f, v) = Z ∪
      ((⋃ i, (Tests.singleton T V).points a (f i)) ∪ ⋃ i, B.points a (v i)) := by
    let H₁ := (Tests.singleton T V).copies (2*n+2)
    let H₂ := B.copies (2*n+1)
    exact (Tests.union_points (D.copies H.count) (H₁.union H₂) a b (f, v)).trans
      (congrArg (Z ∪ ·) ((H₁.union_points H₂ a f v).trans
        (congrArg₂ (· ∪ ·) ((Tests.singleton T V).copies_points a f) (B.copies_points a v))))
  rw [hE]
  rcases hfg s hs with h | ⟨i, h⟩ | ⟨i, j, ha, hxy⟩
  · exact .inl h
  · refine .inr (.inl (mem_iUnion_of_mem i ?_))
    rw [Tests.singleton_points]
    exact h
  refine .inr (.inr (mem_iUnion_of_mem i ?_))
  exact anchor_covers hc hv hR (hp.analytic a) (fun h => ha (congrArg Prod.fst h))
    (fun h => (harc s hs).2 (congrArg Prod.fst h)) (hphysical j) hxy

end DulacOmin.Monotone
