module

public import PeriodAlteration.Coordinates
public import PeriodGeometry.LocalDisc

@[expose] public section

/-!
# Compact lifting over any compact target
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Affine normal crossing charts
-/

section AffineChart

open AlgebraicChart

variable {n : ℕ}

/-- A polynomial map and a polynomial unit on an open subset of a smooth affine
zero locus. The first `n` coordinates of the square equation map serve as
local parameters. The image of every open part of the chart has interior. -/
structure Chart (f : Space n → ℂ) where
  a : ℕ
  V : Affine n a
  π : Fin n → Boxes.CPoly (n+a)
  unit : Boxes.CPoly (n+a)
  e : Exp n
  inv : ∀ p ∈ V.part, MvPolynomial.eval p unit ≠ 0
  eqn : ∀ p ∈ V.part, f (evaluate π p) = mon e (V.u p) * MvPolynomial.eval p unit
  unused : ∀ p ∈ V.part, ∀ i, e i = 0 → V.u p i ≠ 0
  dom : ∀ p ∈ V.part, ∀ T ∈ 𝓝 p, (interior (evaluate π '' (T ∩ V.part))).Nonempty

variable {f : Space n → ℂ}

theorem Chart.good_iff (A : Chart f) {p : Space (n+A.a)} (hp : p ∈ A.V.part) :
    p ∈ A.V.good ↔ f (evaluate A.π p) ≠ 0 := by
  rw [A.eqn p hp]
  constructor
  · exact fun h => mul_ne_zero (Finset.prod_ne_zero_iff.mpr
      fun i _ => pow_ne_zero _ (h.2 i)) (A.inv p hp)
  · intro h
    refine ⟨hp,fun i => ?_⟩
    by_cases he : A.e i = 0
    · exact A.unused p hp i he
    intro hz
    exact h (by
      rw [mon,Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz,zero_pow he]),zero_mul])

/-- Translate unused parameters to keep the complement of the divisor exactly
equal to the chart's good locus. -/
def delta (e : Exp n) (i : Fin n) : ℂ := if e i = 0 then 1 else 0

theorem mon_delta (e : Exp n) (z : Space n) : mon e (z+delta e) = mon e z := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : e i = 0 <;> simp [delta,h]

theorem unmarked_delta (e : Exp n) :
    ∀ᶠ z : Space n in 𝓝 0, ∀ i, e i = 0 → (z+delta e) i ≠ 0 := by
  refine eventually_all.mpr fun i => ?_
  by_cases h : e i = 0
  · have hc : ContinuousAt (fun z : Space n => (z+delta e) i) 0 := by fun_prop
    exact (hc.eventually_ne (by simp [delta,h])).mono fun _ hz _ => hz
  exact .of_forall fun _ he => (h he).elim

structure Piece (f : Space n → ℂ) where
  A : Chart f
  K : Set (Space (n+A.a))
  compact : IsCompact K
  part : K ⊆ A.V.part

def Piece.image (B : Piece f) : Set (Space n) := evaluate B.A.π '' B.K

theorem Piece.good_image (B : Piece f) {x : Space n} (hx : x ∈ B.image) (he : f x ≠ 0) :
    x ∈ evaluate B.A.π '' (B.K ∩ B.A.V.good) := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact ⟨p,⟨hp,(B.A.good_iff (B.part hp)).mpr he⟩,rfl⟩

end AffineChart

/-!
## A defining system and polynomial outputs on a single implicit branch
-/

section Sheet

open AlgebraicChart

variable {n : ℕ} {g : Space n → Space n} {u : Space n → ℂ}

/-- The specified local conditions hold on the whole source chart. The
parametrization `j` is defined on a neighborhood of each parameter in it. -/
structure Sheet (g : Space n → Space n) (u : Space n → ℂ) (δ : Space n)
    (H : Space n → Prop) where
  a : ℕ
  V : Affine n a
  π : Fin n → Boxes.CPoly (n+a)
  unit : Boxes.CPoly (n+a)
  j : Space n → Space (n+a)
  z : Space (n+a) → Space n
  center : j 0 ∈ V.part
  left : ∀ t, z (j t) = t
  right : ∀ p ∈ V.part, j (z p) = p
  smooth : ∀ p ∈ V.part, AnalyticAt ℂ j (z p)
  stays : ∀ p ∈ V.part, ∀ᶠ t in 𝓝 (z p), j t ∈ V.part
  params : ∀ p, V.u p = z p + δ
  output : ∀ p ∈ V.part, evaluate π p = g (z p)
  value : ∀ p ∈ V.part, MvPolynomial.eval p unit = u (z p)
  facts : ∀ p ∈ V.part, H (z p)

theorem sheet {H : Space n → Prop} (hg : Regular g 0) (hu : Regular u 0) (δ : Space n)
    (hh : ∀ᶠ z in 𝓝 0, H z) : Nonempty (Sheet g u δ H) := by
  cases hg.pair hu with
  | @of_presentation W _ _ _ A =>
    let a := Module.finrank ℂ W
    let l := packL W n
    let j t := l (t,A.y t)
    let z (p : Space (n+a)) := (l.symm p).1
    have hj : AnalyticAt ℂ j 0 := (l.analyticAt _).comp (analyticAt_id.prod A.analytic)
    have hz : Continuous z := continuous_fst.comp l.symm.continuous
    have hl (t) : z (j t) = t := by simp [z,j]
    obtain ⟨E,hE,hEi⟩ := A.coordinates δ
    have hE' (p) : evaluate E p = l (A.coords δ (l.symm p)) := by
      simpa [l] using hE (l.symm p)
    have hr (p : Space (n+a)) :
        (∀ i : Fin a, evaluate E p (i.natAdd n) = 0) ↔ A.p (l.symm p) = 0 := by
      have he (i : Fin a) : evaluate E p (i.natAdd n) = basisL W (A.p (l.symm p)) i := by
        rw [hE']
        exact packL_last W _ i
      simp only [he]
      constructor
      · intro h
        apply (basisL W).injective
        rw [map_zero]; exact funext h
      · intro h; simp [h]
    let q := A.out.comp (PolyMap.linear l.symm.toContinuousLinearMap)
    obtain ⟨P,hP⟩ := (PolyMap.fst.comp q).coordinates
    obtain ⟨Q,hQ⟩ := (PolyMap.snd.comp q).polynomial
    have hq : ∀ᶠ t in 𝓝 0,
        AnalyticAt ℂ j t ∧ A.o (t,A.y t) = (g t,u t) ∧ H t ∧
          (∀ᶠ w in 𝓝 t, A.p (w,A.y w) = 0) := by
      exact hj.eventually_analyticAt.and (A.value.and (hh.and A.zero.eventually_nhds))
    have hgph : ∀ᶠ p in 𝓝 (j 0), A.p (l.symm p) = 0 → j (z p) = p := by
      have ht : Tendsto l.symm (𝓝 (j 0)) (𝓝 (0,A.y 0)) := by
        simpa [j] using l.symm.continuous.tendsto (j 0)
      filter_upwards [ht.eventually A.local_graph] with p h hp
      unfold j z
      rw [h.mp hp,Prod.mk.eta,l.apply_symm_apply]
    have hq' := (show Tendsto z (𝓝 (j 0)) (𝓝 0) by
      simpa [hl] using hz.tendsto (j 0)).eventually hq
    obtain ⟨T,hT,ho,h₀⟩ := mem_nhds_iff.mp (hEi.and (hgph.and hq'))
    let V : Affine n a := ⟨E,T,ho,fun p hp => (hT hp).1⟩
    have hc : j 0 ∈ V.part := ⟨h₀,(hr _).mpr (by simpa [j] using A.zero.self_of_nhds)⟩
    have he (p) (hp : p ∈ V.part) : j (z p) = p := (hT hp.1).2.1 ((hr p).mp hp.2)
    have hf (p) (hp : p ∈ V.part) : A.o (l.symm p) = (g (z p),u (z p)) := by
      have ha : l.symm p = (z p,A.y (z p)) := by simpa [j] using congrArg l.symm (he p hp).symm
      rw [ha]
      exact (hT hp.1).2.2.2.1
    refine ⟨⟨a,V,P,Q,j,z,hc,hl,he,fun _ h => (hT h.1).2.2.1,?_,?_,?_,?_,
      fun _ h => (hT h.1).2.2.2.2.1⟩⟩
    · intro p hp
      have ht := (hT hp.1).2.2.1.continuousAt
      have he' : T ∈ 𝓝 (j (z p)) := by rw [he p hp]; exact ho.mem_nhds hp.1
      filter_upwards [ht he',(hT hp.1).2.2.2.2.2] with t h₁ h₂
      exact ⟨h₁,(hr _).mpr (by simpa [j] using h₂)⟩
    · intro p
      ext i
      change evaluate E p (i.castAdd a) = _
      rw [hE']
      exact packL_first W _ i
    · intro p hp
      rw [hP]
      exact congrArg Prod.fst (hf p hp)
    · intro p hp
      rw [hQ]
      exact congrArg Prod.snd (hf p hp)

end Sheet

/-!
## Compact lifting over any compact target
-/

section Compact

open AlgebraicChart

variable {n : ℕ} {g : Space n → Space n} {f : Space n → ℂ}

theorem local_piece_exp (hg : Regular g 0) (hd : Dominant g 0) {e : Exp n} {u : Space n → ℂ}
    (hu : Regular u 0) (he : u 0 ≠ 0) (h : ∀ᶠ z in 𝓝 0, f (g z) = mon e z * u z) :
    ∃ B : Piece f, B.A.e = e ∧ ∀ᶠ z in 𝓝 0, g z ∈ B.image := by
  obtain ⟨S⟩ := sheet hg hu (delta e)
    (h.and ((hu.analytic.continuousAt.eventually_ne he).and ((unmarked_delta e).and hd)))
  have hdom (p : Space (n+S.a)) (hp : p ∈ S.V.part) (T : Set _) (ht : T ∈ 𝓝 p) :
      (interior (evaluate S.π '' (T ∩ S.V.part))).Nonempty := by
    have hn : T ∈ 𝓝 (S.j (S.z p)) := by rwa [S.right p hp]
    have hh := (S.smooth p hp).continuousAt hn
    refine ((S.facts p hp).2.2.2 _ (inter_mem hh (S.stays p hp))).mono (interior_mono ?_)
    rintro v ⟨z,hz,rfl⟩
    exact ⟨S.j z,hz,by rw [S.output _ hz.2,S.left]⟩
  let A : Chart f :=
    { a := S.a, V := S.V, π := S.π, unit := S.unit, e := e
      inv := fun p hp => by rw [S.value _ hp]; exact (S.facts p hp).2.1
      eqn := fun p hp => by
        rw [S.output _ hp,S.params,mon_delta,S.value _ hp]
        exact (S.facts p hp).1
      unused := fun p hp => by rw [S.params]; exact (S.facts p hp).2.2.1
      dom := hdom }
  have hs : ∀ᶠ z in 𝓝 0, S.j z ∈ S.V.part := by simpa [S.left] using S.stays _ S.center
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let K := Metric.closedBall (0 : Space n) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have h₀ : K ∈ 𝓝 0 := Metric.closedBall_mem_nhds _ hr
  have hc : ContinuousOn S.j K := fun z hz => by
    have ht := (S.smooth (S.j z) (hsub hz)).continuousAt
    rw [S.left] at ht
    exact ht.continuousWithinAt
  let B : Piece f := ⟨A, S.j '' K, hK.image_of_continuousOn hc, image_subset_iff.mpr hsub⟩
  refine ⟨B,rfl,?_⟩
  filter_upwards [h₀] with z hz
  exact ⟨S.j z,⟨z,hz,rfl⟩,by change evaluate S.π _ = _; rw [S.output _ (hsub hz),S.left]⟩


theorem local_piece (hg : Regular g 0) (hd : Dominant g 0) (hn : Normal (fun t => f (g t))) :
    ∃ B : Piece f, ∀ᶠ z in 𝓝 0, g z ∈ B.image := by
  obtain ⟨e,u,hu,he,h⟩ := hn
  obtain ⟨B,_,hB⟩ := local_piece_exp hg hd hu he h
  exact ⟨B,hB⟩

theorem compact_cover {K : Set (Space n)} (hc : IsCompact K)
    (hf : ∀ x ∈ K, Regular f x) (hn : ∀ x ∈ K, ¬ Null f x) :
    ∃ s : Finset (Piece f), ∀ x ∈ K, ∃ B ∈ s, x ∈ B.image := by
  apply finite_cover hc Piece.image
  intro U x hx hu
  obtain ⟨A,hA⟩ := resolution n _ U id x hu f (hf x hx) (hn x hx)
  obtain ⟨B,hB⟩ := local_piece A.regular A.dom hA
  refine ⟨B,?_⟩
  filter_upwards [A.agrees,A.tends.eventually hB] with t ht h
  rwa [ht] at h

def pol {n : ℕ} (P : Boxes.CPoly n) (z : Space n) := MvPolynomial.eval z P

theorem polynomial_cover {K : Set (Space n)} (hc : IsCompact K) {P : Boxes.CPoly n} (hp : P ≠ 0) :
    ∃ s : Finset (Piece (pol P)), ∀ x ∈ K, ∃ B ∈ s, x ∈ B.image :=
  compact_cover hc (fun x _ => (PolyMap.mv P).regular x) (fun x _ => nonzero_poly hp x)

end Compact

end
end SharpPeriods.Alteration
