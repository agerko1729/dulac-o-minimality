module

public import PeriodAlteration.Descent
public import PeriodAlteration.Grammar

@[expose] public section

/-!
# A single set of bounded chart templates over the entire target
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Selecting nonsingular coordinate systems from finite lists
-/

section MenuEqns

namespace Circuit

open Layout AlgebraicChart
open scoped ContDiff

variable {n k : ℕ} {W F : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [Layout W]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {C : Palette}
    {b : Space n} {f : Space n → F} (A : Presentation b f W)

theorem graph :
    ∀ᶠ p in 𝓝 (b,A.y b), A.p p = 0 ↔ A.y p.1 = p.2 := by
  have := finite W
  let _ := FiniteDimensional.complete ℂ W
  have hf : ContDiffAt ℂ ω A.p (b,A.y b) := (A.eqns.analytic _).contDiffAt
  have ho : (ω : ℕ∞ω) ≠ 0 := by simp
  have hh := hf.eventually_apply_eq_iff_implicitFunction ho A.regular.invertible
  rw [A.zero.self_of_nhds] at hh
  have hh' := (continuousAt_id.prodMk A.analytic.continuousAt).eventually hh
  filter_upwards [hh,continuousAt_fst.eventually (hh'.and A.zero)] with p h h'
  have he := h'.1.mp h'.2
  change hf.implicitFunction ho A.regular.invertible p.1 = A.y p.1 at he
  rwa [he] at h

def coords (δ : Space n) (p : Space n × W) := (p.1+δ,A.p p)

omit [Layout W] in
theorem coords_inj (δ : Space n) :
    Function.Injective (fderiv ℂ (coords A δ) (b,A.y b)) := by
  let p := (b,A.y b)
  have he (v : Space n × W) : D (coords A δ) p v = (v.1,D A.p p v) := by
    unfold coords
    rw [D_pair (PolyMap.fst.add (.const δ) |>.analytic p) (A.eqns.analytic p)]
    simp [D]
    exact D_fst p v
  rintro ⟨z,a⟩ ⟨t,w⟩ h
  change D (coords A δ) p (z,a) = D (coords A δ) p (t,w) at h
  rw [he,he] at h
  have he' : z = t := congrArg Prod.fst h
  subst t
  exact Prod.ext rfl (A.regular.unique (congrArg Prod.snd h))

theorem coords_select (hp : Map C k A.p) {δ : Space n} (hδ : ∀ i, δ i ∈ C.values) :
    let l := vec (Space n × W)
    let m := n+dim W
    ∃ P : Fin m → Boxes.CPoly m, (∀ i, P i ∈ menu m C (k+1)) ∧
      (∀ p, evaluate P (l p) = l (coords A δ p)) ∧
        ∀ᶠ p in 𝓝 (l (b,A.y b)), IsUnit (matrix P p) := by
  let l := vec (Space n × W)
  let p := (b,A.y b)
  have hd : Map C 0 (fun _ : Space n × W => δ) := Map.pi fun i => Map.const (hδ i)
  have h : Map C (k+1) (coords A δ) :=
    ((Map.fst.add hd).mono (by omega)).pair (hp.mono (Nat.le_succ _))
  obtain ⟨P,hP,he⟩ := h.select
  have h' : evaluate P = (fun x => l (coords A δ (l.symm x))) := by
    ext x i
    have hh := he (l.symm x)
    simpa [l] using congrFun hh i
  refine ⟨P,hP,he,?_⟩
  have hi : Function.Injective (fderiv ℂ (evaluate P) (l p)) := by
    have hf := (l.hasFDerivAt.comp _ ((h.poly.analytic _).differentiableAt.hasFDerivAt.comp
      (l p) l.symm.hasFDerivAt)).fderiv
    rw [l.symm_apply_apply] at hf
    rw [h']
    change Function.Injective (fderiv ℂ (l ∘ coords A δ ∘ l.symm) (l p))
    rw [hf]
    exact l.injective.comp ((coords_inj A δ).comp l.symm.injective)
  have hc := ((PolyMap.evaluate P).analytic (l p)).fderiv.continuousAt
  filter_upwards [hc (ContinuousLinearMap.isOpen_injective.mem_nhds hi)] with x hx
  exact (matrix_inj P x).mpr hx

end Circuit

end MenuEqns

/-!
## Choosing a whole local chart from bounded arithmetic expressions
-/

section MenuSheet

namespace Circuit

open Layout AlgebraicChart

variable {n k : ℕ} {C : Palette} {g : Space n → Space n} {u : Space n → ℂ}
  {δ b : Space n} {H : Space n → Prop}

def Listed (C : Palette) (k : ℕ) (a : ℕ) (V : Affine n a)
    (π : Fin n → Boxes.CPoly (n+a)) (q : Boxes.CPoly (n+a)) :=
  a ≤ k ∧ (∀ i, V.eqs i ∈ menu (n+a) C k) ∧ (∀ i, π i ∈ menu (n+a) C k) ∧ q ∈ menu (n+a) C k

theorem choose_sheet (hp : Point C k b (fun z => (g z,u z))) (hδ : ∀ i, δ i ∈ C.values)
    (hh : ∀ᶠ z in 𝓝 0, H z) :
    ∃ S : Sheet g u (b+δ) H, Listed C (k+1) S.a S.V S.π S.unit := by
  cases hp with
  | @of_data W _ _ _ A hw heq hout =>
    let a := dim W
    let l : (Space n × W) ≃L[ℂ] Space (n+a) := vec (Space n × W)
    let j t := l (b+t,A.y (b+t))
    let y (p : Space (n+a)) := (l.symm p).1
    let z p := y p - b
    have j₀ : j 0 = l (b,A.y b) := by simp [j]
    have hj : AnalyticAt ℂ j 0 := by
      have ht : AnalyticAt ℂ (fun t : Space n => b+t) 0 := analyticAt_const.add analyticAt_id
      have hY : AnalyticAt ℂ A.y (b+0) := by simpa using A.analytic
      exact (l.analyticAt _).comp (ht.prod (hY.comp ht))
    have hz : Continuous z := (continuous_fst.comp l.symm.continuous).sub continuous_const
    have hl (t) : z (j t) = t := by simp [z,y,j]
    have hy (p) : b+z p = y p := by simp [z]
    obtain ⟨E,hE,hp,hEi⟩ := coords_select A heq hδ
    have hE' (p) : evaluate E p = l (coords A δ (l.symm p)) := by
      have ht := hp (l.symm p)
      change evaluate E (l (l.symm p)) = _ at ht
      rwa [l.apply_symm_apply] at ht
    have hr (p : Space (n+a)) :
        (∀ i : Fin a, evaluate E p (i.natAdd n) = 0) ↔ A.p (l.symm p) = 0 := by
      have he (i : Fin a) : evaluate E p (i.natAdd n) = vec W (A.p (l.symm p)) i := by
        rw [hE']
        exact at_last (coords A δ (l.symm p)) i
      simp only [he]
      constructor
      · intro h
        apply (vec W).injective
        rw [map_zero]; exact funext h
      · intro h; simp [h]
    have hv := hout.mono (Nat.le_succ _)
    obtain ⟨P,hP,ep⟩ := (hv.post Map.fst).select
    obtain ⟨Q,hQ,eq⟩ := (hv.post Map.snd).wire.select
    have hq : ∀ᶠ t in 𝓝 0,
        AnalyticAt ℂ j t ∧ A.o (b+t,A.y (b+t)) = (g t,u t) ∧ H t ∧
          (∀ᶠ w in 𝓝 t, A.p (b+w,A.y (b+w)) = 0) := by
      have he := (from_origin b).eventually A.value
      have h₀ := (from_origin b).eventually A.zero
      filter_upwards [hj.eventually_analyticAt,he,hh,h₀.eventually_nhds] with t ht hv h₁ h₂
      exact ⟨ht,by simpa using hv,h₁,h₂⟩
    have hgph : ∀ᶠ p in 𝓝 (j 0), A.p (l.symm p) = 0 → j (z p) = p := by
      have ht : Tendsto l.symm (𝓝 (j 0)) (𝓝 (b,A.y b)) := by
        simpa [j₀] using l.symm.continuous.tendsto (j 0)
      filter_upwards [ht.eventually (graph A)] with p h hp
      unfold j
      rw [hy,show y p = (l.symm p).1 from rfl,h.mp hp,Prod.mk.eta,l.apply_symm_apply]
    have hq' := (show Tendsto z (𝓝 (j 0)) (𝓝 0) by
      simpa [hl] using hz.tendsto (j 0)).eventually hq
    have hi : ∀ᶠ p in 𝓝 (j 0), IsUnit (matrix E p) := by rw [j₀]; exact hEi
    obtain ⟨T,hT,ho,h₀⟩ := mem_nhds_iff.mp (hi.and (hgph.and hq'))
    let V : Affine n a := ⟨E,T,ho,fun p hp => (hT hp).1⟩
    have hc : j 0 ∈ V.part := ⟨h₀,(hr _).mpr (by simpa [j₀] using A.zero.self_of_nhds)⟩
    have he (p) (hp : p ∈ V.part) : j (z p) = p := (hT hp.1).2.1 ((hr p).mp hp.2)
    have hf (p) (hp : p ∈ V.part) : A.o (l.symm p) = (g (z p),u (z p)) := by
      have ha : l.symm p = (b+z p,A.y (b+z p)) := by simpa [j] using congrArg l.symm (he p hp).symm
      rw [ha]
      exact (hT hp.1).2.2.2.1
    refine ⟨⟨a,V,P,Q,j,z,hc,hl,he,fun _ h => (hT h.1).2.2.1,?_,?_,?_,?_,
      fun _ h => (hT h.1).2.2.2.2.1⟩,hw.trans (Nat.le_succ _),hE,hP,hQ⟩
    · intro p hp
      have ht := (hT hp.1).2.2.1.continuousAt
      have he' : T ∈ 𝓝 (j (z p)) := by rw [he p hp]; exact ho.mem_nhds hp.1
      filter_upwards [ht he',(hT hp.1).2.2.2.2.2] with t h₁ h₂
      exact ⟨h₁,(hr _).mpr (by simpa [j] using h₂)⟩
    · intro p
      have he' : z p + (b+δ) = y p + δ := by simp [z,← add_assoc]
      rw [he']; ext i
      change evaluate E p (i.castAdd a) = _
      rw [hE']
      exact at_first (coords A δ (l.symm p)) i
    · intro p hp
      have ha := ep (l.symm p)
      change evaluate P (l (l.symm p)) = (A.o (l.symm p)).1 at ha
      rwa [l.apply_symm_apply,hf p hp] at ha
    · intro p hp
      have ha := eq (l.symm p)
      change pol Q (l (l.symm p)) = (A.o (l.symm p)).2 at ha
      rw [l.apply_symm_apply,hf p hp] at ha
      exact ha

end Circuit

end MenuSheet

/-!
## Compact lifting with one finite set of polynomial expressions
-/

section MenuPiece

namespace Circuit

open AlgebraicChart

variable {n k : ℕ} {C : Palette} {b : Space n}
  {g : Space n → Space n} {f : Space n → ℂ}

theorem listed_piece (hd : Dominant g 0) {e : Exp n} {u : Space n → ℂ}
    (hp : Point C k b (fun t => (g t,u t))) (hb : Fits b e)
    (hu : Regular u 0) (he : u 0 ≠ 0) (h : ∀ᶠ z in 𝓝 0, f (g z) = mon e z * u z) :
    ∃ B : Piece f, B.A.e = e ∧ Listed C (k+1) B.A.a B.A.V B.A.π B.A.unit ∧
      ∀ᶠ z in 𝓝 0, g z ∈ B.image := by
  let δ : Space n := fun i => if e i = 0 ∧ b i = 0 then 1 else 0
  have hδ (i) : δ i ∈ C.values := by
    unfold δ; split <;> first | exact C.one | exact C.zero
  have hf : Fits (b+δ) e := by
    intro i hi
    by_contra ht
    exact hi (by simp [δ,ht,hb.mark ht])
  have hh : ∀ᶠ t in 𝓝 (0 : Space n), ∀ i, e i = 0 → (t+(b+δ)) i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : e i = 0
    · have hn : ((0:Space n)+(b+δ)) i ≠ 0 := by
        by_cases ht : b i = 0 <;> simp [δ,hi,ht]
      have ht : ContinuousAt (fun t : Space n => (t+(b+δ)) i) 0 := by fun_prop
      exact (ht.eventually_ne hn).mono fun _ hx _ => hx
    exact .of_forall fun _ h' => (hi h').elim
  obtain ⟨S,hS⟩ := choose_sheet hp hδ
    (h.and ((hu.analytic.continuousAt.eventually_ne he).and (hh.and hd)))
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
        rw [S.output _ hp,S.params,add_comm (S.z p),hf.apply,S.value _ hp]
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
  refine ⟨B,rfl,hS,?_⟩
  filter_upwards [h₀] with z hz
  exact ⟨S.j z,⟨z,hz,rfl⟩,by change evaluate S.π _ = _; rw [S.output _ (hsub hz),S.left]⟩

end Circuit

end MenuPiece

/-!
## A single set of bounded chart templates over the entire target
-/

section ListCost

namespace Circuit

variable {n D : ℕ}

def slots (n D : ℕ) :=
  let L := liftCost (capacity n D) n
  L+3^(Bounds.bound n D)*(L+(D+n+1+(D+1)^n))+3+1

def paletteBound (n D : ℕ) := paletteCost (capacity n D) n+(D+1)^n+4

/-- The finite set of coefficients applies even to different compact targets. -/
theorem list_estimate {P : Boxes.CPoly n} (hp : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ C : Palette, Small C ∧ C.values.card ≤ paletteBound n D ∧
      ∀ (U : Ultrafilter (Space n)) (x : Space n), (U : Filter _) ≤ 𝓝 x →
        ∃ B : Piece (pol P), degree B.A.e ≤ Bounds.bound n D ∧
          Listed C (slots n D) B.A.a B.A.V B.A.π B.A.unit ∧ B.image ∈ U := by
  let N := capacity n D
  let L := liftCost N n
  let d := Bounds.bound n D
  let m := D+n+1+(D+1)^n
  obtain ⟨Q,_,hQ,h⟩ := lift_estimate n D N le_rfl P hp hd
  let W := Q.enlarge (constants P)
  obtain ⟨C⟩ := compress W
  have hc : C.A.values.card ≤ paletteBound n D :=
    C.size.trans (Nat.add_le_add_right ((Q.size _).trans (Nat.add_le_add hQ (constants_bound hd))) _)
  refine ⟨C.A,C.small,hc,?_⟩
  intro U x hx
  obtain ⟨A,b,hm,hg⟩ := h _ U id x hx
  obtain ⟨T,ht,hb⟩ := hm.data
  have hg' : Point W L b A.π := hg.more (Q.more _)
  have hf : Point W (L+m) b (fun t => pol P (A.π t)) := hg'.post (Map.mv hd (Q.added _))
  have hu : Point W (3^d*(L+m)) b T.u :=
    (hf.divide_mon T.regular hb T.eqn).mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht))
  obtain ⟨B,hB,hL,hg''⟩ := listed_piece A.dom ((hg'.pair hu).compress C) hb T.regular T.nonzero T.eqn
  refine ⟨B,by rw [hB]; exact ht,hL,?_⟩
  filter_upwards [A.agrees,A.tends.eventually hg''] with t ht h'
  rwa [ht] at h'

end Circuit

end ListCost

end
end SharpPeriods.Alteration
