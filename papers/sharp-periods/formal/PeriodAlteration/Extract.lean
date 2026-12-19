module

public import PeriodAlteration.Template

@[expose] public section

/-!
# Division across a marked coordinate with no new constants
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A square system selecting differences across a coordinate hyperplane
-/

section DifferenceSystem

namespace Circuit

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]
  {C : Palette} {k l : ℕ}

variable {n : ℕ} (i : Fin n)

theorem Map.wipe : Map C 0 (Alteration.wipe i) := by
  apply Map.pi
  intro j
  by_cases h : j = i
  · subst j; simpa [Alteration.wipe] using (Map.zero (E := Space n) (F := ℂ) (C := C))
  simp only [Alteration.wipe,Function.update_of_ne h]
  exact Map.var (E := Space n) j

theorem Map.single : Map C 0 (fun _ : E => (Pi.single i 1 : Space n)) := by
  apply Map.pi
  intro j
  by_cases h : j = i
  · subst j; simpa using (Map.const (E := E) C.one)
  simpa [h] using (Map.zero (E := E) (F := ℂ) (C := C))

def bundle (p : Space n × Triple E) : Triple (Space n × E) :=
  (((p.1,p.2.1.1),(wipe i p.1,p.2.1.2)),(Pi.single i 1,p.2.2))

theorem bundle_map : Map C 0 (bundle (E := E) i) :=
  ((Map.fst.pair ((Map.fst.comp .fst).comp .snd)).pair
    (((Map.wipe i).comp .fst).pair ((Map.snd.comp .fst).comp .snd))).pair
    ((Map.single i).pair (Map.snd.comp .snd))

variable {i} {p : Space n × E → E} (A : Delta C k p)

def Delta.equations (w : Space n × Triple E) : Triple E :=
  let u := bundle i w
  ((p u.1.1,p u.1.2),A.q u)

theorem Delta.map_equations (h : Map C k p) : Map C k (A.equations (i := i)) :=
  (((h.pre (Map.fst.comp .fst)).pair (h.pre (Map.snd.comp .fst))).pair A.map).pre (bundle_map i)

theorem wipe_at {x : Space n} (h : x i = 0) : wipe i x = x := by simp [wipe,← h]

omit [Layout E] [Layout F] [Layout G] in
theorem D_slice {p : E × F → G} {x : E} {y : F} (h : AnalyticAt ℂ p (x,y)) (v : F) :
    D p (x,y) (0,v) = D (fun z => p (x,z)) y v := by
  let f : F → E × F := fun z => (x,z)
  have hf : AnalyticAt ℂ f y := analyticAt_const.prod analyticAt_id
  have hv : D f y v = (0,v) := by
    change D (fun z => (x,id z)) y v = _
    rw [D_pair analyticAt_const analyticAt_id]
    simp [D]
  exact (hv ▸ D_comp (f := f) h hf v).symm

theorem Delta.nonsingular {x : Space n} {y t : E} (hi : x i = 0)
    (h : Map C k p) (hp : Nonsingular p (x,y)) :
    Nonsingular (A.equations (i := i)) (x,((y,y),t)) := by
  let f (b : E) := p (x,b)
  let g (z : Triple E) := A.q (bundle i (x,z))
  let u := ((y,y),t)
  have hf : PolyMap f := h.poly.comp ((PolyMap.const x).pair .identity)
  have hg : PolyMap g := ((A.map.pre (bundle_map i)).poly).comp ((PolyMap.const x).pair .identity)
  have h₁ : PolyMap (fun z : Triple E => f z.1.1) := hf.comp (PolyMap.fst.comp .fst)
  have h₂ : PolyMap (fun z : Triple E => f z.1.2) := hf.comp (PolyMap.snd.comp .fst)
  have he : (fun z => A.equations (i := i) (x,z)) = fun z => ((f z.1.1,f z.1.2),g z) := by
    funext z; simp [Delta.equations,bundle,wipe_at hi,f,g]
  rintro ⟨⟨a,b⟩,c⟩ hv
  rw [D_slice ((A.map_equations h).poly.analytic _),he,
    D_pair ((h₁.pair h₂).analytic _) (hg.analytic _),D_pair (h₁.analytic _) (h₂.analytic _)] at hv
  have ha := congrArg (fun u => u.1.1) hv
  have hb := congrArg (fun u => u.1.2) hv
  have hc := congrArg Prod.snd hv
  have hz (l : Triple E →L[ℂ] E) (v : Triple E) :
      D (fun w => f (l w)) u v = D f (l u) (l v) := by rw [D_comp (hf.analytic _) (l.analyticAt _),D_linear]
  have ha' : a = 0 := by
    apply hp
    rw [D_slice (h.poly.analytic _)]
    exact (hz ((ContinuousLinearMap.fst ℂ E E).comp (ContinuousLinearMap.fst ℂ (E × E) E)) ((a,b),c)).symm.trans ha
  have hb' : b = 0 := by
    apply hp
    rw [D_slice (h.poly.analytic _)]
    exact (hz ((ContinuousLinearMap.snd ℂ E E).comp (ContinuousLinearMap.fst ℂ (E × E) E)) ((a,b),c)).symm.trans hb
  subst a; subst b
  have hh : (fun z => g ((y,y),z)) = fun z => fderiv ℂ p (x,y) (Pi.single i 1,z) := by
    ext z
    simp only [g,bundle,wipe_at hi,A.der,D]
  change D g ((y,y),t) (0,c) = 0 at hc
  rw [D_slice (hg.analytic _),hh,← D_slice ((fderiv ℂ p (x,y)).analyticAt _),D_linear] at hc
  have hc' : c = 0 := hp _ hc
  simp [hc']

end Circuit

end DifferenceSystem

/-!
## Division across a marked coordinate with no new constants
-/

section Extract

namespace Circuit

open Layout

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Layout E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Layout F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Layout G]
  {C : Palette} {k l : ℕ}

variable {n : ℕ} {x : Space n} {i : Fin n}

theorem cancel_vector {a : Space n → ℂ} (ha : Regular a x) (hn : ¬ Null a x)
    {f : Space n → E} (hf : Regular f x) (he : ∀ᶠ t in 𝓝 x, a t • f t = 0) :
    ∀ᶠ t in 𝓝 x, f t = 0 := by
  have hz (i : Fin (dim E)) : Null (fun z => atCoord i (f z)) x := by
    let L := (ContinuousLinearMap.proj i).comp (vec E).toContinuousLinearMap
    have hh : Null (fun z => a z * L (f z)) x := by
      filter_upwards [he] with t ht
      rw [← smul_eq_mul,← map_smul,ht,map_zero]
    exact (null_mul ha.analytic (hf.post (.linear L)).analytic hh).resolve_left hn
  filter_upwards [eventually_all.mpr hz] with t ht
  apply (vec E).injective
  rw [map_zero]
  exact funext ht

theorem Delta.read {p : Space n × E → F} (A : Delta C k p) (t : Space n) (y z v : E)
    (h : y = z + axis i t • v) :
    axis i t • A.q (bundle i (t,((y,z),v))) = p (t,y) - p (wipe i t,z) := by
  unfold bundle
  rw [← A.hom,← A.sub]
  congr 2
  exact Prod.ext (wipe_delta i t).symm (eq_sub_of_add_eq' h.symm)

theorem Tag.extract {f : Space n → F} (h : Tag C k f x) (hi : x i = 0) :
    ∃ g, Tag C (3*k) g x ∧ ∀ᶠ t in 𝓝 x, f t - f (wipe i t) = axis i t • g t := by
  cases h with
  | @of_data W _ _ _ A hdim heq hout =>
    have := finite W
    have hy : Regular A.y x := (heq.implicit A.analytic A.zero A.regular).regular
    have hwi := (wipe_poly i).regular x
    have ht : Tendsto (wipe i) (𝓝 x) (𝓝 x) := by simpa [wipe_at hi] using hwi.analytic.continuousAt.tendsto
    obtain ⟨v,hv,hv'⟩ := hy.extract hwi (wipe_at hi) (wipe_delta i)
    let u t := ((A.y t,A.y (wipe i t)),v t)
    have hu : Regular u x := (hy.pair ((show Regular A.y (wipe i x) by rwa [wipe_at hi]).comp hwi)).pair hv
    have hh := (Regular.identity x).pair hu
    obtain ⟨B⟩ := heq.delta
    obtain ⟨Q⟩ := hout.delta
    let g t := Q.q (bundle i (t,u t))
    have hm := B.map_equations (i := i) (heq.mono (by omega))
    have hq := Q.map.pre (bundle_map i)
    have hb : ∀ᶠ t in 𝓝 x, B.q (bundle i (t,u t)) = 0 := by
      have hn : ¬ Null (axis i) x := by simpa [axis,Null] using nonzero_poly (MvPolynomial.X_ne_zero (R := ℂ) i) x
      apply cancel_vector ((axis_poly i).regular x) hn (hh.post ((B.map.pre (bundle_map i)).poly))
      filter_upwards [A.zero,ht.eventually A.zero,hv'] with t ha ha' hz
      exact (B.read _ _ _ _ hz).trans (by rw [ha,ha',sub_self])
    have hz : ∀ᶠ t in 𝓝 x, B.equations (i := i) (t,u t) = 0 := by
      filter_upwards [A.zero,ht.eventually A.zero,hb] with t ha ha' hz
      exact Prod.ext (Prod.ext ha ha') hz
    have hn : Nonsingular (B.equations (i := i)) (x,u x) := by
      simp only [u,wipe_at hi]
      exact B.nonsingular hi (heq.mono (by omega)) A.regular
    let R : Presentation x g (Triple W) :=
      ⟨_,_,u,hm.poly,hq.poly,hu.analytic,hz,.of_forall fun _ => rfl,hn⟩
    have hd : dim (Triple W) ≤ 3*k := by change dim W+dim W+dim W ≤ _; omega
    refine ⟨g,.of_data R hd hm hq,?_⟩
    filter_upwards [A.value,ht.eventually A.value,hv'] with t ha ha' hz
    rw [← ha,← ha']
    exact (Q.read _ _ _ _ hz).symm

theorem Tag.divide {f g : Space n → ℂ} (hf : Tag C k f x) (hg : Regular g x)
    (hi : x i = 0) (he : ∀ᶠ t in 𝓝 x, f t = t i * g t) : Tag C (3*k) g x := by
  obtain ⟨u,hu,he'⟩ := hf.extract hi
  have ht : Tendsto (wipe i) (𝓝 x) (𝓝 x) := by
    simpa [wipe_at hi] using ((wipe_poly i).analytic x).continuousAt.tendsto
  have hn : ¬ Null (axis i) x := by simpa [axis,Null] using nonzero_poly (MvPolynomial.X_ne_zero (R := ℂ) i) x
  refine hu.congr (cancel_germ hu.regular hg ((axis_poly i).regular x) hn ?_)
  filter_upwards [he,ht.eventually he,he'] with z ha hb hc
  have he₀ : f (wipe i z) = 0 := by simpa [wipe] using hb
  simpa only [ha,he₀,sub_zero,smul_eq_mul,axis] using hc.symm

end Circuit

end Extract

end
end SharpPeriods.Alteration
