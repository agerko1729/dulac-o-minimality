module

public import PeriodGaps.Branches

@[expose] public section

/-!
# A projective atlas of bounded size from the difference equation
-/

namespace SharpPeriods.Alteration.Gaps

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Resolving one monic layer with the pairwise projection
-/

section gCylinder

open Circuit
open Clusters Probe Blow

variable {n d D N H k L : ℕ} {P : Source n d D} (S : Equation P)
  {I : Type} {U : Ultrafilter I} {v : I → Cyl n} {x : Space n} {b : ℂ} {C : Palette}


def fiberCost (N H : ℕ) := blowCost N (budget N (H+monicCost N)) + (N+1+H)

theorem cylinder_cost (h : Carry C n U (fun i => (v i).1) x id (pol S.A) k H)
    (hv : Tendsto v U (𝓝 (x,b))) (hm : Map C (monicCost N) P.family)
    (hC : Rich C N) (hn : n ≤ N) (hd : d ≤ N) (hq : multiplier d ≤ N) (hk : k*multiplier d ≤ N) :
    Carry C (n+1) U v (x,b) id (familyValue P) (limit (k*multiplier d) d 0) (fiberCost N H) := by
  obtain ⟨A,o,hA,hp⟩ := h
  change Point C H o A.π at hp
  obtain ⟨z,hz,he,hsep⟩ := labeled S A.regular hA (hp.post hm) hC hn hd hq hk
  let B := ramPass A.tends o (mult_pos d)
  let F := Passage.product hv (A.comp B)
  let f (i : Fin d) (x : Space n) := z x i
  let t := budget N (H+monicCost N)
  have hs : Table C o (k*multiplier d) t Finset.univ f :=
    ⟨fun i _ => hz.coord i,fun i _ j _ => hsep i j⟩
  have hh := blow_estimate C o U (Fin d) _ 0 t F.seq b F.tends Finset.univ f (fun _ => 1) hs
    (Marked.unit (.const _ _) one_ne_zero)
  simp only [one_mul,Finset.card_fin] at hh
  have hu : blowCost (k*multiplier d) t ≤ blowCost N t := by
    unfold blowCost
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hk))
  have hr : Point C (N+1+H) o (A.comp B).π := (hp.ram (mult_pos d)).mono (by omega)
  have htag : Tag C (N+1+H) (fun p : Cyl n => ((A.comp B).π (p.1-o),p.2)) (offset o (0,b)) := by
    simpa [offset] using hr.product b
  apply carry_change F (h := blowCost N t) _ htag (fun w => by simp [offset]; rfl)
  apply (hh.mono le_rfl hu).congr
  filter_upwards [continuousAt_fst.eventually he] with p hp
  change lin Finset.univ f p = (form (P.family (A.π (ram o (multiplier d) p.1)))).eval p.2
  rw [hp]
  simp [lin,Probe.factors,f,Polynomial.eval_prod]

end gCylinder

/-!
## Iterating projections of polynomial degree
-/

section gDescent

variable {n d D N : ℕ}

def grow (D : ℕ) := D + cap D D

def depth (n D : ℕ) := grow^[n] D

def width (z : ℕ) := (2*multiplier z+1)*(z+1)

def bound (n D : ℕ) := width (depth n D) ^ n

theorem input_le (n D : ℕ) : D ≤ depth n D := by
  induction n generalizing D with
  | zero => exact le_rfl
  | succ n ih => exact (Nat.le_add_right D _).trans (ih (grow D))

theorem descend_le (h : d ≤ D) : cap d d ≤ grow D := by
  refine le_trans ?_ (Nat.le_add_left (cap D D) D)
  unfold cap
  gcongr

theorem mult_mono : Monotone multiplier := by
  intro i j h
  unfold multiplier
  gcongr

theorem width_pos (z : ℕ) : 0 < width z := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem order_step {z K : ℕ} (hd : d ≤ z) (hk : 0 < K) :
    Blow.limit (K*multiplier d) d 0 ≤ K*width z := by
  unfold Blow.limit width
  calc
    _ ≤ 2*(0+K*multiplier z*(z+1))+K*(z+1) := by
      have hc := mult_mono hd
      have hh : d ≤ z+1 := hd.trans (Nat.le_succ _)
      have hle := hh.trans (Nat.le_mul_of_pos_left _ hk)
      gcongr
    _ = _ := by ring

open Circuit

def capacity (n D : ℕ) :=
  n+depth n D+multiplier (depth n D)+bound n D*multiplier (depth n D)


def liftCost (N n : ℕ) := (fun k => fiberCost N k+2)^[n] 0

theorem lift_step (N n : ℕ) : liftCost N (n+1) = fiberCost N (liftCost N n)+2 :=
  Function.iterate_succ_apply' _ _ _

theorem capacity_step (n D : ℕ) : capacity n (grow D) ≤ capacity (n+1) D := by
  have he : depth n (grow D) = depth (n+1) D := rfl
  unfold capacity bound
  rw [he]
  gcongr <;> first | exact width_pos _ | omega

def LiftEstimate (n D N : ℕ) :=
  ∀ P : Boxes.CPoly n, P ≠ 0 → P.totalDegree ≤ D → ∃ C : Palette, Rich C N ∧ C.values.card ≤ paletteCost N n ∧
    ∀ (I : Type) (U : Ultrafilter I) (v : I → Space n) (x : Space n), Tendsto v U (𝓝 x) →
      Carry C n U v x id (pol P) (bound n D) (liftCost N n)

/-- The finite palette is chosen before the ultrafilter, the target point
or any local implicit branch. -/
theorem lift_estimate (n D N : ℕ) (hN : capacity n D ≤ N) : LiftEstimate n D N := by
  induction n generalizing D with
  | zero =>
    intro P hp _
    refine ⟨startPalette N,start_rich N,by simpa [paletteCost] using start_size N,?_⟩
    intro I U v x hv
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    have he : pol P 0 ≠ 0 := fun h => nonzero_poly hp 0 (.of_forall fun t => by
      change pol P t = 0
      rw [Subsingleton.elim t 0,h])
    refine ⟨Passage.identity hv,0,(Marked.unit ((PolyMap.mv P).regular 0) he).mono (Nat.zero_le _),?_⟩
    exact (Point.unshifted (C := startPalette N) 0).congr (.of_forall fun _ => zero_add _)
  | succ n ih =>
    intro P hp hD
    obtain ⟨z,hz,hz'⟩ := Sweep.pick hp
    let F := Sweep.monic P z
    obtain ⟨S⟩ := equation F
    have hb := (capacity_step n D).trans hN
    obtain ⟨C,hC,hsize,hc⟩ := ih (grow D) hb S.A S.nonzero (S.degree.trans (descend_le hD))
    let A := C.enlarge (values F z)
    have hm := C.more (values F z)
    have ha : Rich A N := hC.more hm
    have hh := C.added (values F z)
    have hL := hD.trans (input_le (n+1) D)
    have hd : P.totalDegree ≤ N := by unfold capacity at hN; omega
    have hn : n ≤ N := by unfold capacity at hN; omega
    have he : depth n (grow D) = depth (n+1) D := rfl
    have hq : multiplier P.totalDegree ≤ N := (mult_mono hL).trans (by unfold capacity at hN; omega)
    have hk : bound n (grow D) * multiplier P.totalDegree ≤ N :=
      (Nat.mul_le_mul_left _ (mult_mono hL)).trans (by unfold capacity at hb; rw [he] at hb; omega)
    have hs : A.values.card ≤ paletteCost N (n+1) := by
      refine (C.size _).trans ((Nat.add_le_add hsize (values_size F z hn hd hd)).trans_eq ?_)
      simp [paletteCost,Nat.succ_mul,add_assoc]
    refine ⟨A,ha,hs,?_⟩
    intro I U v x hv
    let B := Sweep.passage z hz' hv
    have hbase := hc I U (fun t => (B.seq t).1) (Sweep.back z x).1 (continuousAt_fst.tendsto.comp B.tends)
    have h' := cylinder_cost S (hbase.more hm) B.tends (Map.family F hh hn hd) ha hn hd hq hk
    have hle : Blow.limit (bound n (grow D)*multiplier P.totalDegree) P.totalDegree 0 ≤ bound (n+1) D :=
      order_step hL (pow_pos (width_pos _) _)
    rw [lift_step]
    apply carry_change B (p := id) _ ((Map.direction hh).tag _) (fun _ => rfl)
    apply ((h'.mono hle le_rfl).unit (Regular.const _ _) hz).congr
    exact .of_forall fun p => (Sweep.monic_eq P z hz p).symm

end gDescent

/-!
## Templates for the projective alteration by pairwise projections
-/

section gList

open Circuit AlgebraicChart

variable {n D : ℕ}

def slots (n D : ℕ) :=
  let L := liftCost (capacity n D) n
  L+3^(bound n D)*(L+(D+n+1+(D+1)^n))+3+1

def paletteBound (n D : ℕ) := paletteCost (capacity n D) n+(D+1)^n+4

/-- The finite set of coefficients applies even to different compact targets. -/
theorem list_estimate {P : Boxes.CPoly n} (hp : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ C : Palette, Small C ∧ C.values.card ≤ paletteBound n D ∧
      ∀ (U : Ultrafilter (Space n)) (x : Space n), (U : Filter _) ≤ 𝓝 x →
        ∃ B : Piece (pol P), degree B.A.e ≤ bound n D ∧
          Listed C (slots n D) B.A.a B.A.V B.A.π B.A.unit ∧ B.image ∈ U := by
  let N := capacity n D
  let L := liftCost N n
  let d := bound n D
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

variable {P : Boxes.CPoly n}

def size (n D : ℕ) :=
  let k := slots n D
  Circuit.menuCost (paletteBound n D+n+k+1) k

def chartRate (n D : ℕ) :=
  let k := slots n D
  let M := size n D
  let d := bound n D
  1+n+k+d+M+Circuit.nameBound n k d M

def atlasRate (n D : ℕ) := (n+1)*chartRate n (D+1)+D

/-- The same finite list works simultaneously for all compact subsets of
the target. Its bound depends only on dimension and degree. -/
theorem effective_lifting (hp : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ s : Finset (Chart (pol P)), s.card ≤ chartRate n D ∧
      (∀ A ∈ s, A.Small (chartRate n D) ∧ degree A.e ≤ bound n D ∧ A.Maximal) ∧ CompactLifting s := by
  classical
  obtain ⟨C,hc,hp',ht⟩ := list_estimate hp hd
  let k := slots n D
  let M := size n D
  let d := bound n D
  let H := chartRate n D
  have hh : H = 1+n+k+d+M+nameBound n k d M := rfl
  have hm (a) (ha : a ≤ k) : Cheap (menu (n+a) C k) M :=
    menu_budget hc (by omega) k
  let B (j : Name n C k d) := (decode j).chart (pol P)
  let s := Finset.univ.image B
  have hnum : s.card ≤ H := Finset.card_image_le.trans
    ((name_card (fun a ha => (hm a ha).1)).trans (by omega))
  refine ⟨s,hnum,?_,lift_list ht (fun j => Finset.mem_image_of_mem B (Finset.mem_univ j))⟩
  intro A hA
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
  have ha : j.1.val ≤ k := Nat.le_of_lt_succ j.1.isLt
  have he : degree (B j).e ≤ d := j.2.2.2.2.property
  have hu (q) (hq : q ∈ menu (n+j.1.val) C k) : Size q H := ((hm _ ha).2 q hq).mono (by omega)
  refine ⟨⟨?_,?_,he.trans ?_,fun i => hu _ (j.2.1 i).property,fun i => hu _ (j.2.2.1 i).property,
    hu _ j.2.2.2.1.property⟩,he,rfl⟩
  · change 1 ≤ H; omega
  · change n+j.1.val ≤ H; omega
  · change d ≤ H; omega

theorem effective_compact (hp : P ≠ 0) (hd : P.totalDegree ≤ D)
    {K : Set (Space n)} (hc : IsCompact K) :
    ∃ (r : ℕ) (B : Fin r → Piece (pol P)), r ≤ chartRate n D ∧
      (∀ j, (B j).A.Small (chartRate n D) ∧ degree (B j).A.e ≤ bound n D ∧ (B j).A.Maximal) ∧
      ∀ x ∈ K, ∃ i, x ∈ (B i).image := by
  classical
  obtain ⟨s,hs,he,hL⟩ := effective_lifting hp hd
  obtain ⟨B,hB,h⟩ := lift_pieces hL hc
  let e := Fintype.equivFin s
  refine ⟨_,fun j => B (e.symm j),by simpa using hs,?_,fun x hx => ?_⟩
  · intro j
    rw [hB]
    exact he _ (e.symm j).property
  obtain ⟨i,hi⟩ := h x hx
  exact ⟨e i,by simpa using hi⟩

end gList

/-!
## A projective atlas of bounded size from the difference equation
-/

section gAtlas

open AlgebraicChart Projective

variable {n D H J : ℕ} {P : Boxes.CPoly n}

structure AtlasBound (A : Atlas P) (H : ℕ) : Prop where
  count : A.count ≤ H
  window : ∀ j, (A.W j).B.A.Small H
  power : ∀ j, (A.W j).p.k = P.totalDegree
  maximal : ∀ j, (A.W j).B.A.Maximal

theorem AtlasBound.mono {A : Atlas P} (h : AtlasBound A H) (he : H ≤ J) : AtlasBound A J :=
  ⟨h.count.trans he,fun j => (h.window j).mono he,h.power,h.maximal⟩

theorem atlas (hP : P ≠ 0) (hd : P.totalDegree ≤ D) : ∃ A : Atlas P, AtlasBound A (atlasRate n D) := by
  classical
  let S i := standard i hP
  have hh i := effective_compact (S i).mark.nonzero
    ((marked_degree i hP).trans (Nat.succ_le_succ hd)) (isCompact_closedBall (0 : Space n) 1)
  choose r B hr hb hcov using hh
  let J := Σ i : Option (Fin n), Fin (r i)
  let e := Fintype.equivFin J
  let W (j : J) : Window P := ⟨j.1,S j.1,B j.1 j.2⟩
  have hi (j : J) := hb j.1 j.2
  have hn : Fintype.card J ≤ atlasRate n D := by
    simp only [J,Fintype.card_sigma,Fintype.card_fin]
    calc
      _ ≤ ∑ _ : Option (Fin n), chartRate n (D+1) := Finset.sum_le_sum fun i _ => hr i
      _ = (n+1)*chartRate n (D+1) := by simp
      _ ≤ _ := Nat.le_add_right ..
  have hs : chartRate n (D+1) ≤ atlasRate n D :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (Nat.le_add_right ..)
  refine ⟨⟨Fintype.card J,fun i => W (e.symm i),fun x hx => ?_⟩,
    hn,fun j => (hi (e.symm j)).1.mono hs,
    fun _ => rfl,fun j => (hi (e.symm j)).2.2⟩
  obtain ⟨i,hi,hi'⟩ := choose_chart x
  have hn := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hi)
  obtain ⟨l,p,hp,heval⟩ := hcov i (change i x) (by simpa using hi')
  let j : J := ⟨i,l⟩
  refine ⟨e j,?_⟩
  simp only [Equiv.symm_apply_apply]
  have hy : (W j).y p = change i x := heval
  have ht : (W j).target p = x := by rw [Window.target_eq,hy]; exact change_change i x hn
  refine ⟨p,⟨hp,((W j).good_iff ((B i l).part hp)).mpr ?_⟩,ht⟩
  rw [hy,ht]
  exact ⟨by change den i (change i x) ≠ 0; simp [hn],hx⟩

end gAtlas

end
end SharpPeriods.Alteration.Gaps
