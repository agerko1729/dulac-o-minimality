module

public import PeriodDiagram.Represent
public import PeriodFilling.Fiber
public import PeriodElementary.Periods
public import PeriodConverse.Reduct

@[expose] public section

/-!
# The numerical budget for diagram reduction

The filling algorithm has a polynomial bound in
the sign budget at fixed dimension. Its exponent
is absorbed once, before processing any columns.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating

namespace SharpPeriods.Diagram

variable {N k d j x : ℕ}

attribute [local irreducible] price height Counts.upper

theorem room (hk : k ≤ N) : Room k N (height N 240) := by
  have ha := Fits.start (show N ≤ N from le_rfl)
  have hb := Fits.start hk
  have hc := Fits.const N (by decide : 4 ≤ 2^20)
  have he := Fits.const N (by decide : 8 ≤ 2^20)
  have hv := Fits.const N (by decide : 10 ≤ 2^20)
  exact ⟨(ha.add hc).widen (by decide),(hv.pow (he.mul (ha.add (Fits.one N)))).widen (by decide),
    ((hb.add hc).pow (hb.add (Fits.one N))).widen (by decide)⟩

theorem filler_exponent (N : ℕ) : Counts.upper 9 (N+1) ≤ height N 240 :=
  (Elementary.upper_at ((Fits.start (show N ≤ N from le_rfl)).add (Fits.one N)) 9).widen (by decide)

theorem price.fills [Fact (4 ≤ d)] {B : Elementary.Budget} (hd : Counts.upper 9 B.dimension ≤ d)
    (hx : B.tests ≤ price d j) {m : ℕ} (he : m ≤ Elementary.room B) :
    Elementary.height B m ≤ price d (j+2) := by
  have hv := ((Counts.initial 9 B.dimension).trans hd).trans (price.start j)
  exact price.power (price.add hv hx) ((Elementary.exponent_bound he).trans hd)

theorem price.recursion (hk : k ≤ N) : price (height N 240) (8*k) ≤ height N 242 := by
  have he := (Fits.const N (by decide : 8 ≤ 2^20)).mul (Fits.start hk)
  exact (price.within (fits_height N 240) he).widen (by decide)

theorem term_bound (N : ℕ) : Fits N 246 (termCost (height N 242) N) := by
  have he := (Fits.start (show N ≤ N from le_rfl)).add (Fits.one N)
  have hv := (Fits.const N (by decide : 3 ≤ 2^20)).add ((Fits.const N (by decide : 17 ≤ 2^20)).mul he)
  have hg := price.within (fits_height N 242) hv
  exact (he.mul (he.mul hg)).widen (by decide)

namespace Geometry

variable {G : Shape} {a : ℕ} {B : Bundle G (RealSpace a)} (T : Geometry B k N)
    {t : RealSpace a}

def Fillable (R : (B.fiber t).Description) (N d : ℕ) :=
  ∀ n ≤ N, ∀ j x, N ≤ x → x ≤ price d j → R.Fillers n x (price d (j+2))

theorem plan (ht : t ∈ T.valid) (hd : Room k N d) (hf : Fillable (T.coords.node t) N d)
    (h0 : height N 210 ≤ d) :
    (T.coords.node t).Plan k (height N 210) (fun n => price d (8*n)) := by
  let _ := hd.fact
  have hN : N ≤ d := (Nat.le_add_right ..).trans hd.size
  refine ⟨h0.trans (price.start _),fun n hn => ?_⟩
  let j := 8*n
  let b := price d (j+4)
  let x := b+G.count*(N*price d j)
  have hn' := (Nat.le_of_lt hn).trans T.small.degree
  have hA := (T.maps.restrict Subset.rfl hN).charge ht (n := n) (l := j)
    (fun i r => hd.pow (by have := T.small.size i; have := T.small.size r; omega))
  have he : x ≤ price d (j+5) := by
    have hh := price.mul (hN.trans (price.start j)) (le_refl (price d j))
    have hv := price.mul ((T.small.nodes.trans hN).trans (price.start (j+1))) hh
    exact price.add le_rfl (hv.trans (price.mono (by omega : j+2 ≤ j+4)))
  have hs : N ≤ x := (hN.trans (price.start (j+4))).trans (Nat.le_add_right ..)
  refine ⟨b,N,price d (j+7),T.small.arrows,hA,hf n hn' (j+5) x hs he,?_⟩
  exact (price.add (h0.trans (price.start (j+7))) le_rfl).trans (price.mono (by unfold j; omega))

theorem span_bound (ht : t ∈ T.valid) (hf : Fillable (T.coords.node t) N (height N 240)) :
    (T.coords.node t).Spans k (height N 242) := by
  have hn : (T.coords.node t).NodeCycles k (height N 210) := fun n h =>
    T.nodes t le_rfl n (h.trans T.small.degree)
  exact (T.coords.node t).spans (T.cancel t ht) _ hn
    (T.plan ht (room T.small.degree) hf (hierarchy _ (by decide)))
    (fun n h => price.recursion (h.trans T.small.degree))

end Geometry

end SharpPeriods.Diagram

end

/-!
## Normalizing classes of finite diagrams

At each node the boundary of the next chain is
already known. The list of bounded fillers handles
that boundary. Reducing the remaining ordinary
cycle uses the finite core at the node.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles SharpPeriods.Cycles.Size SharpPeriods.Triangulating
open SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.Geometry

attribute [local irreducible] price height Counts.upper

variable {G : Shape} {a k n N d M : ℕ} {B : Bundle G (RealSpace a)}
    (T : Geometry B k N) (t : RealSpace a)

theorem fillers (hn : n ≤ M) (hm : N ≤ M) (hd : N ≤ d) :
    (T.coords.node t).Fillers n d (Filling.price M d) := by
  intro i x hx
  let z := boundary _ n x
  have hs := (Nat.le_add_left _ _).trans ((T.small.size i).trans hm)
  obtain ⟨S,hS,hp,hf⟩ := Filling.fiber_fillers (B := B.node i) hs hn
    ((T.locus i).mono hd) t z.support hx.count (fun σ hσ => (sample_iff _).mp (hx.belongs hσ))
  obtain ⟨b,hb,hb'⟩ := hf z Finset.Subset.rfl ⟨x,rfl⟩
  exact ⟨b,hb.symm,fun _ hσ => (sample_iff _).mpr (hp _ (hb' hσ)),(Finset.card_le_card hb').trans hS⟩

theorem fillable : Fillable (T.coords.node t) N (height N 240) := by
  let _ := height_fact N 240
  intro m hm j x hx hq i z hz
  obtain ⟨u,hu,hv⟩ := T.fillers t hm le_rfl hx i z hz
  exact ⟨u,hu,hv.widen (price.fills (filler_exponent N) hq (Filling.price_room N x))⟩

theorem spans (ht : t ∈ T.valid) : (T.coords.node t).Spans k (height N 242) :=
  T.span_bound ht (T.fillable t)

theorem shift (ht : t ∈ T.valid) : Nonempty (T.maps.support ht).Shift := by
  apply (T.coords.node t).shift
  · intro l
    refine ⟨height (N+l) 210,fun m hm => ?_⟩
    exact T.nodes t (M := N+l) (by omega) m (by omega)
  · intro m d
    refine ⟨Filling.price (N+m) (N+d),fun i z hz => ?_⟩
    exact T.fillers t (by omega : m ≤ N+m) (Nat.le_add_right ..) (Nat.le_add_right ..)
      i z (hz.widen (Nat.le_add_left ..))

theorem pairing (ht : t ∈ T.valid) (ω : Forms T.coords) (h : ω.Cocycle t k) :
    ∃! v : (B.fiber t).H k → ℂ, ω.Evaluates t k v :=
  h.pairing T.maps ht (T.cancel t ht) (T.shift t ht).some

theorem linear (ht : t ∈ T.valid) {ω : Forms T.coords} {v : (B.fiber t).H k → ℂ}
    (h : ω.Evaluates t k v) :
    ∃ f : (B.fiber t).cycles k →ₗ[ℂ] ℂ, ∀ x, f x = v ((B.fiber t).project k x) := by
  have he : (ω.cochain t).Evaluates (T.maps.support ht) v := fun x hx => h x ((T.maps.all_iff ht _).mp hx)
  exact he.linear (T.cancel t ht) (T.shift t ht).some

end SharpPeriods.Diagram.Geometry

end

/-!
## The period graph bound for embedded finite diagrams

The weights can be arbitrary complex constants.
The sign budget counts the node and arrow graphs
and the coefficients of the forms. In the sharp
filtration only the branch cuts contribute to
the degree.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Volumes hiding Fits
open SharpPeriods.Cycles.Size

namespace SharpPeriods.Diagram

variable {b a m n r j x y : ℕ}

attribute [local irreducible] Counts.upper levelZero height

theorem Branch.Price.widen {Z : Branch b a m n r} (h : Z.Price x) (he : x ≤ y) : Z.Price y := by
  apply h.enlarge he
  gcongr

theorem Embedded.cost {Z : Branch b a m n r} (h : Embedded Z)
    (hp : IntegralBound (Counts.upper j)) : Z.Price (Counts.upper (286+j) n) := by
  obtain ⟨T,ht⟩ := h
  have hh := hierarchy n (by decide : 240 ≤ 242)
  have hb := T.price hp (Counts.upper_mono _) ((room T.data.small.degree).widen hh) ht
    (T.data.cover.widen hh) T.data.spans
  have he := Elementary.chain_within j (term_bound n)
  apply hb.widen
  rw [Geometry.upper_eq_height,show 286+j = 246+j+40 by omega]
  exact he

theorem periods_of (h : IntegralBound (Counts.upper j)) {K : ℕ → ℕ} (hp : Primrec K) (hm : Monotone K)
    (hk : ∀ n, Counts.upper (286+j) n ≤ K n) : Conclusion Embedded K := by
  refine conclusion hp hm (fun N => ?_) (fun _ _ _ N _ _ he => (he.cost h).widen (hk N))
  exact (by omega : N+1 ≤ 2^20+N) |>.trans ((Counts.initial _ N).trans (hk N))

theorem periods_small (h : IntegralBound (Counts.upper 252)) : Conclusion Embedded (Counts.upper 538) :=
  periods_of h (Counts.upper_pr _) (Counts.upper_mono _) (fun _ => le_rfl)

theorem periods (h : IntegralBound (Counts.upper 252)) : Conclusion Embedded periodFormat :=
  periods_of h periodFormat_primrec periodFormat_mono (fun n => Counts.budget (by omega : 538 ≤ 2^20+n))

namespace Geometry

variable {G : Shape} {k N : ℕ} {B : Bundle G (RealSpace a)} (T : Geometry B k N)
    (ω : Forms T.coords) (hd : ∀ t ∈ T.valid, ω.Cocycle t k)

open scoped Classical

def deRham : Pairing a where
  shape := G
  bundle := B
  dimension := k
  value t := if ht : t ∈ T.valid then (T.pairing t ht ω (hd t ht)).exists.choose else fun _ => 0

theorem deRham_value {t : RealSpace a} (ht : t ∈ T.valid) :
    ω.Evaluates t k ((T.deRham ω hd).value t) := by
  simp only [deRham,dite_eq_left ht]
  exact (T.pairing t ht ω (hd t ht)).exists.choose_spec

def embedded (hw : ω.Regular k T.valid N) : Input (T.deRham ω hd) N :=
  ⟨T,ω,hw,fun _ ht => T.deRham_value ω hd ht⟩

end Geometry

end SharpPeriods.Diagram

end

/-!
## Inclusion in the integral language

This implication is independent of quantitative
estimates on volumes. The initial class may vary
between connected components of the cut domain.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes MeasureTheory
open SharpPeriods.Cycles.Size SharpLN.Filtration

namespace SharpPeriods.Diagram

variable {b a m N r : ℕ} {L : Assignment} {Z : Branch b a m N r}

theorem Embedded.definable (h : Embedded Z) (hL : Converse.Integrals L) : Converse.Def L Z.graph := by
  obtain ⟨T,hv⟩ := h
  have hh := hierarchy N (by decide : 240 ≤ 242)
  have hd := (room T.data.small.degree).widen hh
  obtain ⟨s,_,hS⟩ := T.data.cover.widen hh
  have hN := (Nat.le_add_right ..).trans hd.size
  have hr := T.data.spans
  apply Converse.assemble (p := s) (Nat.le_add_right _ _) Z.coordinates Z.cuts
  intro y hy
  obtain ⟨U,hU,hx,⟨S⟩⟩ := hS _ (hv y hy)
  have hy' : suffix y ∈ U := hx _ (fun _ _ => Iff.rfl)
  obtain ⟨c,hc⟩ := Z.continued y hy
  obtain ⟨E,hE⟩ := S.compare T.data.small hd (T.data.maps.restrict hU hN) (T.regular.restrict hU hN)
    ⟨suffix y,hy'⟩ c (hr _ (hv y hy))
  obtain ⟨R,hR,hval⟩ := hL.combination E.moment E.weight Z.out
  refine ⟨R,hR,?_⟩
  rintro z ⟨γ,hγ⟩ v
  obtain ⟨w,hw,heq⟩ := hc z γ (fun i => ⟨(hγ i).1,(hγ i).2.1⟩)
  have ht : ∀ i, suffix (γ i) ∈ U := fun i => hx _ (fun p hm' => ((hγ i).2.2 p hm').1)
  have hz' : suffix z ∈ U := by simpa using ht 1
  have hk := Bundle.Travels.project Z.pairing.bundle (γ.map continuous_suffix) Z.pairing.dimension S.joint hy' hz' ht hw
  have hu := hE ⟨suffix z,hz'⟩ w hk _ (T.evaluates _ (hU hz'))
  have hscalar : Z.scalar z = E.value (suffix z) := heq.symm.trans hu
  change _ ↔ v = (fun i => Z.out i (Z.scalar z))
  rw [hscalar]
  exact hval _ hz' _

theorem included (h : Converse.Integrals L) (K : ℕ → ℕ) :
    Converse.Included (Periods Embedded K) L := by
  apply Converse.of_atoms
  intro n S F D hZ
  cases hZ with
  | graph Z he => exact he.definable h

end SharpPeriods.Diagram