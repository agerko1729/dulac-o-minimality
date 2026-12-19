module

public import PeriodBridge.Closure
public import PeriodBridge.Family
public import PeriodBridge.Theorem
public import PeriodHeight.Count
public import PeriodPacking.Table

@[expose] public section

/-!
# Logarithmic chart charges from a numerical lifting bound
-/

namespace SharpPeriods.Counts

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Composition of elementary estimates in the period hierarchy
-/

section qFoundation

open Height SharpLN SharpLN.LN Boxes AlgebraicChart

variable {s t a b k j : ℕ}

theorem start (h : a ≤ s) : Within s 0 a := h

theorem combine (h : Within s k t) (g : Within t j a) : Within s (j+k) a := by
  unfold Within
  rw [Function.iterate_add_apply]
  exact g.trans ((levelZero_mono.iterate j) h)

theorem merge (h : Within s k a) (g : Within s j b) : Within s (max k j) (max a b) :=
  max_le (h.up (le_max_left ..)) (g.up (le_max_right ..))

attribute [local irreducible] Within

theorem product (h : Within s k a) (g : Within s j b) : Within s (max k j+2) (Size.product a b) :=
  ((h.add g).add (h.mul g)).up (by omega)

theorem power (h : Within s k a) (g : Within s j b) : Within s (max k j+2) (Size.power a b) :=
  ((h.mul g).add (g.pow h)).up (by omega)

theorem diff (h : Within s k a) : Within s (k+2) (Size.diff a) :=
  (h.add (h.mul h)).up (by omega)

theorem price (hs : 10 ≤ s) (h : Within s k a) (g : Within s j b) :
    Within s (max k j+2) (Delineation.price a b) :=
  ((g.add (start (by omega : 2 ≤ s))).pow ((start hs).pow h)).up (by omega)

theorem cad (hs : 1000 ≤ s) (h : Within s k a) : Within s (k+2) (cadExponent a) :=
  ((start hs).pow (h.add (start (by omega : 2 ≤ s)))).up (by omega)

theorem mesh (hs : 4 ≤ s) (h : Within s k a) : Within s (k+4) (Part.countCap a) := by
  have hh := h.add h
  exact (((((start hs).mul h).mul h).add (start (by omega : 1 ≤ s))).pow (hh.add hh)).up (by omega)

theorem packing (hs : 4 ≤ s) (h : t ≤ s) : Within s 12 (Packing.rate t) := by
  have a := start h
  have b := start (show 1 ≤ s by omega)
  have w : Within s 2 (Packing.width t) := (b.add a).add a
  have m : Within s 3 (Packing.mass t) := ((a.add b).pow (a.add a)).mul a
  have e : Within s 5 (Packing.entry t) := (w.add m).add (m.mul (w.pow a))
  have q := product e e
  have g : Within s 9 (Packing.profileRate t) := (e.add q).add (q.mul q)
  exact ((a.add g).add (a.mul (mesh hs a))).up (by decide)

end qFoundation

/-!
## Rule degrees and norms of the implicit chart presentations
-/

section qSelector

open Height SharpLN AlgebraicChart Affine.Model

variable {s t : ℕ}

attribute [local irreducible] Within

theorem selector (hs : 2 ≤ s) (h : t ≤ s) : Within s 24 (Selector.cap (t+t) t) := by
  have u := start h
  have o := start (show 1 ≤ s by omega)
  have m := u.add u
  have j : Within s 6 (Selector.jacCap (t+t) t) :=
    ((m.factorial.add o).mul (power m ((diff u).add o)))
  have f : Within s 11 (Selector.firstCap (t+t) t) :=
    product o ((m.add o).mul (product j (diff u)))
  have g : Within s 16 (Selector.lastCap (t+t) t) :=
    product (power (start hs) o) ((m.add o).mul (product (diff j) f))
  exact (f.add g).up (by decide)

theorem rules (hs : 2 ≤ s) (h : t ≤ s) : Within s 40 (ruleCap t t t) := by
  have u := start h
  have o := start (show 1 ≤ s by omega)
  have K := selector hs h
  have j : Within s 27 (Chain.alongCap (t+t+1) (Selector.cap (t+t) t) t) :=
    (((u.add u).add o).add o).mul (product K (diff u))
  have i := product (power (start hs) o) j
  have e := product o (j.add (product o j))
  exact ((K.add i).add e).up (by decide)

theorem length_bound (hs : 1 ≤ s) (h : t ≤ s) : Within s 4 (length t t t) := by
  have u := start h
  have a := u.mul (u.mul u)
  exact ((u.add u).add (start hs)).add (a.add a)

theorem degree_bound (hs : 2 ≤ s) (h : t ≤ s) : Within s 42 (degreeCap t t t) :=
  product (start (show 1 ≤ s by omega)) (rules hs h)

theorem norm_bound (hs : 2 ≤ s) (h : t ≤ s) : Within s 44 (normCap t t t t) :=
  (start h).add ((length_bound (by omega) h).mul (degree_bound hs h))

end qSelector

/-!
## Level-zero estimates for the horizontal family
-/

section qPatch

open Height SharpLN AlgebraicChart Affine.Model

variable {s t : ℕ}

attribute [local irreducible] Within

theorem relation (hs : 10 ≤ s) (h : t ≤ s) : Within s 10 (relationCap t t t t t t t) := by
  have u := start h
  have v := start (show 2 ≤ s by omega)
  have a := u.add u
  have m := a.add a
  have l := (u.add a).add m
  have d := u.add ((a.add v).add ((m.add u).add m))
  exact (price hs l d).up (by decide)

theorem patch_format (hs : 8 ≤ s) (h : t ≤ s) : Within s 64 (Family.patchFormat t) := by
  have u := start h
  have o := start (show 1 ≤ s by omega)
  have v := start (show 2 ≤ s by omega)
  have a := u.add u
  have q := u.mul u
  have l := ((length_bound (by omega) h).add q).add (u.add q)
  have d := merge (degree_bound (by omega) h) v
  have b := norm_bound (by omega) h
  have k := ((u.mul b).add (u.mul o)).add o
  have y := (b.add o).add (q.mul ((u.add k).add (u.mul o)))
  have p := v.mul ((y.mul (v.pow d)).add (v.mul (u.add q)))
  have f := merge (start hs) (merge (a.add (l.add l)) (merge (v.mul d) p))
  have w := merge (merge f ((a.add (l.add l)).add v)) ((((u.add a).add o).add a).add (l.add l))
  exact ((w.add (u.add q)).add (a.add u)).up (by decide)

theorem patch_degree (hs : 1000 ≤ s) (h : t ≤ s) : Within s 64 (Family.patchDegree t) := by
  have u := start h
  have o := start (show 1 ≤ s by omega)
  have v := start (show 2 ≤ s by omega)
  have b := norm_bound (by omega) h
  have k := ((u.mul b).add (u.mul o)).add o
  have y := o.add (u.mul ((o.add k).add u))
  have p := v.mul ((u.add o).add o)
  have g := (o.add ((start (show 3 ≤ s by omega)).mul (u.add (u.mul u)))).add
    ((start (Nat.zero_le s)).add (v.mul (merge o p)))
  have f := g.add (v.mul (p.add y))
  have d := (((relation (by omega) h).add u).add (u.mul v)).add v
  have e := (d.add v).pow (cad hs (u.add (u.add u)))
  exact (((start (show 8 ≤ s by omega)).pow u).mul (e.mul (f.add o))).up (by decide)

theorem family_format (hs : 1000 ≤ s) (h : t ≤ s) : Within s 68 (Family.formatCap t) := by
  have u := start h
  have o := start (show 1 ≤ s by omega)
  have v := start (show 2 ≤ s by omega)
  have a := (u.add u).add u
  have c := ((merge a (patch_format (by omega) h)).add a).add v
  exact (merge c ((u.add o).add (u.add u))).up (by decide)

theorem family_degree (hs : 1000 ≤ s) (h : t ≤ s) : Within s 68 (Family.degreeCap t) := by
  have u := start h
  have v := start (show 2 ≤ s by omega)
  have a := (u.mul (mesh (by omega) u)).mul (patch_degree hs h)
  exact ((a.add (start (show 7 ≤ s by omega))).add ((u.add v).pow (cad hs u))).up (by decide)

theorem cost (hs : 1000 ≤ s) (h : t ≤ s) : Within s 72 (Bridge.cost t) :=
  ((((family_format hs h).add (family_degree hs h)).add (start h)).add
    (start (show 2 ≤ s by omega))).up (by decide)

end qPatch

/-!
## The label request and conversion of volume graphs into integral graphs
-/

section qVolume

open Volumes Height SharpLN

variable {s n e d t : ℕ}

attribute [local irreducible] Within

theorem labels (hs : 10 ≤ s) (hn : n ≤ s) : Within s 8 (labelCount n) := by
  have a := start hn
  have o := start (show 1 ≤ s by omega)
  have v := start (show 2 ≤ s by omega)
  have f := start (show 4 ≤ s by omega)
  have h := v.mul (price hs a a)
  exact v.mul (price hs (((a.add o).add (a.add o)).add o) ((h.mul v).add f))

theorem request (hs : 10 ≤ s) (hn : n ≤ s) : Within s 12 (requestSize n) := by
  have e := labels hs hn
  have o := start (show 1 ≤ s by omega)
  have v := start (show 2 ≤ s by omega)
  exact ((((start hn).add o).add e).add ((e.add o).mul (e.add v))).up (by decide)

theorem volume (hs : 51 ≤ s) (hn : n ≤ s) (he : e ≤ s) (hd : d ≤ s) (ht : t ≤ s) :
    Within s 16 (volumeFormat n n d e t + volumeDegree n d e t) := by
  have a := start hn
  have E := start he
  have D := start hd
  have T := start ht
  have o := start (show 1 ≤ s by omega)
  have v := start (show 2 ≤ s by omega)
  have w := start (show 3 ≤ s by omega)
  have f := start (show 4 ≤ s by omega)
  have five := start (show 5 ≤ s by omega)
  have nx := a.add o
  have u := (E.add v).mul ((D.add o).pow nx)
  have hF : Within s 8 (strictFormat (n+1) (n+1) d e t) :=
    (((T.add (five.mul u)).add nx).add nx).add (start (show 7 ≤ s by omega))
  have hD : Within s 4 (strictDegree d e t) :=
    ((T.add (start (show 17 ≤ s by omega))).add ((E.add o).mul (D.add w))).add (v.mul (o.add D))
  have x := ((hF.add (E.mul (v.mul (a.add f)))).add (w.mul a)).add (start (show 11 ≤ s by omega))
  have y := (f.mul (((f.pow E).mul (hD.add (start (show 10 ≤ s by omega)))).add a)).add (start hs)
  exact (x.add y).up (by decide)

end qVolume

/-!
## Arithmetic sizes of the coefficient space and the admissible base
-/

section qSign

open Height AlgebraicChart Volumes Flat.Volume

variable {s m d l : ℕ}

attribute [local irreducible] Within

theorem data_size (hs : 4 ≤ s) (hm : m ≤ s) (hd : d ≤ s) (hl : l ≤ s) :
    Within s 3 (arity m d l) ∧ Within s 5 (rank m d l) ∧ Within s 12 (l+1+finalSize m d l) := by
  have M := start hm
  have D := start hd
  have L := start hl
  have o := start (show 1 ≤ s by omega)
  have v := start (show 2 ≤ s by omega)
  have q := L.add v
  have u := (M.add q).mul D
  have c := (u.add o).pow M
  have b := q.mul c
  have y := (v.add b).mul (o.add (v.mul u))
  have f := ((start hs).pow c).mul ((y.add o).mul (b.add o))
  exact ⟨(q.mul ((D.add o).pow M)).down (Height.arity_le ..),c.down (Connection.states_le ..),(L.add o).add f⟩

theorem region (hs : 10 ≤ s) (hm : m ≤ s) (hd : d ≤ s) (hl : l ≤ s)
    {a : ℕ} (ha : Within s 12 a) :
    Within s 14 (SharpLN.Delineation.price (arity m d l+m) (regionDegree d l a)) := by
  have o := start (show 1 ≤ s by omega)
  have v := start (show 4 ≤ s by omega)
  have h := (data_size (by omega) hm hd hl).1
  have f := merge v (merge ha (((start hl).add o).mul (o.add (start hd))))
  exact price hs (h.add (start hm)) f

theorem sign_bound {D : Sys m d l} (hs : 10 ≤ s) (hm : m ≤ s) (hd : d ≤ s) (hl : l ≤ s)
    (he : D.den.totalDegree ≤ finalSize m d l) : Within s 14 (Bridge.signBound D) :=
  region hs hm hd hl ((data_size (by omega) hm hd hl).2.2.down (he.trans (Nat.le_add_left ..)))

theorem admissible_degree (hs : 1000 ≤ s) (hm : m ≤ s) (hd : d ≤ s) (hl : l ≤ s) :
    Within s 16 (Bridge.admissibleDegree m d l) := by
  have f := region (by omega) hm hd hl ((start (Nat.zero_le s)).up (show 0 ≤ 12 by decide))
  have h := (data_size (by omega) hm hd hl).1
  exact (f.add (start (show 2 ≤ s by omega))).pow (cad hs h)

end qSign

/-!
## Logarithmic chart charges from a numerical lifting bound
-/

section qRaw

open Height AlgebraicChart Volumes Flat.Volume

variable {s m d l t T : ℕ}

attribute [local irreducible] levelZero

theorem charts {D : Sys m d l} {hf : D.ZeroCurvature} {W : Fin t → Packing.RawChart (arity m d l)}
    (hs : 10 ≤ s) (hm : m ≤ s) (hd : d ≤ s) (hl : l ≤ s)
    (he : D.den.totalDegree ≤ finalSize m d l)
    (hc : Packing.Covers W (Bridge.ordinary D hf) T) (hp : ∀ i, degreeBound (W i).map s)
    (ht : t ≤ s) (hT : 0 < T) (hTs : T ≤ s) :
    ∃ j ≤ levelZero^[32] s, Bridge.Charts D hf j := by
  let u := T+arity m d l+arity m d l+rank m d l+(s+1)+Bridge.signBound D+t+(l+1+finalSize m d l)
  have hI : MapsTo (baseMap (Bridge.source D s).map) (Bridge.source D s).source (Bridge.ordinary D hf).base := by
    intro x hx
    change baseMap (Bridge.coordinates _) x ∈ Bridge.base D
    rw [Bridge.coordinates_map,Bridge.base_real]
    exact hx.1
  have hP : ∀ i, degreeBound (W i).map (s+1) :=
    fun i j => ⟨(hp i j).1.trans (Nat.le_succ _),(hp i j).2.trans (Nat.le_succ _)⟩
  obtain ⟨v,A,hA⟩ := Packing.family hc hT hP hI (U := u) (Nat.le_add_right ..)
  have hh : Within s 20 u := by
    obtain ⟨ha,hr,hi⟩ := data_size (by omega) hm hd hl
    have hg := sign_bound hs hm hd hl he
    have h₀ := (start (le_refl s)).add (start (show 1 ≤ s by omega))
    have h₁ := ((((start hTs).add ha).add ha).add hr).add h₀
    exact (((h₁.add hg).add (start ht)).add hi).up (by decide)
  have ho : s ≤ levelZero^[20] s := levelZero_iterate s (Nat.zero_le _)
  have hv := packing ((show 4 ≤ s by omega).trans ho) hh
  have hj : Within s 32 (Packing.rate u) := combine (j := 12) (k := 20) (show Within s 20 (levelZero^[20] s) from le_rfl) hv
  exact ⟨_,hj,(Nat.le_add_left _ _).trans (Packing.le_rate u),s,v,A,hA⟩

end qRaw

end
end SharpPeriods.Counts
