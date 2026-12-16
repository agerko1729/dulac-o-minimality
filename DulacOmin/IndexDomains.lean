module

public import DulacOmin.IndexCrossings
public import DulacOmin.IndexAdditivity
public import DulacOmin.IndexCondition
public import DulacOmin.ReturnDomains

@[expose] public section

/-!
# Domains without equilibria of positive index

This gives the index theorem of *A common o-minimal structure for Dulac maps and
first returns*. Winding additivity and the secant
comparison exclude both periodic trajectories and two encounters
with one embedded transversal. Empty fibers are permitted. The
restriction to the good parameters takes place inside the formula.
-/

noncomputable section
open Set Function Dulac Hilbert16 Hilbert16.Interior.Bridge

namespace DulacOmin.Index

theorem Nonpositive.noLoop {X : Plane → Plane} {G : Set Plane} [SimplyConnectedSpace G]
    (hn : Nonpositive X G) (hc : Continuous X) (ho : IsOpen G) (hf : {x ∈ G | X x = 0}.Finite) :
    NoLoop X G := by
  intro f h hm
  have hp (t) : f t ∈ G ∧ X (f t) ≠ 0 :=
    ⟨hm (mem_range_self _),vec.map_ne_zero_iff.mp ((h.field hc).nz t)⟩
  obtain ⟨s,n,hs,he⟩ := index_additivity hc ho hn hf h.cont h.per hp
  let k := turn (fun t => vec (X (f t)))
  have hk : k ≠ 0 := by
    obtain ⟨F,c,hF⟩ := h.toSimple.secant
    intro hz
    apply hF.nz
    rw [h.increment hc hF,show turn (fun t => vec (X (f t))) = 0 from hz,Int.cast_zero,zero_mul]
  have hsum : k*k ≤ 0 := calc
    k*k = ∑ x ∈ s, k * (n x * turn (fun t => vec (f t - x))) := by rw [← Finset.mul_sum,← he]
    _ ≤ 0 := by
      apply Finset.sum_nonpos
      intro x hx
      have hout : x ∉ range f := by
        rintro ⟨t,rfl⟩
        exact (hp t).2 (hs _ hx).2.1
      rw [mul_left_comm]
      exact mul_nonpos_of_nonpos_of_nonneg (hs x hx).2.2 (h.sign hc hout)
  exact (mul_self_pos.mpr hk).not_ge hsum

variable {A : Type} {V : A × Plane → Plane} {G H S : Set (A × Plane)}

/-- This agrees with the prescribed subset on parameters having only
isolated zeros of nonpositive index, and is empty otherwise. -/
def region (V : A × Plane → Plane) (G H : Set (A × Plane)) : Set (A × Plane) :=
  {w | Nonpositive (fun z => V (w.1,z)) (Cone.fibre G w.1) ∧ w ∈ H}

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom} {d : ℕ}

theorem index_domains (hc : ComponentTheorem T) (hm : SquarePassage T) (hb : Returns.PlanarBound T)
    (hp : PolynomialFamily d V) (hv : DefMap T univ V) (hg : Definable T G)
    (ho : ∀ a, IsOpen (Cone.fibre G a))
    (hs : ∀ a, (Cone.fibre G a).Nonempty → SimplyConnectedSpace (Cone.fibre G a))
    (hh : Definable T H) (hsub : H ⊆ G) :
    Definable T {a | Nonpositive (fun z => V (a,z)) (Cone.fibre G a)} ∧
      Definable T (Cone.reach V (region V G H)) ∧
      ∀ S, Definable T S → Definable T (Cone.hits V (region V G H) S) := by
  have hnp := nonpositive_definable hc hp hv hg
  have hd : Definable T (region V G H) :=
    (hnp.pull (ContinuousLinearMap.fst ℝ A Plane)).inter hh
  have hcross (a : A) : Returns.FewCrossings (fun z => V (a,z)) (sliceAt (region V G H) a) := by
    have ha := continuousOn_univ.mp (hp.analytic a).continuousOn
    refine NoLoop.fewCrossings ?_ ha
    intro f h hf
    obtain ⟨hn,h₀⟩ := hf (mem_range_self 0)
    let _ := hs a ⟨f 0,hsub h₀⟩
    let p := (DefMap.const (T := T) (X := Plane) a).pair DefMap.var
    have hfin := hn.finite hc (p.map hv) (p.test hg)
    exact hn.noLoop ha (ho a) hfin f h (fun _ hx => hsub (hf hx).2)
  exact ⟨hnp,Returns.domain_reach hm hb hp hv hd hcross,
    fun _ hS => Returns.domain_hits hm hb hp hv hd hcross hS⟩

end DulacOmin.Index
