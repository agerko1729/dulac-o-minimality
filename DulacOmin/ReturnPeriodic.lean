module

public import DulacOmin.ReturnDefinable
public import Dulac.Dynamics.Circle

@[expose] public section

/-!
# Two points on one nonconstant periodic orbit

A singleton section detects a whole circuit. For the reverse implication
we use the fundamental period in Alex Gerko's
[`Dulac.Dynamics.Circle`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Dynamics/Circle.lean).
-/

noncomputable section
open Set Function AddSubgroup Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
namespace DulacOmin.Returns

def SameOrbit (X : Plane → Plane) (x y : Plane) : Prop :=
  ∃ C, IsPeriodicOrbit X C ∧ x ∈ C ∧ y ∈ C

variable {X : Plane → Plane} {x y : Plane}

theorem same_iff_mem (hX : LocallyLipschitz X) {C : Set Plane} (hC : IsPeriodicOrbit X C)
    (hx : x ∈ C) : SameOrbit X x y ↔ y ∈ C := by
  constructor
  · rintro ⟨D,hD,hx',hy⟩
    exact hD.eq_of_meet hC hX ⟨x,hx',hx⟩ ▸ hy
  exact fun hy => ⟨C,hC,hx,hy⟩

theorem orbit_iff_marked (hX : ContDiff ℝ 1 X) :
    SameOrbit X x y ↔ Marked X {x}ᶜ x x y := by
  constructor
  · rintro ⟨C,hC,hx,hy⟩
    have hn := fun z (hz : z ∈ C) => hC.ne_zero hX hz
    obtain ⟨γ,hd,hp,hv,rfl⟩ := hC
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    obtain ⟨T,hT,he⟩ := periods_eq_zmultiples hc hv hp
    have per : Periodic γ T := show T ∈ periods γ from he.symm ▸ mem_zmultiples T
    have hi := solution_injOn_period hX.locallyLipschitz hd hT he a
    let δ := fun s => γ (s+a)
    have hd' (s) : HasDerivAt δ (X (δ s)) s := solution_shift hd a s
    have hper : Periodic δ T := fun s => by
      change γ (s+T+a) = γ (s+a)
      rw [add_right_comm, per]
    have h₀ : δ 0 = γ a := by simp [δ]
    refine ⟨T,δ,⟨hT,fun s _ => hd' s,fun s _ => hn _ (mem_range_self _),?_⟩,
      h₀,hper.eq.trans h₀,?_⟩
    · intro s hs hs'
      have hsa : s + a ∈ Ico a (a + T) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
      have h := hi hsa (left_mem_Ico.mpr (lt_add_of_pos_right a hT)) hs'
      linarith [hs.1]
    obtain ⟨s,hs,he⟩ := hper.exists_mem_Ico₀ hT (b-a)
    exact ⟨s,Ico_subset_Icc_self hs,by simpa [δ] using he.symm⟩
  rintro ⟨t,γ,h,h₀,h₁,s,hs,rfl⟩
  have he := h₁.trans h₀.symm
  have hC := periodicOrbit_of_closed h.lt he h.deriv (h.regular _ (left_mem_Icc.mpr h.lt.le))
  refine ⟨γ '' Ico 0 t,hC,⟨0,left_mem_Ico.mpr h.lt,h₀⟩,?_⟩
  rcases hs.2.eq_or_lt with rfl | hl
  · exact ⟨0,left_mem_Ico.mpr h.lt,he.symm⟩
  exact ⟨s,⟨hs.1,hl⟩,rfl⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {T : Set Atom} {d : ℕ}

def periodicPairs (V : A × Plane → Plane) : Set (A × Ends) :=
  {w | SameOrbit (fun z => V (w.1,z)) w.2.1 w.2.2}

theorem periodic_definable (hm : SquarePassage T) (hbound : PlanarBound T)
    (hp : PolynomialFamily d V) (hv : DefMap T univ V) : Definable T (periodicPairs V) := by
  let U := fun w : (A × Plane) × Plane => V (w.1.1,w.2)
  let W := {w : (A × Plane) × Plane | w.2 = w.1.2}
  let p := DefMap.var (T := T) (X := (A × Plane) × Plane)
  have hU : DefMap T univ U := (p.fst.fst.pair p.snd).map hv
  have hW : Definable T W := plane_eq p.snd p.fst.snd
  have hpU : PolynomialFamily d U := fun w => hp w.1
  have h := marks_definable hm hbound hpU hU hW hW.compl
    (fun w => isPreconnected_singleton (x := w.2)) (fun _ => disjoint_compl_left)
  have he : periodicPairs V = {w | (((w.1,w.2.1),w.2.1,w.2.1),w.2.2) ∈ markedReturns U W Wᶜ} := by
    ext ⟨a,x,y⟩
    have ha : ContDiff ℝ 1 (fun z => V (a,z)) :=
      contDiff_iff_contDiffAt.mpr fun z => (hp.analytic a z (mem_univ _)).contDiffAt
    exact ⟨fun h => ⟨rfl,rfl,(orbit_iff_marked ha).mp h⟩,fun h => (orbit_iff_marked ha).mpr h.2.2⟩
  rw [he]
  let q := DefMap.var (T := T) (X := A × Ends)
  exact (((q.fst.pair q.snd.fst).pair (q.snd.fst.pair q.snd.fst)).pair q.snd.snd).test h

end DulacOmin.Returns
