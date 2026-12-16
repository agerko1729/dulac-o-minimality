module

public import DulacOmin.FamiliesLocal
public import DulacOmin.Pieces
public import DulacOmin.EndpointsShorten

@[expose] public section

/-!
# Coefficient changes and continuous extensions of transition graphs

The coefficients may vary by a definable map that is continuous
only at the reference parameter. For an injectively parametrized
outlet the first-hit relation gives a unique function on its natural
domain. Taking closures with the parameter fixed recovers continuous
extensions even in the absence of joint continuity.
-/

noncomputable section
open Set Function Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge
namespace DulacOmin

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom}

namespace Cone

/-- The pulled back field need not be jointly analytic in the parameters. -/
theorem local_coefficients (h : SquarePassage T) {d : ℕ} {c : A → Connector.Data d}
    {a : A} {o : Plane} (hc : DefMap T univ c) (ht : ContinuousAt c a)
    (hsp : SimpleReal (fderiv ℝ (Connector.system (c a)) o)) :
    LocalPassage T (fun w => Connector.system (c w.1) w.2) a o := by
  let V := fun w : A × Plane => Connector.system (c w.1) w.2
  have hp : PolynomialFamily d V := fun b => ⟨c b,rfl⟩
  have hv : DefMap T univ V := ((DefMap.var.fst.map hc).pair DefMap.var.snd).map
    (coefficientField_definable d)
  have ha := analytic_coefficientField d
  have hs : SimpleReal (jac (coefficientField d) (c a,o)) := by
    rw [jac_eq (ha _ (mem_univ _))]
    exact hsp
  obtain ⟨e,B,U,hB,hBo,_,hU,hUo,hUd,hgap⟩ := frame_neighborhood (T := T) ha hs
  obtain ⟨Λ,hm,ho,hd,hsub⟩ := neighborhood (T := T) (ht (hBo.mem_nhds hB))
  refine local_family_of_gap h hp hv e hm ho hd hU hUo hUd ?_
  intro b x hx
  exact gap_of_subset (analytic_frame ha e) hgap (c b) x ⟨hsub hx.1,hx.2⟩

variable {V : A × Plane → Plane} {H : Set (A × Plane)}
  {D E : Set (A × ℝ)} {s t : A × ℝ → Plane}

/-- An initial point can already be on the outlet. The required hit
is the first one after a strictly positive time. -/
theorem sectionHits_graph (ha : ∀ a, AnalyticOnNhd ℝ (fun y => V (a,y)) (fibre H a))
    (ht : ∀ a, InjOn (fun x => t (a,x)) (sliceAt E a))
    (hd : Definable T (sectionHits V H D E s t)) :
    ∃ (I : Set (A × ℝ)) (f : A × ℝ → ℝ), DefMap T I f ∧
      ∀ a u v, (a,u,v) ∈ sectionHits V H D E s t ↔ (a,u) ∈ I ∧ f (a,u) = v := by
  classical
  let S := sectionHits V H D E s t
  let I := {w : A × ℝ | ∃ v, (w.1,w.2,v) ∈ S}
  have he (w : A × ℝ) : ∃ v : ℝ, w ∈ I → (w.1,w.2,v) ∈ S := by
    by_cases h : w ∈ I
    · obtain ⟨v,hv⟩ := h
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using he
  have hh (a u v) : (a,u,v) ∈ S ↔ (a,u) ∈ I ∧ f (a,u) = v := by
    constructor
    · intro hv
      have hi : (a,u) ∈ I := ⟨v,hv⟩
      have hu := hf _ hi
      have hA : AnalyticOnNhd ℝ (fun y => V (a,y)) (regular (fun y => V (a,y)) (fibre H a)) :=
        fun _ h => ha _ _ h.1
      exact ⟨hi,ht a hu.1.2 hv.1.2 (Transport.firstHit_unique hA hu.2 hv.2)⟩
    rintro ⟨hi,rfl⟩
    exact hf _ hi
  refine ⟨I,f,?_,hh⟩
  have he : graphOn I f = {w : (A × ℝ) × ℝ | (w.1.1,w.1.2,w.2) ∈ S} := by
    ext ⟨⟨a,u⟩,v⟩
    exact (hh a u v).symm
  let w := DefMap.var (T := T) (X := (A × ℝ) × ℝ)
  rw [DefMap,he]
  exact (w.fst.fst.pair (w.fst.snd.pair w.snd)).test hd

end Cone

private theorem graph_limit {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {S : Set X} {f : X → Y} {x : X} {y : Y} (hx : x ∈ closure S)
    (hf : ContinuousWithinAt f S x) :
    (x,y) ∈ closure (graphOn S f) ↔ f x = y := by
  constructor
  · intro h
    obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp h
    have he : Tendsto (fun n => (u n).1) atTop (𝓝[S] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl.fst_nhds,.of_forall (fun n => (hu n).1)⟩
    have he' : (fun n => f (u n).1) = fun n => (u n).2 := funext fun n => (hu n).2
    have hy : Tendsto (fun n => f (u n).1) atTop (𝓝 (f x)) := hf.tendsto.comp he
    rw [he'] at hy
    exact tendsto_nhds_unique hy hl.snd_nhds
  rintro rfl
  exact (continuousWithinAt_id.prodMk hf).mem_closure hx (fun _ hz => ⟨hz,rfl⟩)

/-- Only limits in a fixed parameter slice are required. All values
of the map outside the original domain can be freely prescribed if
they satisfy this pointwise continuity condition. -/
theorem DefMap.fibre_extension {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {D E : Set (A × X)} {f : A × X → Y} (hd : DefMap T D f) (he : Definable T E)
    (hs : ∀ a, sliceAt E a ⊆ closure (sliceAt D a))
    (hc : ∀ a x, x ∈ sliceAt E a → ContinuousWithinAt (fun z => f (a,z)) (sliceAt D a) x) :
    DefMap T E f := by
  let S := {w : A × X × Y | ((w.1,w.2.1),w.2.2) ∈ graphOn D f}
  let w := DefMap.var (T := T) (X := A × X × Y)
  have hS : Definable T S := ((w.fst.pair w.snd.fst).pair w.snd.snd).test hd
  have heq : graphOn E f = {p | p.1 ∈ E} ∩
      {p : (A × X) × Y | (p.1.2,p.2) ∈ closure (sliceAt S p.1.1)} := by
    ext ⟨⟨a,x⟩,y⟩
    exact and_congr_right (fun hx => (graph_limit (y := y) (hs a hx) (hc a x hx)).symm)
  let p := DefMap.var (T := T) (X := (A × X) × Y)
  rw [DefMap,heq]
  exact (p.fst.test he).inter ((p.fst.fst.pair (p.fst.snd.pair p.snd)).test hS.slice_closure)

end DulacOmin
