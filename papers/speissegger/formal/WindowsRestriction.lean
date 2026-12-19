module
public import WindowsQuestion
public import Speissegger.InitialValue.Unique
public import DulacOmin.EndpointsWindow
public import DulacOmin.Source

/-!
# Defining restricted passages by the original endpoint relation

A solution stays in a prescribed subset when all the endpoints reachable
at intermediate abscissas lie in that subset. The forward implication
uses uniqueness in the original domain. The resulting test quantifies
over points, with the parameter held fixed.
-/

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.Windows
open Question FamilyQuestion InitialValue

theorem reaches_mono {E D : Set Plane} {f : Plane → ℝ} {x y : Plane}
    (he : E ⊆ D) (h : Reaches E f x y) : Reaches D f x y := by
  obtain ⟨u,hx,hy,hu⟩ := h
  exact ⟨u,hx,hy,fun t ht => ⟨he (hu t ht).1, (hu t ht).2⟩⟩

theorem reaches_restrict {E D : Set Plane} {f : Plane → ℝ} {x y : Plane}
    (he : E ⊆ D) (ho : IsOpen D) (hf : ContDiffOn ℝ 1 f D) :
    Reaches E f x y ↔ Reaches D f x y ∧
      ∀ z : Plane, z.1 ∈ uIcc x.1 y.1 → Reaches D f x z → z ∈ E := by
  constructor
  · intro h
    refine ⟨reaches_mono he h,?_⟩
    intro z hz hk
    obtain ⟨r,hr,_⟩ := h.between hz
    exact (reaches_mono he hr).unique hk ho hf rfl ▸ hr.symm.start
  · rintro ⟨⟨u,hx,hy,hu⟩,h⟩
    refine ⟨u,hx,hy,fun t ht => ⟨h (t,u t) ht ?_,(hu t ht).2⟩⟩
    exact ⟨u,hx,rfl,fun s hs => hu s (uIcc_subset_uIcc_left ht hs)⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {D E : Set (A × Plane)} {f : A × Plane → ℝ}

theorem endpoints_restrict (hr : Regular D f) (he : E ⊆ D)
    (hd : Definable sourceAtoms (endpoints D f)) (hE : Definable sourceAtoms E) :
    Definable sourceAtoms (endpoints E f) := by
  let Q := A × Plane × Plane
  let p := DefMap.var (T := sourceAtoms) (X := Q × Plane)
  let a := p.fst.fst
  let x := p.fst.snd.fst
  let y := p.fst.snd.snd
  let z := p.snd
  have ht : Definable sourceAtoms
      {w : Q × Plane | w.2.1 ∈ uIcc w.1.2.1.1 w.1.2.2.1} := by
    simp_rw [mem_uIcc]
    exact ((Transport.le_definable x.fst z.fst).inter (Transport.le_definable z.fst y.fst)).union
      ((Transport.le_definable y.fst z.fst).inter (Transport.le_definable z.fst x.fst))
  have hv : Definable sourceAtoms {w : Q × Plane | w.2.1 ∈ uIcc w.1.2.1.1 w.1.2.2.1 →
      (w.1.1,w.1.2.1,w.2) ∈ endpoints D f → (w.1.1,w.2) ∈ E} :=
    ht.imp (((a.pair (x.pair z)).test hd).imp ((a.pair z).test hE))
  have hi : endpoints E f = endpoints D f ∩
      {w | ∀ v : Plane, v.1 ∈ uIcc w.2.1.1 w.2.2.1 →
        (w.1,w.2.1,v) ∈ endpoints D f → (w.1,v) ∈ E} := by
    refine Set.ext fun ⟨b,u,v⟩ => ?_
    exact reaches_restrict (E := fibre E b) (fun _ h => he h) (hr b).1 (hr b).2
  rw [hi]
  exact hd.inter hv.every

end Speissegger.Windows
