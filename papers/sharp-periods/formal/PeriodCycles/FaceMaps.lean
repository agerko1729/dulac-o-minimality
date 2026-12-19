module

public import PeriodCycles.Integral
public import PeriodCycles.Maps
public import PeriodCycles.Finite

@[expose] public section

/-!
# The simplex graph from one realization graph

Composing a singular vertex simplex with the barycentric
map is affine even in independent simplex coordinates.
It does not increase the degrees of the realization tests.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Transport Transport.Flags Chains Volumes Boxes

namespace Charts

open scoped Classical

variable {a n m d v : ℕ} {D : Set (Face (Fin v))}

def entry (σ : pieces (core D) n) (x : RealSpace n) : RealSpace v :=
  ∑ i, bary x i • Flags.center (vertexList σ i)

theorem entry_poly (σ : pieces (core D) n) (j : Fin v) : Rep (fun x => entry σ x j) 1 := by
  have h := Rep.sum (fun i => Tests.scale (Polynomial.bary_rep i) (Flags.center (vertexList σ i) j))
  simpa [entry,mul_comm] using h

theorem blend_affine {V : Type} [Fintype V] (u : Fin (n+1) → Face V) (x : Delta n) :
    blend (affine (vertex ∘ u) x) = ∑ i, x.weights i • Flags.center (u i) := by
  ext j
  simp only [blend_apply,affine_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [vertex,mul_ite,ite_mul]

theorem entry_eq (σ : pieces (core D) n) (x : simplex n) :
    entry σ x.val = blend (σ.val (enter x)).val := by
  have he : (σ.val (enter x)).val = affine (vertex ∘ vertexList σ) (enter x) :=
    (DFunLike.congr_fun (vertexList_eq σ) (enter x)).symm
  rw [he,blend_affine]
  simp only [enter_weights,entry]

theorem entry_mem (σ : pieces (core D) n) : MapsTo (entry σ) (simplex n) (unionFaces D) := by
  intro x hx
  rw [entry_eq σ ⟨x,hx⟩]
  exact blend_maps D (core_subset D (σ.val (enter ⟨x,hx⟩)).property)

def sliceMap (p : RealSpace n → RealSpace v) (g : RealSpace (a+v) → RealSpace m) :
    RealSpace (a+n) → RealSpace m := fun z => g (Fin.append (initial z) (p (suffix z)))

@[simp] theorem slice_apply (p : RealSpace n → RealSpace v) (g : RealSpace (a+v) → RealSpace m)
    (t : RealSpace a) (x : RealSpace n) : Jet.slice (sliceMap p g) t x = g (Fin.append t (p x)) := by
  simp only [Jet.slice,sliceMap,initial_append,suffix_append]

theorem graph_slice {U : Set (RealSpace a)} {F : Set (RealSpace v)}
    {p : RealSpace n → RealSpace v} {g : RealSpace (a+v) → RealSpace m}
    (hp : ∀ i, Rep (fun x => p x i) 1) (hf : MapsTo p (simplex n) F)
    (hg : Signs (mapGraph (box U F) g) d) :
    Signs (mapGraph (box U (simplex n)) (sliceMap p g)) (n+1+d) := by
  let x : RealSpace (a+n+m) → RealSpace n := fun z => suffix (initial z)
  let t : RealSpace (a+n+m) → RealSpace a := fun z => initial (initial z)
  let y : RealSpace (a+n+m) → RealSpace m := suffix
  have hx : Copy x := (Copy.right a n).comp (Copy.left _ _)
  have ht : Copy t := (Copy.left a n).comp (Copy.left _ _)
  have hy : Copy y := Copy.right _ _
  have hh (i : Fin v) : Rep (fun z => p (x z) i) 1 := Polynomial.substitute (hx.poly le_rfl) (hp i)
  choose q hq he using hh
  have hr : PolyMap (p ∘ x) 1 := ⟨q,hq,fun z i => he i z⟩
  let f : RealSpace (a+n+m) → RealSpace (a+v+m) := fun z => Fin.append (Fin.append (t z) (p (x z))) (y z)
  have hmap : PolyMap f 1 := ((ht.poly le_rfl).append hr).append (hy.poly le_rfl)
  have hset : mapGraph (box U (simplex n)) (sliceMap p g) =
      x ⁻¹' simplex n ∩ f ⁻¹' mapGraph (box U F) g := by
    ext z
    simp only [mem_inter_iff,mem_preimage,f,mem_mapGraph,mem_box]
    change ((t z ∈ U ∧ x z ∈ simplex n) ∧ y z = _) ↔
      (x z ∈ simplex n ∧ (t z ∈ U ∧ p (x z) ∈ F) ∧ y z = _)
    exact ⟨fun h => ⟨h.1.2,⟨h.1.1,hf h.1.2⟩,h.2⟩,fun h => ⟨⟨h.2.1.1,h.1⟩,h.2.2⟩⟩
  rw [hset]
  simpa only [mul_one] using (Tests.pull (Polynomial.simplex_signs n) hx).inter (hg.pull hmap le_rfl)

end Charts

end SharpPeriods.Cycles
