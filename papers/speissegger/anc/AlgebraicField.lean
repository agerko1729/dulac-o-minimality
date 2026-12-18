module

public import OrdersTopology
public import AlgebraicQuestion
public import GlobalLayers

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Orders (Map pure)
open CycleQuestion (Data plane compactified lift homogeneous terms)
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k : ℕ}
  {a : A → Data k} {x y : A → Space} {p : A → Plane}

theorem hom_map {c : A → FamilyQuestion.Coeff k} (hc : Map pure c) (hx : Map pure x) :
    Map pure (fun w => homogeneous (c w) (x w)) := by
  let b := fun (i : Fin (k+1) × Fin (k+1)) (w : A) =>
    c w i * (x w).1.1^i.1.val * (x w).1.2^i.2.val * (x w).2^(k-(i.1.val+i.2.val))
  have hb (i) : Map pure (b i) := by
    have h : Map pure (fun w => c w i) := hc.apply (ContinuousLinearMap.proj i)
    exact ((h.mul (hx.fst.fst.pow i.1.val)).mul (hx.fst.snd.pow i.2.val)).mul (hx.snd.pow _)
  have h (s : Finset (Fin (k+1) × Fin (k+1))) : Map pure (fun w => ∑ i ∈ s, b i w) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Map.const (L := pure) (X := A) (0:ℝ)
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hb i).add ih
  exact h (terms k)

theorem lift_map (ha : Map pure a) (hx : Map pure x) : Map pure (fun w => lift (a w) (x w)) :=
  ((hom_map ha.fst hx).pair (hom_map ha.snd hx)).pair (Map.const 0)

theorem plane_map (k : ℕ) : Map pure (plane k) := by
  let q := Map.var (L := pure) (X := Data k × Plane)
  exact (lift_map q.fst (q.snd.pair (Map.const 1))).fst

theorem dot_map (hx : Map pure x) (hy : Map pure y) : Map pure (fun w => dot (x w) (y w)) :=
  ((hx.fst.fst.mul hy.fst.fst).add (hx.fst.snd.mul hy.fst.snd)).add (hx.snd.mul hy.snd)

theorem smul_map {r : A → ℝ} (hr : Map pure r) (hx : Map pure x) : Map pure (fun w => r w • x w) :=
  ((hr.mul hx.fst.fst).pair (hr.mul hx.fst.snd)).pair (hr.mul hx.snd)

theorem compact_map (ha : Map pure a) (hx : Map pure x) : Map pure (fun w => compactified k (a w,x w)) := by
  have h := lift_map ha hx
  exact h.sub (smul_map (dot_map hx h) hx)

theorem reflect_map (n : Space) (hx : Map pure x) : Map pure (fun w => Sphere.reflect n (x w)) :=
  hx.sub (smul_map ((Map.const 2).mul (dot_map (Map.const n) hx)) (Map.const n))

theorem size_map (hp : Map pure p) : Map pure (fun w => Sphere.size (p w)) :=
  ((Map.const 1).add (hp.fst.mul hp.fst)).add (hp.snd.mul hp.snd)

theorem paint_map [FiniteDimensional ℝ A] (n : Space) (hp : Map pure p) : Map pure (fun w => Sphere.paint n (p w)) := by
  let h := size_map hp
  let q := Map.const (L := pure) (X := A) (2:ℝ)
  exact reflect_map n ((((q.mul hp.fst).div h).pair ((q.mul hp.snd).div h)).pair ((Map.const 1).sub (q.div h)))

theorem chart_map (n : Space) (k : ℕ) : Map pure (SphereCycles.single n (compactified k)) := by
  let q := Map.var (L := pure) (X := Data k × Plane)
  let p := q.snd
  let h := reflect_map n (compact_map q.fst (paint_map n p))
  let r := (size_map p).div (Map.const 2)
  exact (r.mul (h.fst.fst.add (p.fst.mul h.snd))).pair (r.mul (h.fst.snd.add (p.snd.mul h.snd)))

end Speissegger.AlgebraicSections
