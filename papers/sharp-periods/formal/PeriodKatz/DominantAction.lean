module

public import PeriodGeometry.ValuativePeriod
public import PeriodKatz.NilChart

@[expose] public section

/-!
# Dominance on a nonsingular model

At every good point the image of every neighborhood
must have nonempty interior. The projective windows
have this property. It persists under open restriction
and ensures injection of rational function fields.
-/

noncomputable section

set_option autoImplicit false

open Set Filter MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice SharpPeriods.AlgebraicChart
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine

variable {n a j : ℕ} (A : Affine n a) (m : Fin j → Fraction (n+a))

def Dominant : Prop := ∀ x ∈ A.good, ∀ U ∈ 𝓝 x, (interior (point m '' (U ∩ A.good))).Nonempty

variable {A m}

theorem Dominant.cut (h : A.Dominant m) {S : Set (Space (n+a))} (ho : IsOpen S) :
    (A.cut S ho).Dominant m := by
  intro x hx U hu
  obtain ⟨hy,hz⟩ := cut_good.mp hx
  apply (h x hy (U ∩ S) (inter_mem hu (ho.mem_nhds hz))).mono
  refine interior_mono (image_mono ?_)
  exact fun _ ht => ⟨ht.1.1,cut_good.mpr ⟨ht.2,ht.1.2⟩⟩

end SharpPeriods.AlgebraicChart.Affine

namespace SharpPeriods.Alteration.Projective.Window

variable {n : ℕ} {P : CPoly n} (W : Window P)

theorem dominates : W.V.Dominant W.map := by
  intro x hx U hu
  have h : ∀ᶠ z in 𝓝 x, ∀ i, W.V.u z i ≠ 0 :=
    eventually_all.mpr fun i => (W.V.u_continuous i).continuousAt.eventually_ne (hx.2 i)
  have hg : (interior (W.y '' (U ∩ W.V.good))).Nonempty := by
    apply (W.B.A.dom _ hx.1 _ (inter_mem hu h)).mono
    refine interior_mono (image_mono ?_)
    exact fun _ ht => ⟨ht.1.1,ht.2,ht.1.2⟩
  obtain ⟨z,hz⟩ := hg
  obtain ⟨w,hw,he⟩ := interior_subset hz
  have hn := ((W.good_iff hw.2.1).mp hw.2).1
  rw [he] at hn
  apply (full W.i z hn _ (isOpen_interior.mem_nhds hz)).mono
  refine interior_mono ?_
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨x,hx,rfl⟩ := interior_subset ht
  exact ⟨x,hx,W.target_eq x⟩

end SharpPeriods.Alteration.Projective.Window

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a j : ℕ} {A : Affine n a} (D : A.Disc)

theorem generic_exists {p : Space n → Prop} (h : ∀ᶠ z in D.generic, p z) : ∃ z, p z := by
  obtain ⟨t,ht,h⟩ := h
  by_contra! he
  apply nonZeroDivisors.ne_zero ht
  apply Subtype.ext
  apply Subtype.ext
  change D.includeLocal t = 0
  rw [← D.val_germ]
  exact Germ.coe_eq.mpr (h.mono fun z hz => not_ne_iff.mp (mt hz (he z)))

theorem generic_regular : ∀ᶠ z in D.generic, z ∈ regularDisc n D.s 32 := by
  filter_upwards [large_near.filter_mono (D.near_le _),eventually_all.mpr D.generic_coord] with z hz ht
  exact ⟨hz,fun i _ => ht i⟩

theorem coordinate_lift {z : Space n} (hz : z ∈ polydisc n 32) : D.coordinate (D.lift z) = z := by
  funext i
  rw [coordinate,D.coord hz,Equiv.apply_symm_apply,add_sub_cancel_left,mul_div_cancel_left₀ _ D.scale_ne]

theorem generic_patch {p : Space (n+a) → Prop} (h : ∀ᶠ z in D.generic, p (D.lift z)) :
    ∃ x ∈ A.good, ∀ᶠ y in 𝓝 x, y ∈ A.good → p y := by
  have hh : ∀ᶠ z in D.generic, D.lift z ∈ D.inner :=
    (D.generic_lift.mono_right nhdsWithin_le_nhds).eventually (D.inner_open.mem_nhds D.center_inner)
  obtain ⟨z,hz,hu,hp⟩ := D.generic_exists (D.generic_regular.and (hh.and (D.near_open h)))
  refine ⟨D.lift z,D.into_good hz,?_⟩
  have ht : Tendsto D.coordinate (𝓝 (D.lift z)) (𝓝 z) := by
    simpa only [D.coordinate_lift hz.1] using D.continuous_coordinate.tendsto (D.lift z)
  filter_upwards [ht.eventually hp,D.inner_open.mem_nhds hu] with y hy hs hv
  rwa [D.lift_coordinate hv.1 hs] at hy

theorem mer_poly (p : CPoly (n+a)) : D.Mer (D.mapRing (D.pol p)) (fun z => eval (D.lift z) p) :=
  (D.mer_map _).trans (D.generic_of_eval (D.eval_poly p))

variable (m : Fin j → Fraction (n+a)) (h : ∀ x ∈ A.good, ∀ i, (m i).regular x)

def valuesField := fun i => D.rat (m i)

def baseField := eval₂Hom D.embed (D.valuesField m)

include h in
theorem mer_values (k : Fin j) : D.Mer (D.valuesField m k) (fun z => point m (D.lift z) k) := by
  have hg := D.mer_poly (m k).den
  have hn : D.mapRing (D.pol (m k).den) ≠ 0 := by
    intro he
    obtain ⟨z,hz,h₀⟩ := D.generic_exists (D.generic_regular.and (hg.observe Mer.zero he))
    exact h _ (D.into_good hz) k h₀
  exact (D.mer_poly (m k).num).div hg hn

include h in
theorem mer_base (p : CPoly j) : D.Mer (D.baseField m p) (fun z => eval (point m (D.lift z)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [baseField] using D.mer_embed c
  | add p q hp hq =>
    rw [map_add]
    exact (hp.add hq).congr (Eventually.of_forall fun z => (map_add _ _ _).symm)
  | mul_X p i hp =>
    rw [map_mul,show D.baseField m (X i) = D.valuesField m i from eval₂_X ..]
    refine (hp.mul (D.mer_values m h i)).congr ?_
    exact Eventually.of_forall fun z => by simp

include h in
theorem injective_base (hd : A.Dominant m) : Function.Injective (D.baseField m) := by
  intro p q he
  by_contra hn
  have hz := (D.mer_base m h (p-q)).observe Mer.zero (by rw [map_sub,he,sub_self])
  obtain ⟨x,hx,h'⟩ := D.generic_patch (p := fun y => eval (point m y) (p-q) = 0) hz
  obtain ⟨z,hz⟩ := hd x hx _ h'
  apply Alteration.nonzero_poly (sub_ne_zero.mpr hn) z
  filter_upwards [isOpen_interior.mem_nhds hz] with y hy
  obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := interior_subset hy
  exact hx hx'

end SharpPeriods.AlgebraicChart.Affine.Disc

end

/-!
## Pullback to a locally dominant rational chart

A local model need only map its good points to
the principal open and have locally dominant
image there. The derivative of its rational map
agrees meromorphically with the actual transverse
coefficient of the model.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice SharpPeriods.AlgebraicChart SharpPeriods.Horizontal.Principal
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a j r : ℕ} {A : Affine n a} (D : A.Disc) (m : Fin j → Fraction (n+a))
  (h : ∀ x ∈ A.good, ∀ i, (m i).regular x) (hd : A.Dominant m)

def embedding : FunctionField j →+* D.Field := IsFractionRing.lift (D.injective_base m h hd)

theorem embed_poly (p : CPoly j) :
    D.embedding m h hd (algebraMap (CPoly j) (FunctionField j) p) = D.baseField m p :=
  IsFractionRing.lift_algebraMap _ p

theorem diff_base (i : Fin n) (p : CPoly j) :
    D.calculus.diff i (D.baseField m p) =
      ∑ t, D.calculus.diff i (D.valuesField m t) * D.baseField m (pderiv t p) := by
  let E : RingDerivative D.Field := ⟨D.calculus.diff i,D.calculus.product i⟩
  have hc (z) : E.op (D.baseField m (C z)) = 0 := by
    rw [show D.baseField m (C z) = D.embed z from eval₂_C ..]
    change D.calculus.diff i (algebraMap _ _ (D.num z)) = 0
    rw [← D.calculus.base_eq D.regular_ring,show D.calculus.base _ _ _ = _ from D.δ_num i z,map_zero]
  have hx (k) : D.baseField m (X k) = D.valuesField m k := eval₂_X ..
  change E.op _ = _
  rw [E.chain _ hc]
  exact Finset.sum_congr rfl fun t _ => by rw [hx,mul_comm]

theorem embedding_chain (i : Fin n) (u : FunctionField j) :
    D.calculus.diff i (D.embedding m h hd u) =
      ∑ t, D.calculus.diff i (D.valuesField m t) * D.embedding m h hd (ordinary.diff t u) := by
  let f := D.embedding m h hd
  let H := fun y : FunctionField j => ∑ t, D.calculus.diff i (D.valuesField m t) * f (ordinary.diff t y)
  let E := fun y : FunctionField j => D.calculus.diff i (f y)
  let g := algebraMap (CPoly j) (FunctionField j)
  have hl (x y) : H (x*y) = H x * f y + f x * H y := by
    simp only [H,ordinary.product,f.map_add,map_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ht (p) : E (g p) = H (g p) := by simp only [E,H,f,g,ordinary_map,embed_poly,diff_base]
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (nonZeroDivisors (CPoly j)) u
  change E u = H u
  have hi : f (g b) ≠ 0 := (map_ne_zero f).mpr (IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero b.property))
  have hh := ht a
  rw [← he,hl] at hh
  change D.calculus.diff i (f (u*g b)) = _ at hh
  rw [map_mul,D.calculus.product,show D.calculus.diff i (f (g b)) = H (g b) from ht b] at hh
  exact mul_right_cancel₀ hi (add_right_cancel hh)

variable (P : CPoly j) (C : Ordinary.Numerators j r)

def pulled : D.Actions r := fun i a b =>
  ∑ k, D.calculus.diff i (D.valuesField m k) * (D.baseField m (C k a b) / D.baseField m P)

def projection : D.Projection P C where
  π := D.valuesField m
  up := D.embedding m h hd
  action := D.pulled m P C
  pulls :=
    { speed := fun i t => D.calculus.diff i (D.valuesField m t)
      derivative := D.embedding_chain m h hd
      coefficients i a b := by simp only [pulled,rationalMatrix,map_div₀,embed_poly] }
  speed _ _ := rfl

end SharpPeriods.AlgebraicChart.Affine.Disc

namespace SharpPeriods.AlgebraicChart.Affine.Model

open Disc

variable {n a j r l : ℕ} {A : Affine n a} {B : Ordinary j r} (M : A.Model B l)
  {P : CPoly j} {C : Ordinary.Numerators j r}

theorem mer_pulled (hp : P ≠ 0) (h : B.OnPrincipal P C)
    (hg : MapsTo (point M.map) A.good {x | eval x P ≠ 0}) (hd : A.Dominant M.map)
    (D : A.Disc) (k : Fin D.s) :
    D.MerRows (D.pulled M.map P C (D.order.symm (D.idx k))) ((M.chart D).system.left (D.idx k)) := by
  let i := D.idx k
  have hi : i.val < D.s := k.isLt
  let f := M.map
  have hn : D.baseField f P ≠ 0 := (map_ne_zero_iff _ (D.injective_base f M.map_regular hd)).mpr hp
  intro a b
  have hh (t : Fin j) := (D.mer_derivative i hi (D.mer_values f M.map_regular t)).mul
    ((D.mer_base f M.map_regular (C t a b)).div (D.mer_base f M.map_regular P) hn)
  refine (Mer.sum Finset.univ (fun t _ => hh t)).congr ?_
  filter_upwards [D.generic_regular] with z hz
  have ht := h.eqn _ (hg (D.into_good hz))
  change (∑ t, transverse i (fun w => point f (D.lift w) t) z *
    (eval (point f (D.lift z)) (C t a b) / eval (point f (D.lift z)) P)) =
      (M.chart D).system.left i z a b
  simp only [Ordinary.Chart.system,Ordinary.Chart.coeff,chart,combine_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [ht t a b]
  congr 1
  have he : DifferentiableAt ℂ (fun w => point M.map (D.lift w) t) z :=
    (((M.map t).analytic (M.map_regular _ (D.into_good hz) t)).comp (D.selector.analytic _ hz.1)).differentiableAt
  rw [mixed_direction he,multiplier,ite_eq_left hi]
  rfl

end SharpPeriods.AlgebraicChart.Affine.Model