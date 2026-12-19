module

public import PeriodCyclic.Description
public import PeriodSphere.Lift

@[expose] public section

/-!
# Tameness of the lifted sphere chain
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A continuous lift of the entire real unit sphere
-/

section Lift

open SharpLN.LN Boxes Cycles Volumes MvPolynomial

variable {k n d : ℕ}

def root (a : ℕ) (x : ℝ) := x^((a : ℝ)⁻¹)

theorem root_pos (a : ℕ) {x : ℝ} (hx : 0 < x) : 0 < root a x := Real.rpow_pos_of_pos hx _

theorem root_continuous (a : ℕ) : Continuous (root a) := Real.continuous_rpow_const (by positivity)

theorem root_pow {a : ℕ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) : root a x ^ a = x := by
  rw [root,← Real.rpow_mul_natCast hx.le,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ha.ne'),Real.rpow_one]

theorem root_half {a : ℕ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) : root (2*a) x ^ a = Real.sqrt x := by
  rw [root,← Real.rpow_mul_natCast hx.le,Real.sqrt_eq_rpow]
  congr 1
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev,mul_right_comm,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ha.ne'),one_mul,one_div]

def square (y : RealSpace (n+1)) := fun i => y i ^ 2

theorem square_mem {y : RealSpace (n+1)} (hy : y ∈ Sphere.sphere n) : square y ∈ weights (n+1) :=
  ⟨fun _ => sq_nonneg _,hy⟩

def head (a : ℝ) (y : RealSpace (n+1)) : Point n := embed (Fin.cons a y)

@[simp] theorem head_zero (a : ℝ) (y : RealSpace (n+1)) : head a y 0 = a := rfl

@[simp] theorem head_succ (a : ℝ) (y : RealSpace (n+1)) (i : Fin (n+1)) : head a y i.succ = y i := rfl

theorem head_squares (a : ℝ) (y : RealSpace (n+1)) : squares (head a y) = embed (square y) := by
  funext i
  simp only [squares,head_succ,embed,square,Complex.ofReal_pow]

namespace Data

variable (S : Data k n d) (t : RealSpace k)

def base (y : RealSpace (n+1)) := plug t (square y) S.den

def place (y : RealSpace (n+1)) := head (root (2*pole n d) (S.base t y)) y

theorem base_pos (ht : t ∈ S.good) {y : RealSpace (n+1)} (hy : y ∈ Sphere.sphere n) : 0 < S.base t y := by
  have he := bary_tail (square_mem hy)
  have hx := (bary_mem (Fin.tail (square y))).mp (he.symm ▸ square_mem hy)
  simpa only [base,he] using ht.2 _ hx

theorem place_ne (ht : t ∈ S.good) {y : RealSpace (n+1)} (hy : y ∈ Sphere.sphere n) : S.place t y ≠ 0 :=
  fun h => Complex.ofReal_ne_zero.mpr (root_pos _ (S.base_pos t ht hy)).ne' (congrFun h 0)

theorem place_mem (ht : t ∈ S.good) {y : RealSpace (n+1)} (hy : y ∈ Sphere.sphere n) :
    S.place t y ∈ (S.fiber t).cone := by
  change (S.fiber t).eqn (S.place t y) = 0
  rw [place,Fiber.eqn,head_squares,head_zero,← Complex.ofReal_pow,
    root_pow (Nat.mul_pos (by decide) (pole_pos n d)) (S.base_pos t ht hy),sub_eq_zero]
  exact complex_plug _ _ _

theorem place_continuous {Y : Type*} [TopologicalSpace Y] {t : Y → RealSpace k}
    {y : Y → RealSpace (n+1)} (ht : Continuous t) (hy : Continuous y) :
    Continuous (fun z => S.place (t z) (y z)) := by
  have hc := plug_continuous ht (continuous_pi fun i => ((continuous_apply i).comp hy).pow 2) S.den
  exact (Sphere.extendReal_continuous _).comp (((root_continuous _).comp hc).finCons hy)

def lift : Sphere.Lift S.bundle S.good (Sphere.sphere n) where
  map := ⟨fun z => project (S.place z.1.val z.2.val),by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (smooth_project (S.place_ne _ z.1.property z.2.property)).continuousAt.comp
      (f := fun z : ↥S.good × ↥(Sphere.sphere n) => S.place z.1.val z.2.val)
      (S.place_continuous (continuous_subtype_val.comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd)).continuousAt⟩
  mem t y := (S.fiber _).project_mem (S.place_mem _ t.property y.property) (S.place_ne _ t.property y.property)

end Data

end Lift

/-!
## The signed orthant simplices in each projective fiber
-/

section Orthant

open SharpLN.LN Boxes Cycles Volumes MvPolynomial
open Cycles.Chains

variable {k n d : ℕ}

def sky (s : Sphere.Orthant n) (x : RealSpace n) := Sphere.orthant s (bary x)

theorem square_sky (s : Sphere.Orthant n) {x : RealSpace n} (hx : x ∈ simplex n) : square (sky s x) = bary x :=
  funext fun i => Sphere.orthant_sq s _ (((bary_mem x).mpr hx).1 i)

theorem sky_mem (s : Sphere.Orthant n) {x : RealSpace n} (hx : x ∈ simplex n) : sky s x ∈ Sphere.sphere n := by
  change ∑ i, square (sky s x) i = 1
  rw [square_sky s hx]
  exact ((bary_mem x).mpr hx).2

namespace Data

variable (S : Data k n d) (t : S.good) (s : Sphere.Orthant n)

def path (x : RealSpace n) := S.place t.val (sky s x)

theorem path_mem {x : RealSpace n} (hx : x ∈ simplex n) : S.path t s x ∈ (S.fiber t.val).cone :=
  S.place_mem _ t.property (sky_mem s hx)

theorem path_ne {x : RealSpace n} (hx : x ∈ simplex n) : S.path t s x ≠ 0 :=
  S.place_ne _ t.property (sky_mem s hx)

theorem path_squares {x : RealSpace n} (hx : x ∈ simplex n) : squares (S.path t s x) = embed (bary x) := by
  rw [path,place,head_squares,square_sky s hx]

theorem path_height {x : RealSpace n} (hx : x ∈ simplex n) :
    S.path t s x 0 ^ pole n d = (Real.sqrt (plug t.val (bary x) S.den) : ℂ) := by
  rw [path,place,head_zero,← Complex.ofReal_pow,base,square_sky s hx,
    root_half (pole_pos n d) (t.property.2 x hx)]

def orthant : Simp (S.bundle.space t.val) n := (S.lift.mapAt t).comp (Sphere.chart s)

theorem entered (x : simplex n) :
    ((frame n).fiber S.bundle t.val).comp (S.orthant t s) (enter x) = project (S.path t s x.val) := by
  have he : coordinates n (enter x) = bary x.val := funext (enter_weights x)
  change project (S.place t.val (Sphere.orthant s (coordinates n (enter x)))) = _
  rw [he]; rfl

theorem sampled {x : RealSpace n} (hx : x ∈ simplex n) :
    sample (((frame n).fiber S.bundle t.val).comp (S.orthant t s)) x = project (S.path t s x) := by
  rw [sample,asDelta_mem hx,entered]

/-- The positive branch of the real cone over each orthant. -/
def conditions (x : RealSpace n) (u : RealSpace (n+2)) :=
  (∀ i : Fin (n+1), u i.succ = sky s x i) ∧ 0 ≤ u 0 ∧ (S.fiber t.val).eqn (embed u) = 0

theorem conditions_iff {x : RealSpace n} (hx : x ∈ simplex n) (u : RealSpace (n+2)) :
    S.conditions t s x u ↔ embed u = S.path t s x := by
  have hp := S.base_pos _ t.property (sky_mem s hx)
  constructor
  · rintro ⟨he,hz,hv⟩
    have hu : embed u = head (u 0) (sky s x) := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact congrArg Complex.ofReal (he i)
    rw [hu,Fiber.eqn,head_squares,head_zero,sub_eq_zero,← Complex.ofReal_pow,fiber,complex_plug,
      Complex.ofReal_inj] at hv
    have hm := Nat.mul_pos (show 0 < 2 by decide) (pole_pos n d)
    have ha := (pow_left_inj₀ hz (root_pos _ hp).le hm.ne').mp (hv.symm.trans (root_pow hm hp).symm)
    rw [hu,ha]; rfl
  · intro he
    refine ⟨fun i => Complex.ofReal_injective (congrFun he i.succ),?_,he.symm ▸ S.path_mem t s hx⟩
    rw [show u 0 = root _ _ from Complex.ofReal_injective (congrFun he 0)]
    exact (root_pos _ hp).le

end Data

end Orthant

/-!
## Tameness of the lifted sphere chain
-/

section Tame

open SharpLN.LN Boxes Cycles Volumes Stokes.Description
open Cycles.Chains
open Converse (Scalar)
open scoped Classical

namespace Data

variable {k n m d : ℕ} (S : Data k n d) (t : S.good) (s : Sphere.Orthant n)

theorem test {x : RealSpace m → RealSpace n} {u : RealSpace m → RealSpace (n+2)}
    (hx : Tuple x) (hu : Tuple u) : Described (fun z => S.conditions t s (x z) (u z)) := by
  have hy (i : Fin (n+1)) : Scalar (fun z => sky s (x z) i) :=
    (Scalar.const _).mul (Scalar.poly (Converse.bary_poly hx i)).sqrt
  have he : ∀ i, CP (fun z => embed (u z) i) := fun i => (CP.real (hu i))
  have ht : Tuple (fun _ : RealSpace m => t.val) := fun _ => Poly.const _
  exact (Described.all fun i => hy i (Copy.refl _) (hu i.succ)).both
    (((Poly.const 0).le (hu 0)).both ((CP.equation ht he S).eqv (CP.const 0)))

theorem path_graph {x : RealSpace m → RealSpace n} {y : RealSpace m → Ambient n} (hx : Copy x) (hy : Copy y) :
    Described (fun z => x z ∈ simplex n ∧ y z = project (S.path t s (x z))) := by
  have hv : Described (fun z => ∃ u : RealSpace (n+2), S.conditions t s (x z) u ∧ y z = project (embed u)) :=
    Described.ex fun hz hu => (S.test t s (Tuple.copy (hx.comp hz)) hu).both
      (CP.projected_eq (fun i => CP.real (hu i)) (Tuple.copy (hy.comp hz)))
  refine ((Converse.simplex_described (Tuple.copy hx)).both hv).of_iff fun z => and_congr_right fun hm => ?_
  simp only [S.conditions_iff t s hm]
  exact ⟨fun ⟨u,he,h⟩ => he ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem tame_orthant : S.orthant t s ∈ tame ((frame n).fiber S.bundle t.val) n := by
  have h := S.path_graph t s (Copy.left n (ambient n)) (Copy.right n (ambient n))
  exact h.of_iff fun z => and_congr_right fun hx => by rw [S.sampled t s hx]

def cycle := mapping (S.lift.mapAt t) n (Sphere.chain n)

theorem cycle_eq : S.cycle t = ∑ s, (Sphere.orientation s : ℂ) • atom (S.orthant t s) := by
  simp only [cycle,Sphere.chain,map_sum,map_smul,mapping_atom,orthant]

theorem tame_cycle : S.cycle t ∈ supports (tame ((frame n).fiber S.bundle t.val) n) := by
  rw [cycle_eq]
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (supported_atom (S.tame_orthant t s))

end Data

end Tame

end
end SharpPeriods.Cyclic
