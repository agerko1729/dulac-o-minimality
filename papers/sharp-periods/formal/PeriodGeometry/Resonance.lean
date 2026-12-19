module

public import PeriodGeometry.Covariant

@[expose] public section

/-!
# Resonance bounds for a logarithmic differential lattice

Two products of distinct sets of linear factors have
trivial common kernel modulo any stable submodule.
Twisting by a power of the uniformizer translates the
roots. Large integral translations are disjoint.
-/

noncomputable section

set_option autoImplicit false

open Set

namespace SharpPeriods.Lattice

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

structure EulerOp (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  constants : ℚ →+* R
  op : M →+ M
  t : R
  linear : ∀ (a : ℚ) x, op (constants a • x) = constants a • op x
  shift : ∀ x, op (t • x) = t • x + t • op x

namespace EulerOp

variable (E : EulerOp R M)

def step (a : ℚ) : M →+ M where
  toFun x := E.op x - E.constants a • x
  map_zero' := by simp
  map_add' x y := by rw [map_add,smul_add,add_sub_add_comm]

theorem apply_step (a : ℚ) (x : M) : E.step a x = E.op x - E.constants a • x := rfl

theorem step_comm (a b : ℚ) (x : M) : E.step a (E.step b x) = E.step b (E.step a x) := by
  simp only [apply_step,map_sub,E.linear]
  rw [smul_comm (E.constants a) (E.constants b)]
  abel

def run : List ℚ → M →+ M
  | [] => AddMonoidHom.id _
  | a::q => (run q).comp (E.step a)

theorem run_step (q : List ℚ) (a : ℚ) (x : M) : E.run q (E.step a x) = E.step a (E.run q x) := by
  induction q generalizing x with
  | nil => rfl
  | cons b q ih => rw [run,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,E.step_comm b a,ih]

def Stable (N : Submodule R M) := MapsTo E.op N N

theorem step_mem {N : Submodule R M} (h : E.Stable N) (a : ℚ) {x : M} (hx : x ∈ N) :
    E.step a x ∈ N := N.sub_mem (h hx) (N.smul_mem _ hx)

theorem run_mem {N : Submodule R M} (h : E.Stable N) (q : List ℚ) : MapsTo (E.run q) N N := by
  induction q with
  | nil => exact mapsTo_id _
  | cons a q ih => exact fun _ hx => ih (E.step_mem h a hx)

theorem of_steps {N : Submodule R M} {a b : ℚ} (h : a ≠ b) {x : M}
    (ha : E.step a x ∈ N) (hb : E.step b x ∈ N) : x ∈ N := by
  have he : E.constants (b-a) • x = E.step a x - E.step b x := by
    rw [map_sub,sub_smul,apply_step,apply_step]
    abel
  have hm := N.smul_mem (E.constants (b-a)⁻¹) (he.symm ▸ N.sub_mem ha hb)
  rwa [← mul_smul,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)),map_one,one_smul] at hm

theorem separate {N : Submodule R M} (h : E.Stable N) (q l : List ℚ) (x : M)
    (hd : ∀ a ∈ q, ∀ b ∈ l, a ≠ b) (ha : E.run q x ∈ N) (hb : E.run l x ∈ N) : x ∈ N := by
  induction q generalizing l x with
  | nil => exact ha
  | cons a q ih =>
    induction l generalizing x with
    | nil => exact hb
    | cons b l ih' =>
      apply E.of_steps (hd a (by simp) b (by simp))
      · apply ih (b::l) _ (fun t ht => hd t (List.mem_cons_of_mem _ ht)) ha
        rw [E.run_step]
        exact E.step_mem h a hb
      · apply ih' _ (fun t ht s hs => hd t ht s (List.mem_cons_of_mem _ hs)) _ hb
        rw [E.run_step]
        exact E.step_mem h b ha

theorem op_pow (k : ℕ) (x : M) :
    E.op (E.t^k • x) = E.t^k • (E.op x + E.constants k • x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ',mul_smul,E.shift,ih,Nat.cast_add,Nat.cast_one,map_add,map_one,
      add_smul,one_smul,smul_add]
    abel

theorem step_pow (k : ℕ) (a : ℚ) (x : M) :
    E.step (a+k) (E.t^k • x) = E.t^k • E.step a x := by
  rw [apply_step,E.op_pow,smul_comm (E.constants _),← smul_sub,map_add,add_smul,add_sub_add_right_eq_sub,
    ← apply_step]

theorem run_pow (k : ℕ) (q : List ℚ) (x : M) :
    E.run (q.map (· + (k:ℚ))) (E.t^k • x) = E.t^k • E.run q x := by
  induction q generalizing x with
  | nil => rfl
  | cons a q ih =>
    rw [List.map_cons,run,run,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,step_pow,ih]

theorem resonance_bound (q : List ℚ) :
    ∃ N : ℕ, ∀ k > N, ∀ a ∈ q, ∀ b ∈ q.map (· + (k:ℚ)), a ≠ b := by
  classical
  let C := q.toFinset.sup fun a => ⌈|a|⌉₊
  have h {a : ℚ} (ha : a ∈ q) : |a| ≤ C := by
    have hi : ⌈|a|⌉₊ ≤ C := Finset.le_sup (f := fun a : ℚ => ⌈|a|⌉₊) (List.mem_toFinset.mpr ha)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hi)
  refine ⟨C+C,fun k hk a ha b hb he => ?_⟩
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  have hx : (C:ℚ)+C < k := by exact_mod_cast hk
  linarith [h ha,h hc,le_abs_self a,neg_le_abs c]

end EulerOp

end SharpPeriods.Lattice