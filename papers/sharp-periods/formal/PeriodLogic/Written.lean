module

public import PeriodLogic.Says

@[expose] public section

/-!
# Small integer polynomials for the elementary arithmetic relations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset SharpPeriods.Connection SharpPeriods.Elimination SharpLN.Formula MvPolynomial

variable {n m a b c d : ℕ}

def Written (a : ℕ) (f : RealSpace n → ℝ) : Prop :=
  ∃ p : Poly n, Bound p a ∧ p.totalDegree ≤ a ∧ ∀ x, eval x p = f x

namespace Written

variable {f g : RealSpace n → ℝ}

theorem up (h : Written a f) (ha : a ≤ b) : Written b f :=
  let ⟨p,hp,hd,he⟩ := h
  ⟨p,hp.mono ha,hd.trans ha,he⟩

theorem reindex (h : Written a f) (r : Fin n → Fin m) : Written a (fun x => f (x ∘ r)) :=
  let ⟨p,hp,hd,he⟩ := h
  ⟨rename r p,rename_bound r hp,(totalDegree_rename_le ..).trans hd,
    fun x => by rw [eval_rename,he]⟩

theorem nat (k : ℕ) : Written k (fun _ : RealSpace n => (k : ℝ)) :=
  ⟨C _, Bound.num k, by simp only [totalDegree_C,Nat.zero_le], fun _ => eval_C ..⟩

theorem zero : Written 1 (fun _ : RealSpace n => (0 : ℝ)) :=
  ⟨0,Bound.zero _,by simp,fun _ => map_zero _⟩

theorem coord (i : Fin n) : Written 1 (fun x => x i) :=
  ⟨X i,Bound.coord i,by simp,fun _ => eval_X ..⟩

theorem neg (h : Written a f) : Written a (fun x => -f x) :=
  let ⟨p,hp,hd,he⟩ := h
  ⟨-p,hp.neg,by simpa using hd,fun _ => by rw [map_neg,he]⟩

theorem add (h : Written a f) (g' : Written b g) : Written (a+b) (fun x => f x + g x) :=
  let ⟨p,hp,hd,he⟩ := h
  let ⟨q,hq,hj,hf⟩ := g'
  ⟨p+q,hp.add hq,(totalDegree_add ..).trans (by omega),fun _ => by rw [map_add,he,hf]⟩

theorem sub (h : Written a f) (g' : Written b g) : Written (a+b) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add g'.neg

theorem mul (h : Written a f) (g' : Written b g) :
    Written (max (a+b) (a*b)) (fun x => f x * g x) :=
  let ⟨p,hp,hd,he⟩ := h
  let ⟨q,hq,hj,hf⟩ := g'
  ⟨p*q,(hp.mul hq).mono (le_max_right ..),(totalDegree_mul ..).trans (by omega),
    fun _ => by rw [map_mul,he,hf]⟩

private theorem atom (p : Poly n) (hp : Bound p b) (hd : p.totalDegree ≤ b) (op : Comparison) :
    Says b d (fun x => x ∈ signLiteral op p) := by
  intro N hN
  have hn : n ≤ N := by omega
  refine ⟨.atom hn op p,?_,fun _ => Iff.rfl⟩
  intro t ht
  obtain rfl := Finset.mem_singleton.mp ht
  exact ⟨(totalDegree_rename_le ..).trans hd,rename_bound _ hp⟩

theorem eq (h : Written a f) (h' : Written b g) (hc : a+b ≤ c) :
    Says c d (fun x => f x = g x) := by
  obtain ⟨p,hp,hd,he⟩ := (h.sub h').up hc
  refine (atom p hp hd .zero).iff fun x => ?_
  change eval x p = 0 ↔ _
  rw [he,sub_eq_zero]

theorem lt (h : Written a f) (h' : Written b g) (hc : a+b ≤ c) :
    Says c d (fun x => f x < g x) := by
  obtain ⟨p,hp,hd,he⟩ := (h.sub h').up hc
  refine (atom p hp hd .negative).iff fun x => ?_
  change eval x p < 0 ↔ _
  rw [he,sub_neg]

end Written

end SharpPeriods.Logic
