module

public import PeriodDomains.Branches
public import PeriodGeometry.Cost

@[expose] public section

/-!
# Linear combinations of slot-space graphs

Over a fixed base, use one auxiliary value vector for each
input graph. The relation for the linear combination uses
one quadratic equation regardless of the size of the constants.
-/

set_option autoImplicit false

noncomputable section

open Set MvPolynomial SharpLN SharpLN.LN SharpLN.Filtration

namespace SharpPeriods.Boxes

variable {a m q F D : ℕ} {ι : Type*} [Fintype ι]

/-- A value-space expression agreeing with the graph over B.
Its behavior off B is immaterial. -/
def GraphOn (B : Set (RealSpace a)) (g : RealSpace a → RealSpace m) (F D : ℕ) : Prop :=
  ∃ E, Psi (m+a) E F D ∧ ∀ c ∈ B, ∀ v, Fin.append v c ∈ E ↔ v = g c

theorem GraphOn.enlarge {B : Set (RealSpace a)} {g : RealSpace a → RealSpace m}
    (h : GraphOn B g F D) {F' D' : ℕ} (hf : F ≤ F') (hd : D ≤ D') : GraphOn B g F' D' := by
  obtain ⟨E, hE, he⟩ := h
  exact ⟨E, hE.enlarge hf hd, he⟩

/-- Real matrices also allow complex coefficients on pairs of
real coordinates. -/
def weighted (M : ι → Fin m → Fin q → ℝ) (v : ι → RealSpace q) : RealSpace m :=
  fun i => ∑ j, ∑ k, M j i k * v j k

/-- The sizes of the coefficients enter neither the format nor
the degree. The auxiliary dimension counts the input values. -/
theorem weighted_cost {B : Set (RealSpace a)} (M : ι → Fin m → Fin q → ℝ)
    (g : ι → RealSpace a → RealSpace q) (hg : ∀ i, GraphOn B (g i) F D) :
    GraphOn B (fun c => weighted M (fun i => g i c))
      (F + (m + a + Fintype.card ι * q)) (Fintype.card ι * (D + 2) + 2) := by
  classical
  choose E hE he using hg
  let l := Fintype.card ι * q
  let n := m + a + l
  let e : ι × Fin q ≃ Fin l := Fintype.equivFinOfCardEq (by simp [l])
  let value (j : ι) (k : Fin q) : Fin n := Fin.natAdd (m+a) (e (j,k))
  let out (i : Fin m) : Fin n := (i.castAdd a).castAdd l
  let slot (i : Fin a) : Fin n := (Fin.natAdd m i).castAdd l
  let map (j : ι) : Fin (q+a) → Formula.Arg n :=
    Fin.append (fun k => .inl (value j k)) (fun i => .inl (slot i))
  let S (j : ι) := Formula.args (map j) ⁻¹' E j
  let p (i : Fin m) : RPoly n :=
    X (out i) - ∑ j, ∑ k, C (M j i k) * X (value j k)
  have hp (i) : (p i).totalDegree ≤ 1 := by
    apply (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact totalDegree_finsetSum_le fun j _ => totalDegree_finsetSum_le fun k _ =>
      (totalDegree_mul _ _).trans (by simp)
  let R := (⋂ j ∈ (Finset.univ : Finset ι), S j) ∩ {x | ∀ i, eval x (p i) = 0}
  have hS (j : ι) : Psi n (S j) (F+n) (D+2) := Formula.pullback (hE j) (psi_arity (hE j)) _
  have hR : Psi n R (F+n) (Fintype.card ι * (D+2) + 2) := by
    have h := (finite_sum_cost Finset.univ S (fun _ => D+2) (by omega) (fun j _ => hS j)).1
    refine (h.inter (equations_cost p hp)).enlarge (by omega) ?_
    simp
  refine ⟨_, project_app hR, fun c hc v => ?_⟩
  let t (u : RealSpace l) j k := u (e (j,k))
  let z (u : RealSpace l) := Fin.append (Fin.append v c) u
  have hv (u : RealSpace l) (j) (k) : z u (value j k) = t u j k := Fin.append_right _ _ _
  have ho (u : RealSpace l) (i) : z u (out i) = v i := by simp [z, out]
  have hm (u : RealSpace l) (j : ι) : Formula.args (map j) (z u) = Fin.append (t u j) c := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [Formula.args, map, Fin.append_left, Sum.elim_inl, hv]
    · simp [Formula.args, map, slot, z]
  have hi (u : RealSpace l) : z u ∈ R ↔ (∀ j, t u j = g j c) ∧ v = weighted M (t u) := by
    change (z u ∈ ⋂ j ∈ (Finset.univ : Finset ι), S j) ∧ (∀ i, eval (z u) (p i) = 0) ↔ _
    simp only [mem_iInter, Finset.mem_univ, true_implies, S, mem_preimage, hm, he _ _ hc, p,
      eval_sub, map_sum, eval_mul, eval_C, eval_X, hv, ho, sub_eq_zero]
    exact and_congr_right fun _ => funext_iff.symm
  change (∃ u, z u ∈ R) ↔ _
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hu, hv⟩ := (hi u).mp hu
    rw [funext hu] at hv
    exact hv
  · intro hval
    let u : RealSpace l := fun i => g (e.symm i).1 c (e.symm i).2
    have ht : t u = fun j => g j c := by funext j k; simp [t, u]
    exact ⟨u, (hi u).mpr (by rw [ht]; exact ⟨fun _ => rfl, hval⟩)⟩

/-- Add coefficients for repeated labels before constructing
any expressions. The complexity is independent of the length
of the original chain. -/
theorem compress_weights {κ : Type*} [Fintype κ] (M : ι → Fin m → Fin q → ℝ) (f : ι → κ) :
    ∃ W : κ → Fin m → Fin q → ℝ, ∀ v : κ → RealSpace q,
      weighted M (v ∘ f) = weighted W v := by
  classical
  let W := fun j i k => ∑ l, if f l = j then M l i k else 0
  refine ⟨W, fun v => funext fun i => ?_⟩
  change _ = ∑ j, ∑ k, (∑ l, if f l = j then M l i k else 0) * v j k
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  have he (j : κ) : (∑ k, ∑ l, if f l = j then M l i k * v j k else 0) =
      ∑ l, ∑ k, if f l = j then M l i k * v j k else 0 := Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm]
  unfold weighted
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  simp

end SharpPeriods.Boxes
