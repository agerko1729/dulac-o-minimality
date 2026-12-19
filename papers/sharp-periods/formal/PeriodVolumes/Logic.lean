module

public import PeriodGeometry.Cost
public import SharpLN.FormulaSigns

@[expose] public section

/-!
# Coordinate substitutions in volume graphs

The independent variables precede the graph value. The number of
coordinates copied affects the format and adds at most two to
the degree.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set SharpLN.Filtration SharpLN.Formula Boxes MvPolynomial

variable {k m n F D : ℕ}

def Copy (p : RealSpace n → RealSpace m) : Prop :=
  ∃ σ : Fin m → Fin n, ∀ x i, p x i = x (σ i)

namespace Copy

variable {p : RealSpace n → RealSpace m}

theorem refl (n : ℕ) : Copy (id : RealSpace n → RealSpace n) :=
  ⟨id,fun _ _ => rfl⟩

theorem init (n : ℕ) : Copy (Fin.init : RealSpace (n+1) → RealSpace n) :=
  ⟨Fin.castSucc,fun _ _ => rfl⟩

theorem comp {q : RealSpace k → RealSpace n} (hp : Copy p) (hq : Copy q) :
    Copy (fun x => p (q x)) := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  exact ⟨t ∘ s,fun x i => (hs (q x) i).trans (ht x (s i))⟩

theorem snoc (hp : Copy p) (j : Fin n) : Copy (fun x => Fin.snoc (p x) (x j)) := by
  obtain ⟨s,hs⟩ := hp
  refine ⟨Fin.snoc s j,fun x => Fin.lastCases ?_ (fun i => ?_)⟩
  · simp
  · simp [hs]

theorem append {q : RealSpace n → RealSpace k} (hp : Copy p) (hq : Copy q) :
    Copy (fun x => Fin.append (p x) (q x)) := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  refine ⟨Fin.append s t,fun x => Fin.addCases (fun i => ?_) (fun i => ?_)⟩
  · simp [hs]
  · simp [ht]

theorem left (n m : ℕ) : Copy (front (Nat.le_add_right n m)) :=
  ⟨Fin.castAdd m,fun _ _ => rfl⟩

theorem right (n m : ℕ) : Copy (back (Nat.le_add_left m n)) :=
  ⟨rightIndex _,fun _ _ => rfl⟩

theorem cost {Y : Set (RealSpace m)} (hp : Copy p) (hy : Psi m Y F D) :
    Psi n (p ⁻¹' Y) (F+n) (D+2) := by
  obtain ⟨s,hs⟩ := hp
  have he : p = fun x i => eval x (X (s i)) := by ext x i; simp [hs]
  rw [he]
  exact polynomial_pullback hy _ (d := 1) (fun i => by simp)

end Copy

def graph (S : Set (RealSpace n)) (f : RealSpace n → ℝ) : Set (RealSpace (n+1)) :=
  {z | Fin.init z ∈ S ∧ z (Fin.last n) = f (Fin.init z)}

@[simp] theorem mem_graph {S : Set (RealSpace n)} {f : RealSpace n → ℝ} {t : RealSpace n} {a : ℝ} :
    Fin.snoc t a ∈ graph S f ↔ t ∈ S ∧ a = f t := by
  simp only [graph,mem_ofPred_eq,Fin.init_snoc,Fin.snoc_last]

theorem graph_domain {S : Set (RealSpace n)} {f : RealSpace n → ℝ}
    (h : Psi (n+1) (graph S f) F D) : Psi n S F D := by
  have he : existsLast (graph S f) = S := by ext x; simp [existsLast]
  rw [← he]
  exact existsLast_cost h

theorem graph_copy {S : Set (RealSpace m)} {f : RealSpace m → ℝ}
    (h : Psi (m+1) (graph S f) F D) {p : RealSpace n → RealSpace m}
    (hp : Copy p) (j : Fin n) :
    Psi n {x | p x ∈ S ∧ x j = f (p x)} (F+n) (D+2) := by
  have he : {x | p x ∈ S ∧ x j = f (p x)} =
      (fun x => Fin.snoc (p x) (x j)) ⁻¹' graph S f := by ext; simp
  rw [he]
  exact (hp.snoc j).cost h

theorem positive {p : RPoly n} (hp : p.totalDegree ≤ D) :
    Psi n {x | 0 < eval x p} (n+1) (D+2) :=
  (positive_cost p).enlarge le_rfl (Nat.add_le_add_right hp 2)

theorem pos_var (i : Fin n) : Psi n {x | 0 < x i} (n+1) 3 := by
  simpa only [eval_X] using positive (p := X i) (D := 1) (by simp)

theorem lt_var (i j : Fin n) : Psi n {x | x i < x j} (n+1) 3 := by
  have hd : (X j - X i : RPoly n).totalDegree ≤ 1 := (totalDegree_sub ..).trans (by simp)
  simpa only [eval_sub,eval_X,sub_pos] using positive hd

end SharpPeriods.Volumes
