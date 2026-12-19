module

public import SharpPfaffian.Geometry.LocalRule
public import SharpPfaffian.Smooth.Near

@[expose] public section

/-!
# Unused arguments of analytic branch rules

A rule can be charged through its own list of arguments.
After restriction to the open domain, only the values
there must be uniquely specified.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {m a F D p n : ℕ}

def widened (F : ℕ) := 2*F+2

def liftedDegree (D : ℕ) := 2*D+4

theorem omitted_domain (hn : m ≤ F) (hs : a ≤ F) (s : Fin a → Fin m)
    {U : Set (RealSpace a)} (hu : Cost A a U F D) :
    Cost A m {z | z ∘ s ∈ U} (2*F+1) (D+2) := by
  exact (Formula.pullback hu hs (fun j => .inl (s j))).enlarge (by omega) le_rfl

/-- Agreement on the given domain, with arbitrary omitted
or repeated coordinates. -/
def Supplied (A : Assignment) (W : Set (RealSpace m)) (r : RealSpace m → ℝ) (F D : ℕ) :=
  ∃ (a : ℕ) (s : Fin a → Fin m) (X : Set (RealSpace (a+1))), a+1 ≤ F ∧ Cost A (a+1) X F D ∧
    ∀ z ∈ W, ∀ t, Fin.snoc (z ∘ s) t ∈ X ↔ t = r z

theorem Supplied.cost {W : Set (RealSpace m)} {r : RealSpace m → ℝ}
    (h : Supplied A W r F D) (hn : m ≤ F) (hw : Cost A m W (2*F+1) (D+2)) :
    Cost A (m+1) (sectionGraph W r) (widened F) (liftedDegree D) := by
  obtain ⟨a,s,X,ha,hx,he⟩ := h
  let σ : Fin (a+1) → Formula.Arg (m+1) :=
    Fin.snoc (fun j => .inl (s j).castSucc) (.inl (Fin.last m))
  have hσ (z : RealSpace (m+1)) : Formula.args σ z = Fin.snoc (Fin.init z ∘ s) (z (Fin.last m)) := by
    refine funext (Fin.lastCases ?_ (fun j => ?_)) <;> simp [Formula.args,σ,Fin.init]
  have ht : sectionGraph W r = Fin.init ⁻¹' W ∩ Formula.args σ ⁻¹' X := by
    ext z
    refine and_congr_right fun hz => ?_
    change z (Fin.last m) = r (Fin.init z) ↔ Formula.args σ z ∈ X
    rw [hσ]
    exact (he _ hz _).symm
  rw [ht]
  exact (hw.last.inter (Formula.pullback hx ha σ)).enlarge (by unfold widened; omega)
    (by unfold liftedDegree; omega)

theorem supplied_row {G : Set (RealSpace p)} {g : RealSpace p → RealSpace n}
    {i : Fin n} {W : Set (RealSpace (p+n))} {q : RealSpace (p+n) → RealSpace p}
    (hn : p+n ≤ F) (hw : IsOpen W) (hc : Cost A (p+n) W (2*F+1) (D+2))
    (hs : ∀ k, Supplied A W (fun x => q x k) F D) (ha : AnalyticOnNhd ℝ q W)
    (ht : ∀ x ∈ G, join (x,g x) ∈ ruleDomain i W q)
    (he : ∀ x ∈ G, ∀ v, fderiv ℝ (fun x => g x i) x v = ∑ k, q (join (x,g x)) k * v k) :
    AnalyticRow A G g i W q (widened F) (liftedDegree D) :=
  ⟨hw,hc.enlarge (by unfold widened; omega) (by unfold liftedDegree; omega),
    fun k => (hs k).cost hn hc,ha,ht,he⟩

end
end SharpLN.Triangular
