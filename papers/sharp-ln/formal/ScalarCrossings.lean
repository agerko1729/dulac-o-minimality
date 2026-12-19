module

public import SharpLN.Unary
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.ODE.ExistUnique
import DulacOmin.Cone

/-! # Intersections of a scalar solution with an analytic test graph

Split the derivative residual along the test without naming the
solution. Each interval of strict sign admits at most one crossing.
On a zero interval local ODE uniqueness and analytic continuation apply.
The rule can have a partial domain and need only be C¹ near the solution.
-/

@[expose] public section
noncomputable section
open Set Filter Topology SharpLN.Unary
namespace Pfaffian.Crossings

def residual (B : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ) (g g' : ℝ → ℝ) (e : ℝ) : Set ℝ :=
  {x | (x,g x) ∈ B ∧ if e = 0 then q (x,g x) = g' x else 0 < e * (q (x,g x) - g' x)}

def hits (I : Set ℝ) (f g : ℝ → ℝ) : Set ℝ := {x ∈ I | f x = g x}

variable {I : Set ℝ} {q : ℝ × ℝ → ℝ} {f g : ℝ → ℝ} {x : ℝ}

private theorem local_eq (he : f x = g x) (hq : ContDiffAt ℝ 1 q (x,f x))
    (hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (q (t,f t)) t)
    (hg : ∀ᶠ t in 𝓝 x, HasDerivAt g (q (t,g t)) t) : f =ᶠ[𝓝 x] g := by
  obtain ⟨K,U,hU,hK⟩ := hq.exists_lipschitzOnWith
  let s := fun t => {y | (t,y) ∈ U}
  have hv (t : ℝ) : LipschitzOnWith K (fun y => q (t,y)) (s t) := by
    intro y hy z hz
    simpa [Prod.edist_eq] using hK hy hz
  have hcf := hf.self_of_nhds.continuousAt
  have hcg := hg.self_of_nhds.continuousAt
  have hU' : U ∈ 𝓝 (x,g x) := he ▸ hU
  exact ODE_solution_unique_of_eventually (Eventually.of_forall hv)
    (hf.and ((continuousAt_id.prodMk hcf) hU))
    (hg.and ((continuousAt_id.prodMk hcg) hU')) he

private theorem on_interval {J : Set ℝ} (hj : OpenInterval J)
    {g' : ℝ → ℝ} {B : Set (ℝ × ℝ)} {e : ℝ}
    (hs : J ⊆ residual B q g g' e) (ho : IsOpen I) (hi : IsPreconnected I)
    (hf : AnalyticOnNhd ℝ f I) (hg : AnalyticOnNhd ℝ g I)
    (hd : ∀ t ∈ I, HasDerivAt f (q (t,f t)) t)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 1 q (t,f t))
    (ht : ∀ t ∈ I, HasDerivAt g (g' t) t) (hne : ¬ EqOn f g I) :
    (J ∩ hits I f g).Subsingleton := by
  by_cases he : e = 0
  · intro x hx
    have hj' : IsOpen J := by
      cases hj <;> first | exact isOpen_Ioo | exact isOpen_Ioi | exact isOpen_Iio | exact isOpen_univ
    have hu : ∀ᶠ t in 𝓝 x, t ∈ I := ho.mem_nhds hx.2.1
    have hv : ∀ᶠ t in 𝓝 x, HasDerivAt g (q (t,g t)) t := by
      filter_upwards [hu,hj'.mem_nhds hx.1] with t h₁ h₂
      have h := (hs h₂).2
      rw [ite_eq_left he] at h
      rw [h]
      exact ht t h₁
    exact (hne (hf.eqOn_of_preconnected_of_eventuallyEq hg hi hx.2.1
      (local_eq hx.2.2 (hq x hx.2.1) (hu.mono hd) hv))).elim
  have hc : J.OrdConnected := by cases hj <;> infer_instance
  let u := fun t => e * (f t - g t)
  have ha {x y : ℝ} (hx : x ∈ J ∩ hits I f g) (hy : y ∈ J ∩ hits I f g) : ¬ x < y := by
    intro hxy
    have h₁ := hi.ordConnected.out hx.2.1 hy.2.1
    have h₂ := hc.out hx.1 hy.1
    have hu (t) (hw : t ∈ Icc x y) : HasDerivAt u (e * (q (t,f t) - g' t)) t :=
      ((hd t (h₁ hw)).sub (ht t (h₁ hw))).const_mul e
    have hp : 0 < u y := DulacOmin.Cone.positive_after hxy
      (fun t hw => (hu t hw).continuousAt.continuousWithinAt) (by
        intro t hw hz
        have heq := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left he)
        have h := (hs (h₂ hw)).2
        rw [ite_eq_right he,← heq] at h
        exact ⟨_,h,hu t hw⟩) (by simp [u,hx.2.2])
    simp [u,hy.2.2] at hp
  exact fun _ hx _ hy => le_antisymm (le_of_not_gt (ha hy hx)) (le_of_not_gt (ha hx hy))

/-- Count point pieces separately from interval pieces. -/
private theorem select_points {Z S : Set ℝ} {k : ℕ} (hs : IntervalPartition S k)
    (hz : ∀ J, OpenInterval J → J ⊆ S → (J ∩ Z).Subsingleton) :
    ∃ P : Finset ℝ, S ∩ Z ⊆ P ∧ P.card ≤ 3*k := by
  classical
  obtain ⟨P,V,hp,hv,hi,_,he⟩ := hs
  let r := fun J : Set ℝ => if h : (J ∩ Z).Nonempty then h.choose else (0:ℝ)
  refine ⟨P ∪ V.image r,?_,?_⟩
  · rintro x ⟨hx,hz'⟩
    rw [he] at hx
    rcases hx with hx | hx
    · exact Finset.mem_union_left _ hx
    obtain ⟨J,hJ,hx⟩ := mem_iUnion₂.mp hx
    have hn : (J ∩ Z).Nonempty := ⟨x,hx,hz'⟩
    have hsub : J ⊆ S := fun _ hy => he.symm ▸ Or.inr (mem_iUnion₂_of_mem hJ hy)
    have hr : r J = x := by
      rw [show r J = hn.choose from dite_eq_left hn]
      exact hz J (hi J hJ).1 hsub hn.choose_spec ⟨hx,hz'⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨J,hJ,hr⟩)
  have h := Finset.card_union_le P (V.image r)
  have h' : (V.image r).card ≤ V.card := Finset.card_image_le
  omega

theorem intersections {g' : ℝ → ℝ} {B : Set (ℝ × ℝ)} {k : ℕ}
    (ho : IsOpen I) (hi : IsPreconnected I)
    (hf : AnalyticOnNhd ℝ f I) (hg : AnalyticOnNhd ℝ g I)
    (hd : ∀ t ∈ I, HasDerivAt f (q (t,f t)) t) (hb : ∀ t ∈ I, (t,f t) ∈ B)
    (hq : ∀ t ∈ I, ContDiffAt ℝ 1 q (t,f t)) (ht : ∀ t ∈ I, HasDerivAt g (g' t) t)
    (hs : ∀ e, IntervalPartition (residual B q g g' e) k) :
    EqOn f g I ∨ (hits I f g).Finite ∧ (hits I f g).ncard ≤ 9*k := by
  classical
  by_cases he : EqOn f g I
  · exact .inl he
  right
  have h (e) := select_points (hs e) (fun _ hj hu => on_interval hj hu ho hi hf hg hd hq ht he)
  obtain ⟨P,hp,hp'⟩ := h 1
  obtain ⟨N,hn,hn'⟩ := h (-1)
  obtain ⟨Z,hz,hz'⟩ := h 0
  have hsub : hits I f g ⊆ (↑(P ∪ N ∪ Z) : Set ℝ) := by
    intro x hx
    have hu : (x,g x) ∈ B := hx.2 ▸ hb x hx.1
    simp only [Finset.mem_coe,Finset.mem_union]
    rcases lt_trichotomy (g' x) (q (x,g x)) with h | h | h
    · exact .inl (.inl (hp ⟨⟨hu,by simpa using h⟩,hx⟩))
    · exact .inr (hz ⟨⟨hu,by simpa using h.symm⟩,hx⟩)
    exact .inl (.inr (hn ⟨⟨hu,by simpa using h⟩,hx⟩))
  refine ⟨(Finset.finite_toSet _).subset hsub,(ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [ncard_coe_finset]
  have hk := Finset.card_union_le P N
  have hk' := Finset.card_union_le (P ∪ N) Z
  omega

end Pfaffian.Crossings
