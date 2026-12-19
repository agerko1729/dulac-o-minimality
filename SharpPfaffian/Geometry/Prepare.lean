module

public import SharpPfaffian.Geometry.BranchCost
public import SharpPfaffian.Geometry.ProjectedRule
public import SharpPfaffian.Smooth.DenseSmooth

@[expose] public section

/-!
# Preparing one analytic row as a partial scalar equation

Only previous solutions, the domain and the rule are
charged in the original filtration. The remaining entries
choose a component by continuity. Their graphs need not
be definable in that filtration.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

variable {p n F D : ℕ} {A : Assignment} {G : Set (RealSpace p)}
  {g : RealSpace p → RealSpace n} {i : Fin n} {W : Set (RealSpace (p+n))}
  {q : RealSpace (p+n) → RealSpace p} {u e : ℕ → ℕ}

def rowFormat (F : ℕ) := 32*(F+1)

def prepareFormat (u : ℕ → ℕ) (F : ℕ) := rowFormat (branchFormat u (rowFormat F))

def prepareExponent (u e : ℕ → ℕ) (F : ℕ) :=
  (rowFormat F+2)*branchExponent u e (rowFormat F)+2+prepareFormat u F

theorem branchFormat_large (u : ℕ → ℕ) (F : ℕ) : F ≤ branchFormat u F := by
  have := le_padded u F
  exact (show F ≤ secondFormat u F by unfold secondFormat; omega).trans (le_padded u _)

theorem prepareFormat_large (u : ℕ → ℕ) (F : ℕ) : F ≤ prepareFormat u F := by
  have h := branchFormat_large u (rowFormat F)
  change F ≤ 32*(branchFormat u (rowFormat F)+1)
  have hf : F ≤ rowFormat F := by unfold rowFormat; omega
  omega

theorem prepare_degree (D a b : ℕ) : ((D+2)^a+D+1)*b ≤ (D+2)^(a+2+b) := by
  have he := Arity.index_le_power (show 2 ≤ D+2 by omega) b
  have h := Nat.one_le_pow a (D+2) (by omega)
  have h₁ := Nat.mul_le_mul_right (D+1) h
  have h₂ : (D+2)^a+D+1 ≤ (D+2)^(a+1) := by
    rw [pow_succ,show D+2 = (D+1)+1 by omega,mul_add,mul_one]
    change (D+2)^a+D+1 ≤ (D+2)^a*(D+1)+(D+2)^a
    omega
  rw [pow_add]
  exact Nat.mul_le_mul (h₂.trans (Nat.pow_le_pow_right (by omega) (by omega))) (by omega)

theorem AnalyticRow.chosen {Y : Set (RealSpace (p+n))}
    (h : AnalyticRow A G g i W q F D) (ho : IsOpen G) (hg : ContinuousOn g G)
    (hY : Y = selected (baseProjection p n) (actualDomain G g i W q) (fun x => join (x,g x))) :
    ∃ r : RealSpace (p+1) → RealSpace p,
      (∀ z ∈ Y, r (argument i z) = q (substitute i g z)) ∧
      sectionGraph G (fun x => g x i) ⊆ argument i '' Y ∧
      ∀ x ∈ G, r (Fin.snoc x (g x i)) = q (join (x,g x)) := by
  let v := q ∘ substitute i g
  have hval : ∀ z ∈ Y, ∀ w ∈ Y, argument i z = argument i w → v z = v w := by
    rw [hY]
    intro z hz w hw he
    have hb := congrArg Fin.init he
    have hi := congrFun he (Fin.last p)
    simp only [argument,Fin.init_snoc] at hb
    simp only [argument,Fin.snoc_last] at hi
    exact h.actual_fiber.one_value (h.actual_open ho hg) hz hw hb hi
  let r := projectionRule i Y v
  have hr (z) (hz : z ∈ Y) : r (argument i z) = q (substitute i g z) := projectionRule_eq hval z hz
  have hs (x) (hx : x ∈ G) : join (x,g x) ∈ Y := by
    rw [hY]
    exact selected_point (g := fun t => join (t,g t)) (h.actual_graph hx)
  refine ⟨r,hr,?_,?_⟩
  · intro z hz
    have hi : z (Fin.last p) = g (Fin.init z) i := hz.2
    exact ⟨_,hs _ hz.1,by rw [argument_join,← hi,Fin.snoc_init_self]⟩
  · intro x hx
    simpa only [argument_join,substitute_self] using hr _ (hs x hx)

theorem AnalyticRow.prepare (h : AnalyticRow A G g i W q F D) (cells : CellEstimate (Cost A) e u)
    (ho : IsOpen G) (hs : ∀ x ∈ G, ContDiffAt ℝ 1 g x) (hp : p+n+1 ≤ F)
    (hG : Cost A p G F D) (hprev : Previous A G g i F D) :
    ScalarGraphs A (p+1) (sectionGraph G (fun x => g x i)) (prepareFormat u F)
      ((D+2)^prepareExponent u e F) := by
  let E := actualDomain G g i W q
  let y : RealSpace p → RealSpace (p+n) := fun x => join (x,g x)
  let Y := selected (baseProjection p n) E y
  have hg : ContinuousOn g G := fun x hx => (hs x hx).continuousAt.continuousWithinAt
  let a := rowFormat F
  let b := (D+1)*a
  let c := branchFormat u a
  let d := (a+2)*branchExponent u e a
  let t := (D+2)^d+D
  have ha : F ≤ a := by unfold a rowFormat; omega
  have hb : D ≤ b := (Nat.le_succ D).trans (Nat.le_mul_of_pos_right _ (by unfold a rowFormat; omega))
  have hc : F ≤ c := ha.trans (branchFormat_large u a)
  have hd : D ≤ t := Nat.le_add_left _ _
  have he : Cost A (p+n) E a b := by
    have h₁ := (h.actual_test hp hG hprev).cost
    have h₂ : F+(p+n)+actualWeight p n ≤ a := by
      unfold a rowFormat actualWeight substitutionWeight ruleWeight Test.nearWeight
      omega
    exact h₁.enlarge h₂ (Nat.mul_le_mul_left _ (by omega))
  have hY : Cost A (p+n) Y c t := by
    have hy : ContinuousOn y G := continuous_join.comp_continuousOn (continuousOn_id.prodMk hg)
    have h₁ := selected_cost cells (Nat.le_add_right p n) (by omega) (hG.enlarge ha hb) he
      ho (h.actual_open ho hg) inter_subset_left hy (fun _ hx => h.actual_graph hx)
    have h₂ : (b+2)^branchExponent u e a ≤ (D+2)^d := by
      unfold d; rw [pow_mul]; exact Nat.pow_le_pow_left (Smooth.linear_power D a) _
    exact h₁.enlarge le_rfl (h₂.trans (Nat.le_add_right _ _))
  obtain ⟨r,hr,harg,hval⟩ := h.chosen ho hg (Y := Y) rfl
  have hK : c+(p+1+1)+projectedWeight p n ≤ prepareFormat u F := by
    change c+(p+1+1)+projectedWeight p n ≤ 32*(c+1)
    unfold projectedWeight substitutionWeight; omega
  have hD : (t+1)*prepareFormat u F ≤ (D+2)^prepareExponent u e F := prepare_degree D d _
  have hp' (k : Fin p) : Contact.GraphTest A c t (projectedWeight p n) (argument i '' Y) (fun x => r x k) :=
    projected_test (hp.trans hc) (hG.enlarge hc hd)
    (fun j hj => (hprev j hj).enlarge hc hd) hY (selected_sub _ _ _) hr k
    ((h.coefficient k).enlarge hc hd)
  have hT : D ≤ (D+2)^prepareExponent u e F :=
    ((hd.trans (Nat.le_succ t)).trans (Nat.le_mul_of_pos_right _ (by omega))).trans hD
  refine ScalarGraphs.graph (T := fun _ => argument i '' Y) (q := fun k x => r x k)
    ⟨by omega,by positivity,ho,fun x hx => contDiffAt_pi.mp (hs x hx) i,
      hG.enlarge (by omega) hT,?_,fun _ => harg,?_⟩
  · exact fun k => (Contact.GraphTest.cost (hp' k)).enlarge hK ((Nat.mul_le_mul_left _ (by omega)).trans hD)
  · intro x hx v
    rw [hval x hx]
    exact h.equation x hx v

end
end SharpLN.Triangular
