module

public import PeriodTriangulation.Heights

@[expose] public section

/-!
# Recovering the barycentric weights

The base point and the height determine a unique
point of the prism subdivision. Opposite variations
in two different rows violate the staircase order.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set Cycles.Transport.Flags Cycles.Chains
open scoped Classical

namespace Heights

variable {V : Type} [Fintype V] {k : ℕ} {H : Heights V k} {x y : Vector (Node V k)}
  {i j : ℕ} {v : V}

def moment (H : Heights V k) (x : Vector (Node V k)) (v : V) :=
  average (fun j => x (v,j)) (fun j => H.level (v,j))

theorem total (H : Heights V k) (x : Vector (Node V k)) :
    average x H.level = ∑ v, H.moment x v := Fintype.sum_prod_type _

omit [Fintype V] in
theorem Pure.single (h : H.Pure i x v) (b : Fin (k+2)) :
    x (v,b) = if b = H.site i v then rowSum x v else 0 := by
  by_cases he : b = H.site i v
  · rw [ite_eq_left he,rowSum,Finset.sum_eq_single b]
    · intro j _ hj
      exact by_contra (fun h' => hj ((h _ h').trans he.symm))
    · simp
  · rw [ite_eq_right he]
    exact by_contra (fun h' => he (h _ h'))

omit [Fintype V] in
theorem Pure.eq_moment (h : H.Pure i x v) : H.moment x v = rowSum x v * H.val i v := by
  unfold moment rowSum
  rw [← average.const]
  refine average.eq (fun l hl => ?_)
  rw [h l hl,H.at_site]

theorem Band.row (h : H.Band i x) (hx : 0 ≤ x) (v : V) :
    H.moment x v ∈ Icc (rowSum x v * H.val i v) (rowSum x v * H.val (i+1) v) := by
  have hn : 0 ≤ fun j => x (v,j) := fun j => hx (v,j)
  unfold moment rowSum
  rw [← average.const,← average.const]
  exact ⟨average.le hn (fun l hl => (h.edges _ hl).1),average.le hn (fun l hl => (h.edges _ hl).2)⟩

omit [Fintype V] in
theorem moment_eq (hb : ∀ b, x (v,b) ≠ 0 → b = H.site i v ∨ b = H.site j v) :
    H.moment x v - rowSum x v * H.val i v = x (v,H.site j v)*(H.val j v-H.val i v) := by
  unfold moment average rowSum
  rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_eq_single (H.site j v)]
  · simp only [H.at_site,mul_sub]
  · intro b _ h
    by_cases he : x (v,b) = 0
    · simp [he]
    · simp only [(hb b he).resolve_right h,H.at_site,sub_self]
  · simp

theorem Band.row_eq (h : H.Band i x) (h' : H.Band i y)
    (hr : rowSum x v = rowSum y v) (he : H.moment x v = H.moment y v) (b : Fin (k+2)) :
    x (v,b) = y (v,b) := by
  by_cases hz : H.site i v = H.site (i+1) v
  · have hx : H.Pure i x v := fun b hb => (h.sites v b hb).elim id (fun h₁ => h₁.trans hz.symm)
    have hy : H.Pure i y v := fun b hb => (h'.sites v b hb).elim id (fun h₁ => h₁.trans hz.symm)
    rw [hx.single,hy.single,hr]
  have hd := mt (H.site_iff v i (i+1)).mpr hz
  have aux (i j : ℕ) (hne : H.val j v ≠ H.val i v)
      (hx : ∀ l, x (v,l) ≠ 0 → l = H.site i v ∨ l = H.site j v)
      (hy : ∀ l, y (v,l) ≠ 0 → l = H.site i v ∨ l = H.site j v) : x (v,H.site j v) = y (v,H.site j v) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [← moment_eq hx,← moment_eq hy,hr,he]
  by_cases hl : b = H.site i v
  · rw [hl]
    exact aux _ _ hd (fun l h₁ => (h.sites v l h₁).symm) (fun l h₁ => (h'.sites v l h₁).symm)
  by_cases hh : b = H.site (i+1) v
  · rw [hh]
    exact aux _ _ (Ne.symm hd) (h.sites v) (h'.sites v)
  have hx : x (v,b) = 0 := by_contra (fun h₁ => (h.sites v b h₁).elim hl hh)
  have hy : y (v,b) = 0 := by_contra (fun h₁ => (h'.sites v b h₁).elim hl hh)
  exact hx.trans hy.symm

theorem Band.not_pure (h : H.Band i x) (h' : H.Band i y) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : rowSum x = rowSum y) (he : H.moment x v < H.moment y v) :
    ¬ H.Pure (i+1) x v ∧ ¬ H.Pure i y v := by
  constructor
  · intro hp
    rw [hp.eq_moment,hr] at he
    exact he.not_ge (h'.row hy v).2
  · intro hp
    rw [hp.eq_moment,← hr] at he
    exact he.not_ge (h.row hx v).1

theorem Band.increasing (h : H.Band i x) (h' : H.Band i y) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : rowSum x = rowSum y) (he : H.moment x v < H.moment y v) :
    average x H.level < average y H.level := by
  have hv := h.not_pure h' hx hy hr he
  have hm (w : V) : H.moment x w ≤ H.moment y w := by
    by_contra! hlt
    have hw := h'.not_pure h hy hx hr.symm hlt
    rcases lt_trichotomy (order v) (order w) with hh | hh | hh
    · exact (h.staircase v w hh).elim hv.1 hw.2
    · have heq : v = w := (Fintype.equivFin V).injective (Fin.ext hh)
      subst w
      exact he.not_ge hlt.le
    · exact (h'.staircase w v hh).elim hw.1 hv.2
  rw [total,total]
  exact Finset.sum_lt_sum (fun w _ => hm w) ⟨v,Finset.mem_univ _,he⟩

theorem Band.same (h : H.Band i x) (h' : H.Band i y) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : rowSum x = rowSum y) (he : average x H.level = average y H.level) : x = y := by
  funext ⟨v,b⟩
  refine h.row_eq h' (congrFun hr v) ?_ b
  exact le_antisymm (le_of_not_gt (fun hl => he.not_gt (h'.increasing h hy hx hr.symm hl)))
    (le_of_not_gt (fun hl => he.not_lt (h.increasing h' hx hy hr hl)))

theorem Band.adjacent (h : H.Band i x) (h' : H.Band j y) (hx : 0 ≤ x) (hy : 0 ≤ y) (hij : i < j)
    (hr : rowSum x = rowSum y) (he : average x H.level = average y H.level) : x = y := by
  let f := H.val (i+1) ∘ (Prod.fst : Node V k → V)
  have h₁ : ∀ z, x z ≠ 0 → H.level z ≤ f z := fun z hz => (h.edges z hz).2
  have h₂ : ∀ z, y z ≠ 0 → f z ≤ H.level z := fun z hz => (H.mono z.1 hij).trans (h'.edges z hz).1
  have hf : average x f = average y f := by unfold f; rw [← rowSum.average_proj,← rowSum.average_proj,hr]
  have hu := average.le hx h₁
  have hl := average.le hy h₂
  have hp (v : V) : H.Pure (i+1) x v := by
    intro b hb
    have he' := (average.eq_iff hx h₁).mp (by linarith) (v,b) hb
    exact (h.key_value _ hb).trans (congrArg (H.key v) he')
  have hq (v : V) : H.Pure (i+1) y v := by
    intro b hb
    have he' := (average.eq_iff hy h₂).mp (by linarith) (v,b) hb
    exact (h'.key_value _ hb).trans (congrArg (H.key v) he'.symm)
  funext ⟨v,b⟩
  rw [(hp v).single,(hq v).single,hr]

theorem injective {K : Set (Vector V)} (hx : x ∈ H.complex K) (hy : y ∈ H.complex K)
    (hr : rowSum x = rowSum y) (he : average x H.level = average y H.level) : x = y := by
  obtain ⟨i,_,h⟩ := hx.2.2
  obtain ⟨j,_,h'⟩ := hy.2.2
  rcases lt_trichotomy i j with hh | rfl | hh
  · exact h.adjacent h' hx.1.1 hy.1.1 hh hr he
  · exact h.same h' hx.1.1 hy.1.1 hr he
  · exact (h'.adjacent h hy.1.1 hx.1.1 hh hr.symm he.symm).symm

end Heights


end SharpPeriods.Triangulating
