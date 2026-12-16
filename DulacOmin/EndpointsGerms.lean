module

public import DulacOmin.EndpointsDulac
public import DulacOmin.Expansion

@[expose] public section

/-!
# Representatives of one-sided germs

One radius per germ suffices. Larger representatives are also allowed
when the function is analytic on the positive part up to the chosen
right endpoint. Either endpoint can be included. At zero the section
coordinate takes the limiting value zero.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge

namespace DulacOmin.Named

def elementaryGerms : Set (ℝ → ℝ) :=
  {f | ∃ (X : Plane → Plane) (o : Plane) (i j : ℝ → Plane), SaddleOrNode X o ∧
    AnalyticAt ℝ i 0 ∧ AnalyticAt ℝ j 0 ∧ Tendsto f (𝓝[>] 0) (𝓝 0) ∧
    Transport.Approaching X o (i 0) (j 0) ∧ Transport.SectorGerm X o i j f}

variable {T : Set Atom} {D : Set (ℝ → ℝ)} {d : D → ℝ}

theorem elementary_graphs (h : ∀ X o, SaddleOrNode X o → IndividualPassage T X o) :
    ∀ f ∈ elementaryGerms, ∃ δ > 0, DefMap T (Ioo 0 δ) f := by
  rintro f ⟨X,o,i,j,hX,hi,hj,hf,hb,hc⟩
  exact Transport.sector_definable (h X o hX) hX.1 hi hj hf hb hc

structure Representative (D : Set (ℝ → ℝ)) (d : D → ℝ) where
  germ : D
  right : ℝ
  pos : 0 < right
  regular : right < d germ ∨ AnalyticOnNhd ℝ germ.val (Ioc 0 right)
  domain : Set ℝ
  inner : Ioo 0 right ⊆ domain
  outer : domain ⊆ Icc 0 right

namespace Representative

/-- An available representative for each single germ of the expansion. -/
def short (f : D) (h : 0 < d f) : Representative D d :=
  ⟨f,d f/2,half_pos h,Or.inl (half_lt_self h),Ioo 0 (d f / 2),Subset.rfl,Ioo_subset_Icc_self⟩

variable (R : Representative D d)

def value (x : ℝ) : ℝ := if x = 0 then 0 else R.germ.val x

def total : ℝ → ℝ := R.domain.indicator R.value

def graph : Set (ℝ × ℝ) := graphOn R.domain R.value

theorem short_graph (f : D) (h : 0 < d f) :
    (short f h).graph = graphOn (Ioo 0 (d f/2)) f.val := by
  ext ⟨x,y⟩
  exact and_congr_right fun hx => by simp [value,short,hx.1.ne']

theorem domain_definable : Definable T R.domain := by
  have he : R.domain = Ioo 0 R.right ∪ (R.domain ∩ {0}) ∪ (R.domain ∩ {R.right}) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ha,hb⟩ := R.outer hx
      rcases ha.eq_or_lt with he | ha
      · exact .inl (.inr ⟨hx,he.symm⟩)
      rcases hb.eq_or_lt with he | hb
      · exact .inr ⟨hx,he⟩
      exact .inl (.inl ⟨ha,hb⟩)
    rintro ((hx | ⟨hx,_⟩) | ⟨hx,_⟩)
    · exact R.inner hx
    · exact hx
    exact hx
  have hp (p : ℝ) : Definable T (R.domain ∩ {p}) := by
    by_cases h : p ∈ R.domain
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h)]
      exact (expandsRanExp T).2.2.2.1 p
    have he : R.domain ∩ {p} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨hv,rfl⟩
      exact h hv
    rw [he]; exact Definable.empty
  rw [he]
  exact ((Transport.open_interval _ _).union (hp 0)).union (hp _)

private theorem positive_part (hd : 0 < d R.germ) (hg : DefMap T (Ioo 0 (d R.germ)) R.germ.val) :
    DefMap T (Ioc 0 R.right) R.germ.val := by
  have hi : Definable T (Ioc 0 R.right) :=
    Definable.positive.inter (Transport.le_definable DefMap.var (DefMap.const R.right))
  rcases R.regular with hh | ha
  · exact hg.restrict hi (fun _ hx => ⟨hx.1,hx.2.trans_lt hh⟩)
  let a := min (d R.germ/2) R.right
  have h₀ : 0 < a := lt_min (half_pos hd) R.pos
  have h₁ : a < d R.germ := (min_le_left _ _).trans_lt (half_lt_self hd)
  have h₂ : a ≤ R.right := min_le_right _ _
  obtain ⟨_,_,hs,_,hmap⟩ := compact_analytic_graph (T := T) isCompact_Icc
    (ha.mono (show Icc a R.right ⊆ Ioc 0 R.right from fun _ hx => ⟨h₀.trans_le hx.1,hx.2⟩))
  have hl : DefMap T (Ioo 0 a) R.germ.val :=
    hg.restrict (Transport.open_interval _ _) (Ioo_subset_Ioo_right h₁.le)
  have hr := DefMap.restrict hmap (Transport.interval_definable a R.right) hs
  have he : graphOn (Ioc 0 R.right) R.germ.val =
      graphOn (Ioo 0 a) R.germ.val ∪ graphOn (Icc a R.right) R.germ.val := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨hx,hy⟩,he⟩
      rcases lt_or_ge x a with h | h
      · exact .inl ⟨⟨hx,h⟩,he⟩
      exact .inr ⟨⟨h,hy⟩,he⟩
    rintro (⟨⟨hx,hy⟩,he⟩ | ⟨⟨hx,hy⟩,he⟩)
    · exact ⟨⟨hx,hy.le.trans h₂⟩,he⟩
    exact ⟨⟨h₀.trans_le hx,hy⟩,he⟩
  rw [DefMap,he]
  exact hl.graph.union hr.graph

theorem definable (hd : 0 < d R.germ) (hg : DefMap T (Ioo 0 (d R.germ)) R.germ.val) :
    DefMap T R.domain R.value := by
  have h := R.positive_part hd hg
  have he : graphOn (Icc 0 R.right) R.value = {0} ∪ graphOn (Ioc 0 R.right) R.germ.val := by
    ext ⟨x,y⟩
    rcases lt_trichotomy x 0 with hl | rfl | hr
    · simp [graphOn,Prod.ext_iff,hl.not_ge,hl.not_gt,hl.ne]
    · simp [graphOn,value,Prod.ext_iff,eq_comm,R.pos.le]
    simp [graphOn,value,Prod.ext_iff,hr.le,hr,hr.ne']
  have hv : DefMap T (Icc 0 R.right) R.value := by
    rw [DefMap,he]
    exact Definable.origin.union h.graph
  exact hv.restrict R.domain_definable R.outer

theorem total_definable (hd : 0 < d R.germ) (hg : DefMap T (Ioo 0 (d R.germ)) R.germ.val) :
    DefMap T univ R.total := by
  have he : graphOn univ R.total = R.graph ∪ graphOn R.domainᶜ (fun _ => (0:ℝ)) := by
    ext z
    by_cases h : z.1 ∈ R.domain <;> simp [graph,graphOn,total,h]
  rw [DefMap,he]
  exact (R.definable hd hg).graph.union
    ((DefMap.const (0:ℝ)).restrict R.domain_definable.compl (subset_univ _)).graph

end Representative
end DulacOmin.Named
