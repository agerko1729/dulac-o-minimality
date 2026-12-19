module

public import PeriodTriangulation.Syntax
public import PeriodTriangulation.Tower

@[expose] public section

/-!
# Uniform tests for all the heights

Quantify the triangular array in one block. The
number of successive eliminations is independent
of the degree.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits

variable {n m k N j d q : ℕ}

theorem comp_linear {f : RealSpace n → RealSpace m} {g : RealSpace k → RealSpace n}
    (hf : PolyMap f 1) (hg : PolyMap g 1) : PolyMap (fun x => f (g x)) 1 :=
  Tests.of_rep (fun i => lin_comp (lin_comp (Rep.var i) hf) hg)

def polynomialIn (f : RealSpace n → ℝ → ℝ) (d : ℕ) :=
  Rep (fun z : RealSpace (n+1) => f (Fin.init z) (z (Fin.last n))) d

theorem polynomialIn.at {f : RealSpace n → ℝ → ℝ} (hf : polynomialIn f d)
    {g : RealSpace m → RealSpace n} {u : RealSpace m → ℝ} (hg : PolyMap g 1) (hu : Rep u 1) :
    Rep (fun z => f (g z) (u z)) d := by
  simpa only [Fin.init_snoc,Fin.snoc_last] using lin_comp hf (snoc_linear hg hu)

theorem Low.picks {f : RealSpace n → ℝ → ℝ} (hf : polynomialIn f d)
    {g : RealSpace m → RealSpace n} {u a b : RealSpace m → ℝ}
    (hg : PolyMap g 1) (ha : Rep a 1) (hb : Rep b 1) (hu : Rep u 1)
    (hd : Fits N j d) (hm : Fits N j m) :
    Low N (j+6) (fun z => Minima.Picks (f (g z)) (a z) (b z) (u z)) := by
  have ho : Fits N j 1 := one_le_height _ _
  have hi := (Copy.init m).poly le_rfl
  have hl := Rep.var (Fin.last m)
  have he := (Low.le ha hu ho).both (Low.le hu hb ho)
  have hz := (Low.le (lin_comp ha hi) hl ho).both (Low.le hl (lin_comp hb hi) ho)
  have hd' := fits_mul ((Fits.two N).widen (Nat.zero_le j)) hd
  have h₁ := (lin_comp (hf.at hg hu) hi).power 2
  have h₂ := (hf.at (comp_linear hg hi) hl).power 2
  have hc := (hz.implies (Low.le h₁ h₂ hd')).last ((fits_add hm ho).widen (by omega))
  refine ((he.widen (by omega : j+1 ≤ j+5)).both hc).iff (fun z => ?_)
  simp only [Minima.Picks,mem_Icc,Fin.init_snoc,Fin.snoc_last,sq_le_sq]

namespace Tower

abbrev width (q : ℕ) := Fintype.card (Code q)

def number (q : ℕ) : Code q ≃ Fin (width q) := Fintype.equivFin _

theorem width_fits (h : Fits N j q) : Fits N (j+2) (width q) := by
  simp only [width,Code,Fintype.card_prod,Fintype.card_fin]
  exact fits_mul (fits_add h (one_le_height _ _)) (fits_add h ((Fits.two N).widen (Nat.zero_le j)))

theorem test_low {f : ℕ → RealSpace n → ℝ → ℝ} (hf : ∀ i, polynomialIn (f i) d)
    {g : RealSpace m → RealSpace n} {u : RealSpace m → Code q → ℝ}
    (hg : PolyMap g 1) (hu : ∀ e, Rep (fun z => u z e) 1) (hd : Fits N j d) (hm : Fits N j m)
    (e : Code q) : Low N (j+6) (fun z => test (fun i => f i (g z)) (u z) e) := by
  have ho : Fits N j 1 := one_le_height _ _
  by_cases h₀ : e.2.val = 0
  · simp only [test,ite_eq_left h₀]
    exact (Low.eq (hu e) (Rep.const _ _) ho).widen (by omega)
  by_cases h₁ : e.1.val < e.2.val
  · simp only [test,ite_eq_right h₀,ite_eq_left h₁]
    exact (Low.eq (hu e) (Rep.const _ _) ho).widen (by omega)
  simp only [test,ite_eq_right h₀,ite_eq_right h₁]
  exact Low.picks (hf _) hg (hu _) (hu _) (hu _) hd hm

variable {S : Set (RealSpace n)} (T : Tower S q)

def sample (x : S) : RealSpace (width q) := fun i => T.table x ((number q).symm i)

theorem sample_eval (x : S) (i : ℕ) : T.sample x (number q (index q q i)) = T.levels.val i x := by
  rw [sample,Equiv.symm_apply_apply,table_apply T x q i le_rfl]
  rfl

structure Model (d : ℕ) where
  f : ℕ → RealSpace n → ℝ → ℝ
  poly : ∀ i, polynomialIn (f i) d
  agrees : ∀ i x, f i x.val = T.f i x

theorem Model.description {T : Tower S q} (G : T.Model d) (x : RealSpace n) (u : RealSpace (width q)) :
    (x ∈ S ∧ ∀ e, test (fun i => G.f i x) (u ∘ number q) e) ↔
      ∃ hx : x ∈ S, u = T.sample ⟨x,hx⟩ := by
  constructor
  · rintro ⟨hx,ht⟩
    have he : (fun i => G.f i x) = fun i => T.f i ⟨x,hx⟩ := funext (fun i => G.agrees i ⟨x,hx⟩)
    rw [he] at ht
    have he' := T.table_unique ht
    refine ⟨hx,funext (fun i => ?_)⟩
    simpa only [sample,Function.comp_apply,Equiv.apply_symm_apply] using congrFun he' ((number q).symm i)
  · rintro ⟨hx,rfl⟩
    refine ⟨hx,fun e => ?_⟩
    have he : (fun i => G.f i x) = fun i => T.f i ⟨x,hx⟩ := funext (fun i => G.agrees i ⟨x,hx⟩)
    have he' : T.sample ⟨x,hx⟩ ∘ number q = T.table ⟨x,hx⟩ := by funext i; simp [sample]
    rw [he,he']
    exact T.test_table _ _

theorem Model.graph {T : Tower S q} (G : T.Model d)
    (hs : Low N j (· ∈ S)) (hn : Fits N j n) (hd : Fits N j d) (hq : Fits N j q) :
    Low N (j+11) (fun z : RealSpace (n+width q) => ∃ hx : initial z ∈ S, suffix z = T.sample ⟨_,hx⟩) := by
  have hw := width_fits hq
  have hk := fits_add (hn.widen (by omega : j ≤ j+2)) hw
  have hi := Copy.left n (width q)
  have hu := Copy.right n (width q)
  have he (e : Code q) : Low N (j+9) (fun z : RealSpace (n+width q) =>
      test (fun i => G.f i (initial z)) (suffix z ∘ number q) e) :=
    test_low G.poly (hi.poly le_rfl) (fun i => Rep.coordinate hu (number q i)) (hd.widen (by omega)) hk e
  have h := Low.all (hw.widen (by omega : j+2 ≤ j+9)) he
  exact (((hs.copy hi).widen (by omega : j ≤ j+10)).both h).iff (fun z => G.description _ _)

end Tower


end SharpPeriods.Triangulating
