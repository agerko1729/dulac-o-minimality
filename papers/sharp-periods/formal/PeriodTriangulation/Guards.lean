module

public import PeriodTriangulation.Sheets

@[expose] public section

/-!
# Guards and substitutions for a root calculation

The guard is tested on the slot space. Predicates in
the ordered heights can be evaluated simultaneously
after quantifying a single copy of the table.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits

open MvPolynomial SharpLN.Delineation

variable {n a m d N j ℓ : ℕ} {s : Finset (RPoly (a+(m+1)))}

theorem Fits_smaller {u v : ℕ} (h : u ≤ v) (hv : Fits N j v) : Fits N j u := h.trans hv

namespace Sheet

variable (c : Sheet m s d) (hs : ListBound s d) (hn : Fits N j (a+(m+1))) (hd : Fits N j d)

include hs hn hd in
theorem count_fits : Fits N (j+5) (Fintype.card (Sheet m s d)) := by
  have h₂ := (Fits.two N).pow hd
  have hk := (fits_mul hd hd).add (Fits.one N)
  have hl := (hk.pow (Fits_smaller (Nat.le_add_left _ _) hn)).mul hk
  exact Fits_smaller (count hs) ((h₂.mul hl).widen (by omega))

include hs hn hd in
theorem valid_low : Low N (j+9) (· ∈ c.valid) := by
  classical
  have hb (p : s) : Low N (j+4) (fun t => p.val ∉ c.active → t ∈ blank p.val) := by
    by_cases h : p.val ∈ c.active
    · exact (Low.always True).iff (fun _ => by simp [h])
    have hp : Rep (fun z => eval z p.val) d := ⟨p.val,hs.degree _ p.2,fun _ => rfl⟩
    have ht := (Low.eq hp (Rep.const 0 d) hd).every (hn.widen (Nat.le_succ j))
    exact ht.iff (fun _ => by simp [h,blank])
  have hc : Fits N j (Fintype.card ↥s) := by
    rw [Fintype.card_coe]
    exact Fits_smaller hs.card hd
  have he := Low.all (hc.widen (by omega : j ≤ j+4)) hb
  have hp := c.axis.jet_poly _ (product_le hs c.subset) c.order
  have h₁ := (Low.eq hp (Rep.const 0 (d*d)) (fits_mul hd hd)).neg
  have hn' : Fits N j (a+m+1) := by simpa only [Nat.add_assoc] using hn
  have h₂ := h₁.last (hn'.widen (by omega : j ≤ j+2))
  have h₃ := h₂.every ((Fits_smaller (Nat.le_succ _) hn').widen (by omega : j ≤ j+5))
  refine ((he.widen (by omega : j+5 ≤ j+8)).both h₃).iff (fun z => ?_)
  simp only [valid,Axis.Good,mem_ofPred_eq,Fin.init_snoc,Fin.snoc_last]
  exact and_congr_left (fun _ => ⟨fun h p hp => h ⟨p,hp⟩,fun h p => h _ p.2⟩)

include hs hn hd in
theorem table_low : Low N (j+20) (fun z : RealSpace ((a+m)+Tower.width c.order) =>
    ∃ hx : initial z ∈ c.base, suffix z = c.tower.sample ⟨_,hx⟩) := by
  have hb := (c.valid_low hs hn hd).copy (Copy.left a m)
  have hk : Fits N (j+9) (d*d) := (fits_mul hd hd).widen (by omega)
  exact (c.model hs).graph hb ((Fits_smaller (by omega : a+m ≤ a+(m+1)) hn).widen (by omega)) hk
    (Fits_smaller c.order_le hk)

def read (z : RealSpace (Tower.width c.order)) (i : ℕ) :=
  z (Tower.number c.order (Tower.index c.order c.order i))

theorem read_sample (x : c.base) : c.read (c.tower.sample x) = fun i => c.heights.val i x :=
  funext (c.tower.sample_eval x)

theorem read_poly {f : RealSpace n → RealSpace (Tower.width c.order)} (h : Copy f) (i : ℕ) :
    Rep (fun z => c.read (f z) i) 1 := Rep.coordinate h _

include hs hn hd in
theorem substitute {P : RealSpace n → (ℕ → ℝ) → Prop} {g : RealSpace n → RealSpace (a+m)}
    (hg : PolyMap g 1) (hn' : Fits N j n)
    (hP : Low N (j+20) (fun z : RealSpace (n+Tower.width c.order) => P (initial z) (c.read (suffix z)))) :
    Low N (j+24) (fun z => ∃ hx : g z ∈ c.base, P z (fun i => c.heights.val i ⟨_,hx⟩)) := by
  have hw := Tower.width_fits (Fits_smaller c.order_le (fits_mul hd hd))
  have hl := Copy.left n (Tower.width c.order)
  have hr := Copy.right n (Tower.width c.order)
  have hf := (c.table_low hs hn hd).linear ((comp_linear hg (hl.poly le_rfl)).append (hr.poly le_rfl))
  refine ((hf.both hP).ex ((hn'.add hw).widen (by omega))).iff (fun z => ?_)
  simp only [initial_append,suffix_append]
  constructor
  · rintro ⟨u,⟨hx,he⟩,hu⟩
    change u = c.tower.sample ⟨g z,hx⟩ at he
    rw [he,read_sample] at hu
    exact ⟨hx,hu⟩
  · rintro ⟨hx,hu⟩
    exact ⟨c.tower.sample ⟨_,hx⟩,⟨hx,rfl⟩,by rw [read_sample]; exact hu⟩

end Sheet


end SharpPeriods.Triangulating
