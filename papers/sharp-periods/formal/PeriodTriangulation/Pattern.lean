module

public import PeriodTriangulation.Guards

@[expose] public section

/-!
# The finite predicates sent to the lower dimension

Record ties, and test each label at the heights
and at the midpoints of successive heights.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits

open MvPolynomial SharpLN.Delineation

variable {a m d N j : ℕ} {s : Finset (RPoly (a+(m+1)))}

def mark (h : ℕ → ℝ) (i : ℕ) (b : Bool) := if b then (h i + h (i+1)) * (1/2 : ℝ) else h i

theorem mark_linear {n : ℕ} {h : RealSpace n → ℕ → ℝ} (hh : ∀ i, Rep (fun z => h z i) 1)
    (i : ℕ) (b : Bool) : Rep (fun z => mark (h z) i b) 1 := by
  cases b
  · exact hh i
  · exact ((hh i).add (hh (i+1))).mul (Rep.const _ 0)

theorem mark_inside (h : ℕ → ℝ) {i : ℕ} (hi : h i < h (i+1)) :
    mark h i true ∈ Ioo (h i) (h (i+1)) := by
  unfold mark
  simp only [ite_true,mem_Ioo]
  constructor <;> linarith

namespace Sheet

variable (c : Sheet m s d)

abbrev label := (Fin (c.order+2) × Fin (c.order+2)) ⊕ (Fin (c.order+2) × Bool × ↥s)

def asks (e : c.label) (u : RealSpace (a+m)) (h : ℕ → ℝ) : Prop :=
  match e with
  | .inl (i,k) => h i = h k
  | .inr (i,b,p) => 0 < eval (c.axis.place u (mark h i b)) p.val

def signRegion (e : c.label) : Set (RealSpace (a+m)) :=
  {u | ∃ h : u ∈ c.base, c.asks e u (fun i => c.heights.val i ⟨u,h⟩)}

theorem label_count (hs : ListBound s d) (hd : Fits N j d) :
    Fits N (j+4) (Fintype.card c.label) := by
  simp only [label,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
  have h := (Fits_smaller c.order_le (fits_mul hd hd)).add (Fits.two N)
  exact ((h.mul h).add (h.mul ((Fits.two N).mul (Fits_smaller hs.card hd)))).widen (by omega)

theorem region_low (hs : ListBound s d) (hn : Fits N j (a+(m+1))) (hd : Fits N j d) (e : c.label) :
    Low N (j+24) (· ∈ c.signRegion e) := by
  have ho : Fits N j 1 := one_le_height _ _
  have ha : Fits N j (a+m) := Fits_smaller (by omega) hn
  have hi : PolyMap (fun x : RealSpace (a+m) => x) 1 := Tests.of_rep Rep.var
  refine c.substitute hs hn hd hi ha (P := c.asks e) ?_
  have hr := c.read_poly (Copy.right (a+m) (Tower.width c.order))
  rcases e with ⟨i,k⟩ | ⟨i,b,p⟩
  · exact (Low.eq (hr i) (hr k) ho).widen (by omega)
  · have h : Rep (fun z => eval z p.val) d := ⟨_,hs.degree _ p.2,fun _ => rfl⟩
    have h' := c.axis.place_linear ((Copy.left (a+m) (Tower.width c.order)).poly le_rfl) (mark_linear hr i b)
    exact (Low.lt (Rep.const 0 _) (lin_comp h h') hd).widen (by omega)

def Pattern (x y : c.base) : Prop :=
  ∀ e, x.val ∈ c.signRegion e ↔ y.val ∈ c.signRegion e

theorem asks_iff (x : c.base) (e : c.label) :
    x.val ∈ c.signRegion e ↔ c.asks e x.val (fun i => c.heights.val i x) :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨x.2,h⟩⟩

variable {c} {x y : c.base}

theorem Pattern.asks (h : c.Pattern x y) (e : c.label) :
    c.asks e x.val (fun i => c.heights.val i x) ↔ c.asks e y.val (fun i => c.heights.val i y) :=
  (c.asks_iff _ _).symm.trans ((h e).trans (c.asks_iff _ _))

theorem Pattern.ties (h : c.Pattern x y) (i k : ℕ) :
    c.heights.val i x = c.heights.val k x ↔ c.heights.val i y = c.heights.val k y := by
  let shrink (l : ℕ) : Fin (c.order+2) := ⟨min l (c.order+1),by omega⟩
  have he (l : ℕ) (z : c.base) : c.heights.val (shrink l) z = c.heights.val l z := by
    change c.heights.val (min l (c.order+1)) z = _
    rcases le_or_gt l (c.order+1) with hl | hl
    · rw [min_eq_left hl]
    · rw [min_eq_right hl.le,Levels.right _ _ (by omega),Levels.right _ _ (by omega)]
  simpa only [Sheet.asks,he] using h.asks (.inl (shrink i,shrink k))

theorem Pattern.at_mark (h : c.Pattern x y) (i : ℕ) (hi : i ≤ c.order+1) (b : Bool)
    (p : RPoly (a+(m+1))) (hp : p ∈ s) :
    0 < eval (c.axis.place x.val (mark (fun l => c.heights.val l x) i b)) p ↔
      0 < eval (c.axis.place y.val (mark (fun l => c.heights.val l y) i b)) p :=
  h.asks (.inr (⟨i,by omega⟩,b,⟨p,hp⟩))

end Sheet


end SharpPeriods.Triangulating
