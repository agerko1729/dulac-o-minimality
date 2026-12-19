module

public import PeriodIntrinsic.Atlas
public import PeriodTriangulation.Syntax

@[expose] public section

/-!
# Charging a map into a chart by its graph
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating
open Volumes hiding Fits

open Cycles.Size (Fits height)

namespace Chart

variable {a n m D N j : ℕ} (A : Chart a n m) (S : Set (RealSpace (a+n)))
  (g : RealSpace (a+n) → RealSpace m)

def domain := {z ∈ S | g z ∈ A.patch (initial z)}

def composed (z : RealSpace (a+n)) := A.surface (initial z) (g z)

theorem composition_iff (z : RealSpace ((a+n)+A.width)) :
    z ∈ mapGraph (A.domain S g) (A.composed g) ↔ ∃ y : RealSpace m,
      Fin.append (initial z) y ∈ mapGraph S g ∧
      Fin.append (Fin.append (initial (initial z)) y) (suffix z) ∈ mapGraph A.source A.map := by
  simp only [mem_mapGraph]
  exact ⟨fun ⟨⟨hx,hy⟩,he⟩ => ⟨g _,⟨hx,rfl⟩,hy,he⟩,fun ⟨_,⟨hx,rfl⟩,hy,he⟩ => ⟨⟨hx,hy⟩,he⟩⟩

variable {S g}

theorem compose_low (hg : Low N j (· ∈ mapGraph S g))
    (hf : Low N j (· ∈ mapGraph A.source A.map)) (ha : Fits N j a) (hn : Fits N j n)
    (hm : Fits N j m) (hu : Fits N j A.width) :
    Low N (j+6) (· ∈ mapGraph (A.domain S g) (A.composed g)) := by
  let p := a+n
  let q := p+A.width
  have hz := Copy.left q m
  have hy := Copy.right q m
  have hx := (Copy.left p A.width).comp hz
  have ht := (Copy.left a n).comp hx
  have hv := (Copy.right p A.width).comp hz
  have h := (hg.copy (hx.append hy)).both (hf.copy ((ht.append hy).append hv))
  have hs : Fits N (j+3) (q+m) := (((ha.add hn).add hu).add hm).widen (by omega)
  apply ((h.widen (by omega : j+1 ≤ j+3)).ex hs).iff
  intro z
  simpa only [Function.comp_apply,initial_append,suffix_append] using (A.composition_iff S g z).symm

theorem domain_low (hg : Low N j (· ∈ mapGraph S g)) (hf : Low N j (· ∈ mapGraph A.source A.map))
    (ha : Fits N j a) (hn : Fits N j n) (hm : Fits N j m) (hu : Fits N j A.width) :
    Low N (j+9) (· ∈ A.domain S g) := by
  have h := A.compose_low hg hf ha hn hm hu
  refine (h.ex (((ha.add hn).add hu).widen (by omega))).iff (fun z => ?_)
  simp only [mem_mapGraph]
  exact ⟨fun ⟨_,hx,_⟩ => hx,fun hx => ⟨_,hx,rfl⟩⟩

end Chart

end SharpPeriods.Intrinsic
