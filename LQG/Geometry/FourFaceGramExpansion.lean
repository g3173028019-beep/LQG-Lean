import LQG.Geometry.ShapeCrossRatioInterpolation
/-! The true equal-spin Haar matrix on a real coherent cross-ratio chart
is an explicit Gram kernel. Changing constituent order does not change it.
An arbitrary real superposition has a squared norm which is a sum of
squares over all *labelled* perfect matchings of the four legs. -/
namespace LQG.Geometry.FourFaceGramExpansion
open Lean.Grind LQG.Geometry.SchwingerShapeReduction LQG.Geometry.FourFaceMatchingSpace
open LQG.Geometry.FourFaceHaarSpan LQG.Geometry.ShapeCrossRatioInterpolation
open LQG.Geometry.CoherentMatchingTensor (Spinor tensor haf)
open LQG.Geometry.GeneralSpinorGaussNorm (magneticElement arbitrary_spinor_element)
open LQG.Geometry.PacketRelabeling (perm_sites)
open LQG.Geometry.TwoRayCoherentIntertwiner (sum_out_factor)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {R:Type} [CommRing R]
def kernel (n:Nat) (t:List Leg) (x y:R) := magneticElement (2*n) []
   (t.map (fun i=>tensor (chart 1 x i) (chart 1 y i)))
def value (s:List (Leg×Leg)) (x:R) := prodEdges (chart 1 x) s
theorem reorder (n:Nat) (t s:List Leg) (hp:t.Perm s) (x y:R) :
    kernel n t x y=kernel n s x y := perm_sites _ _ (hp.map _)

theorem gram (n:Nat) (t:List Leg) (x y:R) : kernel n t x y=
    ((matchings (2*n) t).map (fun s=>value s x*value s y)).sum := by
 have ex:=arbitrary_spinor_element (2*n) (t.map (fun i=>(chart 1 x i,chart 1 y i)))
 simp only [List.map_map,Function.comp_def,LQG.Geometry.CoherentMatchingTensor.haf_map] at ex
 change kernel n t x y=haf (fun i j=>bracket (chart 1 x) i j*bracket (chart 1 y) i j) (2*n) t at ex
 rw [ex,expansion];apply congrArg (fun l:List R=>l.sum);apply List.map_congr_left
 intro s hmem;clear hmem ex
 induction s with
 | nil=>simp [prodW,value,prodEdges];grind
 | cons p s ih=>simp only [prodW,prodEdges,value] at ih ⊢;grind

def sumF {A:Type} (s:List A) (f:A→R) := (s.map f).sum
theorem sum_add {A:Type} (s:List A) (f g:A→R) : sumF s (fun x=>f x+g x)=sumF s f+sumF s g := by
 induction s with
 | nil=>simp [sumF];grind
 | cons h s ih=>simp only [sumF,List.map_cons,List.sum_cons] at ih ⊢;grind
theorem commute {A B:Type} (xs:List A) (ys:List B) (f:A→B→R) :
    sumF xs (fun x=>sumF ys (f x))=sumF ys (fun y=>sumF xs (fun x=>f x y)) := by
 induction xs with
 | nil=>induction ys with
        | nil=>rfl
        | cons p ys ih=>simp only [sumF,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at ih ⊢;grind
 | cons p xs ih=>
   change sumF ys (f p)+sumF xs (fun x=>sumF ys (f x))=sumF ys (fun y=>f p y+sumF xs (fun x=>f x y))
   rw [sum_add,ih]
theorem factor {A:Type} (s:List A) (a:R) (f:A→R) : sumF s (fun x=>a*f x)=a*sumF s f := sum_out_factor s f a

def amp (xs:List R) (w:R→R) (s:List (Leg×Leg)) := sumF xs (fun x=>w x*value s x)
def normSq (n:Nat) (t:List Leg) (xs:List R) (w:R→R) :=
    sumF xs (fun x=>w x*sumF xs (fun y=>w y*kernel n t x y))

theorem sqnorm (n:Nat) (t:List Leg) (xs:List R) (w:R→R) :
    normSq n t xs w=sumF (matchings (2*n) t) (fun s=>amp xs w s^2) := by
 let ms:=matchings (2*n) t
 have g (x y:R) : kernel n t x y=sumF ms (fun s=>value s x*value s y) := gram n t x y
 have row (x:R):sumF xs (fun y=>w y*kernel n t x y)=sumF ms (fun s=>value s x*amp xs w s) := by
   simp only [g,←factor,commute xs ms]
   apply congrArg (sumF ms);funext s;unfold amp;rw [←factor]
   apply congrArg (sumF xs);funext;grind
 unfold normSq;rw [show (fun x=>w x*sumF xs (fun y=>w y*kernel n t x y))=
   fun x=>sumF ms (fun s=>w x*(value s x*amp xs w s)) by funext;rw [row,factor]]
 rw [commute];apply congrArg (sumF ms);funext s
 have hz:(fun x=>w x*(value s x*amp xs w s))=fun x=>amp xs w s*(w x*value s x) := by funext;grind
 rw [hz,factor];change amp xs w s*amp xs w s=amp xs w s^2;grind

theorem norm_perm (n:Nat) (t s:List Leg) (h:t.Perm s) (xs:List R) (w:R→R) :
    normSq n t xs w=normSq n s xs w := by unfold normSq;simp only [reorder n t s h]

#print axioms sqnorm
end LQG.Geometry.FourFaceGramExpansion
