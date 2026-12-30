import Std
namespace LQG.Geometry.CubicalScalarPort
def points : Array (Int × Int × Int) := #[(1,2,0),(0,2,0),(2,1,0),(2,0,0),(0,0,1),(0,0,0)]
def off (i : Fin 6) (d : Fin 3) : Int :=
 let p := points[i.val]!
 if d.val=0 then p.1 else if d.val=1 then p.2.1 else p.2.2
abbrev X := Fin 3 → Int
def site (v:X)(i:Fin 6) : X := fun d => v d+off i d
theorem signedDifferences : ∀ i j k l : Fin 6, i≠j → k≠l → (∀ d : Fin 3, off i d-off j d=off k d-off l d) → i=k ∧ j=l := by decide +kernel
theorem uniqueCell (v w : X) (i j k l : Fin 6) (ij : i≠j) (kl : k≠l) (p : site v i=site w k) (q : site v j=site w l) : v=w ∧ i=k ∧ j=l := by
 have pair := signedDifferences i j k l ij kl (fun d => by
   have a:=congrFun p d; have b:=congrFun q d
   dsimp [site] at a b
   omega)
 rcases pair with ⟨r,s⟩
 subst k; subst l
 refine ⟨?_,rfl,rfl⟩
 funext d
 have a:=congrFun p d
 dsimp [site] at a
 omega
theorem upLayer : (∀ i : Fin 6, off i 2=1 ↔ i=4) ∧ (∀ i : Fin 6, off i 2=0 → (off i 0+off i 1=0 ↔ i=5)) ∧ (∀ i : Fin 6, 0≤off i 0 ∧ 0≤off i 1) := by decide +kernel
section Inverse
open Lean.Grind
variable {R : Type} [CommRing R]
theorem crossRecover (s x a d y p m : R) (hp:p=a+(a+d)) (hm:m=d+(a+d)) (hy:y=x+s*(a+d)) : 3*y-s*(p+m)=3*x := by grind
theorem oppositeRecover (u v c d x h : R) (g:c= -x-u) (f:d= -x-v) (hh:h=x-c-d) : h-u-v=3*x := by grind
end Inverse
#print axioms uniqueCell
#print axioms oppositeRecover
end LQG.Geometry.CubicalScalarPort
