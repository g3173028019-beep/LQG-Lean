import Lean
namespace LQG.SpinFoam.ExteriorCapLock
open Lean.Grind
private def bit (v i : Nat) : Int := Int.ofNat ((v / 2^i) % 2)
private def gram (o i j : Nat) : Int :=
 let u := fun p a => bit p a - bit o a
 let n := fun p => 5*u p 0 + 3*u p 1 + 2*u p 2 + u p 3
 3900*(u i 0*u j 0 + u i 1*u j 1 + u i 2*u j 2 + u i 3*u j 3)-101*(n i)*(n j)
private def cap (a b c : Nat) : Int × Int × Int × Int :=
 let m := gram a b b; let n := gram a b c; let h := gram a c c
 let D := m*h-n*n
 let p := fun i j => D*gram a i j -
   (h*gram a i b*gram a j b - n*(gram a i b*gram a j c + gram a i c*gram a j b) +
    m*gram a i c*gram a j c)
 (p 0 0, p 0 15, p 15 15, D)
private def chart (a b c x y : Nat) : Bool :=
 let (u,z,v,D) := cap a b c
 let w := gram x y y
 let p := fun i => w * gram x i i - (gram x y i)^2
 decide (0<D ∧ 0<w ∧ 0<p 0 ∧ 0<p 15 ∧ 0<u ∧ 0<v ∧ 0<z ∧
         u*v<z^2 ∧ z^2<2*u*v ∧ D^2*p 0*p 15 < 9*u*v*w^2)
private def cameras : List Bool := [
 chart 1 3 7 1 7, chart 1 3 11 1 11, chart 1 5 7 1 7, chart 1 5 13 1 13,
 chart 1 9 11 1 11, chart 1 9 13 1 13, chart 2 3 7 2 3, chart 2 3 11 2 3,
 chart 2 6 7 6 7, chart 2 6 14 2 14, chart 2 10 11 2 11, chart 2 10 14 2 14,
 chart 4 5 7 5 7, chart 4 5 13 4 13, chart 4 6 7 6 7, chart 4 6 14 4 14,
 chart 4 12 13 4 13, chart 4 12 14 4 14, chart 8 9 11 8 9, chart 8 9 13 8 9,
 chart 8 10 11 8 10, chart 8 10 14 8 14, chart 8 12 13 8 12, chart 8 12 14 8 14]
theorem physicalOuterCameras : cameras.all id = true := by decide +kernel
private def seamMargins : Bool :=
 let (a,c,b,D) := cap 1 3 7
 let (p,z,q,E) := cap 1 3 11
 let s := 3900*D; let t := 3900*E
 decide (s<25*c ∧ 625*a*b<(25*c-s)^2 ∧ (80*z-3*t)^2<76^2*p*q)
theorem falseCompactSeam : seamMargins = true := by decide +kernel
variable {K : Type} [CommRing K]
/-- Reconstruction along any of the three choices of common edge. -/
theorem angularLength (p q u v h k t : K) :
 (p^2+u^2+h^2)+(q^2+v^2+k^2)-2*p*q-2*(u*v+h*k*t)=
 (p-q)^2+(u-v)^2+h^2+k^2-2*h*k*t := by grind only
#print axioms physicalOuterCameras
#print axioms falseCompactSeam
end LQG.SpinFoam.ExteriorCapLock
