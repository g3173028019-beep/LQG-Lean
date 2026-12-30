import Std
namespace LQG.Geometry.BoundaryChargeSpectrum
section Magnetic
open Lean.Grind
variable {R : Type} [CommRing R]
structure Q (R : Type) where
 s : R
 x : R
 y : R
 z : R
def qdot (q p : Q R) : R := q.s*p.s+q.x*p.x+q.y*p.y+q.z*p.z
def tangent (a b c : R) (q : Q R) : Q R := ⟨-a*q.x-b*q.y-c*q.z,a*q.s+b*q.z-c*q.y,-a*q.z+b*q.s+c*q.x,a*q.y-b*q.x+c*q.s⟩
theorem traceFirst (q : Q R) (a b c : R) : qdot q (tangent a b c q)=0 := by dsimp [qdot,tangent];grind
theorem traceDouble (q : Q R) (a b c d e f : R) : qdot (tangent a b c q) (tangent d e f q)=(a*d+b*e+c*f)*qdot q q := by dsimp [qdot,tangent];grind
theorem fiberCasimir (q : Q R) : qdot (tangent 1 0 0 q) (tangent 1 0 0 q)+qdot (tangent 0 1 0 q) (tangent 0 1 0 q)+qdot (tangent 0 0 1 q) (tangent 0 0 1 q)=3*qdot q q := by rw [traceDouble,traceDouble,traceDouble];grind
end Magnetic
private theorem intUnit (k l : Int) (h:k*l=1) : k=1 ∨ k= -1 := by
 have p : k.natAbs*l.natAbs=1 := by rw [←Int.natAbs_mul,h];rfl
 have div : k.natAbs ∣ 1 := ⟨l.natAbs,p.symm⟩
 have bound : k.natAbs≤1 := Nat.le_of_dvd (by decide) div
 cases k with
 | ofNat n =>
   have small : n≤1 := bound
   have nz : n≠0 := by rintro rfl;simp at h
   have e : n=1 := by omega
   subst n;exact Or.inl rfl
 | negSucc n =>
   have small : n+1≤1 := bound
   have e : n=0 := by omega
   subst n;exact Or.inr rfl
def modes {U : Type} (pow : U→Int→U) (s : List Int) (x v : U) : Prop := ∃ k∈s, pow x k=v
theorem angle {U : Type} (pow : U→Int→U) (s:List Int) (has:(1:Int)∈s) (a b:U)
 (one:∀x,pow x 1=x) (comp:∀x k l,pow (pow x k) l=pow x (k*l)) (free:∀n,pow a n=a → n=1)
 (same:∀v,modes pow s a v↔modes pow s b v) : b=a ∨ b=pow a (-1) := by
 obtain ⟨k,_,hk⟩:=(same b).mpr ⟨1,has,one b⟩
 obtain ⟨l,_,hl⟩:=(same a).mp ⟨1,has,one a⟩
 have ret : pow a (k*l)=a := by rw [←comp a k l,hk,hl]
 rcases intUnit k l (free _ ret) with h|h
 · rw [h,one a] at hk;exact Or.inl hk.symm
 · rw [h] at hk;exact Or.inr hk.symm
#print axioms traceDouble
#print axioms angle
end LQG.Geometry.BoundaryChargeSpectrum
