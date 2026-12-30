/- Magnetic fourth-moment algebra for an actual Haar-independent fiber
   spectator. Doubled spin weights -n,-n+2,...,n. The sum formula follows
   from adding the two endpoint weights and the checked polynomial step. -/
namespace LQG.Geometry.QSDFiberVolumeMoments

def momentNum (n:Int):Int := (n+1)*n*(n+2)*(3*n*(n+2)-4)
-- 15 times the sum of fourth powers; adding weights ±(n+2).
theorem moment_initial : momentNum 0=0 ∧ momentNum 1=30 := by decide +kernel
theorem moment_step (n:Int) : momentNum (n+2)=momentNum n+30*(n+2)^4 := by
 unfold momentNum
 grind

open Lean.Grind
variable {R:Type} [CommRing R]
def iv : List Nat := [0,1,2]
def x (a b c:R) (i:Nat):R := if i==0 then a else if i==1 then b else c
def δ (i j:Nat):R := if i==j then 1 else 0
-- Unique symmetric isotropic rank-four tensor, contracted with a vector.
def fourth (a b c:R):R :=
 (iv.map (fun i=>(iv.map (fun j=>(iv.map (fun k=>(iv.map (fun l=>
   ((δ i j:R)*δ k l+δ i k*δ j l+δ i l*δ j k)*x a b c i*x a b c j*x a b c k*x a b c l)).sum)).sum)).sum)).sum
theorem isotropic_fourth (a b c:R) : fourth a b c=3*(a*a+b*b+c*c)*(a*a+b*b+c*c) := by
 simp [fourth, iv, δ, x]
 grind

-- C=j(j+1). Compare second-moment square (C/3)^2 and the
-- contraction of the symmetrized fourth-moment coefficient
-- C(3C-1)/45 with the three isotropic pairings.
theorem relative_variance_numerator (C:R) :
 9*C*(3*C-1)-15*C*C=12*C*C-9*C := by grind

#print axioms moment_initial
#print axioms moment_step
#print axioms isotropic_fourth
#print axioms relative_variance_numerator
end LQG.Geometry.QSDFiberVolumeMoments
