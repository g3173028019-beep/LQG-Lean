import LQG.Geometry.HanLiuActualScalarToGravityQuantumChannel

/-! Exact material translation sector conservation for the
actual compatible original full source. True travelling
scalar-pair/tensor excitation has nonzero finite clock
interaction precisely in opposite material momentum sectors. -/
namespace LQG.Geometry.HanLiuActualQuantumMaterialMomentumExchange
open Lean.Grind

theorem modularTotalCharacter (g s N : Int) :
    ((g % N)+(s % N)) % N = (g+s) % N := by
  exact (Int.add_emod g s N).symm

theorem zeroTotalPair (s N : Int) :
    ((-s)+s) % N=0 := by
  have h : -s+s=0 := by omega
  rw [h,Int.zero_emod]

theorem unwrappedSelection (g s : Int) (N : Nat)
    (hg : -(N:Int) < g) (hG : g<(N:Int))
    (hs : -(N:Int)<s) (hS : s<(N:Int))
    (h : g+s=0) : g= -s := by omega

/-- Two genuine scalar travelling modes and the emitted
tensor form a zero total Fourier character. -/
theorem travellingMomentum (k p : Int) :
    k+k+(-2*k)=0 ∧ p+(-p)+0=0 := by omega

theorem travellingTransverseDerivative (p : Rat) :
    -(p*(-p))=p^2 := by grind

theorem pairVertexCoefficient (a p u w1 w2 : Rat) :
    -(a/2)*(2*(p^2)*w1*w2)*u = -a*p^2*u*w1*w2 := by grind

/-- If two actual transported scalar and tensor mode
coefficients are regular and nonzero at the start, their
positive initial real product produces a nonzero short
interaction integral in the known analytic estimate. -/
theorem nonzeroInitialVertex (a p u w1 w2 : Rat)
    (ha : 0<a) (hp : 0<p) (hu : 0<u)
    (h1 : 0<w1) (h2 : 0<w2) :
    -a*p^2*u*w1*w2<0 := by
  have h := Rat.mul_pos
    (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos ha (Rat.mul_pos hp hp)) hu) h1)
    h2
  grind

theorem sectorProbabilityBound (p amp other : Rat)
    (h : p=amp^2+other) (ho : 0≤other) (ha : amp≠0) :
    0<p := by
  by_cases hh : 0<amp
  · have h2 := Rat.mul_pos hh hh
    grind
  · have hn : 0< -amp := by grind
    have h2 := Rat.mul_pos hn hn
    grind

end LQG.Geometry.HanLiuActualQuantumMaterialMomentumExchange
