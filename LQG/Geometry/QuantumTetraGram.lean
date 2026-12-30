import LQG.Geometry.MagneticGramTensor
namespace LQG.Geometry.QuantumTetraGram
open LQG.Geometry.MagneticGramTensor Lean.Grind
theorem ordered_source : valid (mul q q)=true ∧ valid right=true ∧ variation (mul q q)+variation right<65536 ∧ packed (mul q q)=packed right := six_grasp
variable {R:Type} [CommRing R]
/-- Each symbol is an already-ordered operator matrix element; no reordering across legs is hidden in scalar algebra. -/
theorem cyclic (u s p0 p1 p2 p3 p4 p5 a b c r0 r1 r2 r3 r4 r5:R) (h0:u=s+p0+p3+a+r0+r3) (h1:u=s+p1+p4+b+r1+r4) (h2:u=s+p2+p5+c+r2+r5) : 3*u=3*s+(p0+p1+p2+p3+p4+p5)+(a+b+c)+(r0+r1+r2+r3+r4+r5) := by grind
theorem equal_rows (x c i g z:R) (h:3*x=3*c^3*i-3*c*g+c^2*i+z-(c^2*i-g)) : 3*x=3*c^3*i-(3*c-1)*g+z := by grind
theorem one_flip (t:R):(t^2-12)^2+64*t^2=(t^2+4)*(t^2+36) := by grind
theorem two_flips (t:R):(t^2-12)^2+60*t^2=t^4+36*t^2+144 := by grind
#print axioms ordered_source
end LQG.Geometry.QuantumTetraGram
