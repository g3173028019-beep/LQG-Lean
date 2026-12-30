import Init.Grind
/-! Algebra in the ultraviolet boundary term of the original flat length-Regge
+ Hessian, not a continuum particle-production theorem. -/
namespace LQG.Continuum.ReggeKasnerUVLeak
/-- r²=1−c²s², s=sin(q/2). This identity combines the two real
parts of the first-order change of frozen canonical basis. -/
theorem basis_change_norm (r c s : Rat) (h : r^2=1-c^2*s^2) :
    (c*s^2)^2+(s*r)^2=s^2 := by grind
/-- Predivide the twice-phase gap only after combining the real and imaginary pieces. -/
theorem boundary_weight (r c s d : Rat) (h : r^2=1-c^2*s^2) :
    (8*c*r^3)^2*((d*c*s^2)^2+(d*s*r)^2) =
       (4*c*s*r)^2*(2*r^2)^2*d^2 := by grind
/-- The endpoint weight has an explicit nonzero Nyquist limit;
the other rational is the integrated pair probability coefficient. -/
theorem exact_values :
    (1/5:Rat)^2/(64*(3/5:Rat)^2*(1-(3/5:Rat)^2)^3)=15625/2359296 ∧
    (1/5:Rat)^2*(8-8*(3/5:Rat)^2+3*(3/5:Rat)^4)/
      (64*(3/5:Rat)^2*16*(4/5:Rat)^5)=17215/9437184 := by decide +kernel
#print axioms basis_change_norm
#print axioms exact_values
end LQG.Continuum.ReggeKasnerUVLeak
