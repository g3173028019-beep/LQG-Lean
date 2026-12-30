import Init.Grind
/-! Scaled local winding moduli; Green concomitant and volume-preserving
shape-variation part of the curved Regge shear response. -/
namespace LQG.Continuum.ReggeKasnerCrossShapeWork
theorem volume_shape (x y z dx dy dz a : Rat)
    (hx : dx = -2*a*x) (hy : dy=a*y) (hz : dz=a*z) :
    dx*y*z+x*dy*z+x*y*dz=0 := by grind
theorem longitudinal_square (a k dk : Rat) (h : dk = -a*k) :
    -(dk*k+k*dk)=2*a*k^2 := by grind
theorem weighted_green (eta q p dq dp dqp ddq load mass : Rat)
    (h : eta*ddq + dq + eta*mass*q = load)
    (hp : eta*dqp+dp+eta*mass*p=0) :
    (dq*p-q*dp)+eta*(ddq*p-q*dqp)=load*p := by grind
theorem cycle_work (h l r u v : Rat) :
    (l*u^2+2*h*u*v+r*v^2)/2+(l*(-u)^2+2*h*(-u)*(-v)+r*(-v)^2)/2
    -(l*u^2+2*h*u*(-v)+r*(-v)^2)/2-
    (l*(-u)^2+2*h*(-u)*v+r*v^2)/2=4*h*u*v := by grind
#print axioms weighted_green
end LQG.Continuum.ReggeKasnerCrossShapeWork
