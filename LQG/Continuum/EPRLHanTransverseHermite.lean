import Init.Grind

/-! Check the mixed face-dimension derivatives in Eq. (22) of
arXiv:1705.09030v2, p. 6. A unimodular shear of two legal transverse
spin coordinates leaves a genuine nonzero Gaussian covariance. -/
namespace LQG.Continuum.EPRLHanTransverseHermite

structure Face where
  j : Rat
  x : Rat
  y : Rat

structure Linear where
  c : Rat
  x : Rat
  y : Rat

def value (p : Linear) (x y : Rat) : Rat := p.c + p.x*x + p.y*y
/-- Conjugate J+a*d_x+b*d_y by exp((x²+y²)/delta); k=2/delta. -/
def onOne (k : Rat) (f : Face) : Linear := ⟨f.j,k*f.x,k*f.y⟩
def onLinear (k : Rat) (f : Face) (p : Linear) (x y : Rat) : Rat :=
  value (onOne k f) x y * value p x y + f.x*p.x + f.y*p.y
def covariance (k : Rat) (f g : Face) : Rat := k*(f.x*g.x+f.y*g.y)

theorem differentiated_product (k x y : Rat) (f g : Face) :
  onLinear k f (onOne k g) x y =
    value (onOne k f) x y * value (onOne k g) x y + covariance k f g := by
  cases f
  cases g
  unfold onLinear value onOne covariance
  grind

def left (j a : Rat) : Face := ⟨j,a,0⟩
def origRight (j a : Rat) : Face := ⟨j,0,a⟩
def shearRight (j a : Rat) : Face := ⟨j,a,a⟩

theorem native_shear (p q : Int) : (p+q)-p=q ∧ (p+q)-q=p := by omega

theorem two_actual_faces (k a p q : Rat) :
  covariance k (left p a) (origRight q a)=0 ∧
  covariance k (left p a) (shearRight q a)=k*a^2 := by
  simp [covariance,left,origRight,shearRight] <;> grind

theorem literal_failure_at_zero_frequency :
  onLinear 16 (left 32 (1/2)) (onOne 16 (shearRight 48 (1/2))) 0 0=1540 ∧
  value (onOne 16 (left 32 (1/2))) 0 0*
    value (onOne 16 (shearRight 48 (1/2))) 0 0=1536 := by decide +kernel

theorem interference_full_source (p q k a x y : Rat) :
  onLinear k (left p a) (onOne k (shearRight q a)) x y =
  (p+k*a*x)*(q+k*a*(x+y))+k*a^2 := by
  unfold onLinear onOne left shearRight value
  grind

theorem scale_at_order_one (h q1 q2 c : Rat) :
  (c*h^4)*(q1*q2) = h^4*(c*q1*q2) := by grind

#print axioms differentiated_product
#print axioms two_actual_faces
#print axioms literal_failure_at_zero_frequency
end LQG.Continuum.EPRLHanTransverseHermite
