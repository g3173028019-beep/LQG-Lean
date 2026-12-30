import Std
/-! Actual curvature readouts from the two sorts of physical hinges
in Lorentzian Kasner prisms. Use the vertex-barycenter dual split
into triangles in each prism and project ORTHOGONALLY to the hinge
normal plane. Dividing by an unprojected coordinate area would lose
an exact cancellation in the circular sectional curvature. -/
namespace LQG.Continuum.KasnerHolonomy
open Lean.Grind Std
variable {R:Type}[CommRing R]
def det₂ (a b c d:R):R:=a*d-b*c
/-- Two Minkowski wall normals (b,1,0) and (c,0,1) in the normal
plane. Dotting a same-time displacement (0,x,y) with them gives (x,y).
The inverse Gram columns map these coordinates to the normal plane. -/
def coeff₁ (b c x y:R):R:=(1-c^2)*x+b*c*y
def coeff₂ (b c x y:R):R:=b*c*x+(1-b^2)*y
theorem actual_projector (b c r2 x y:R)(rr:r2=1-b^2-c^2):
 (1-b^2)*coeff₁ b c x y-b*c*coeff₂ b c x y=r2*x ∧
 -b*c*coeff₁ b c x y+(1-c^2)*coeff₂ b c x y=r2*y:=by
 simp only [coeff₁,coeff₂];grind
/-- After dividing both projected coordinates by r^2 and multiplying
by Gram area factor r, the actual area Jacobian is exactly 1/r. -/
theorem area_jacobian (b c r x y z w:R)(rr:r^2=1-b^2-c^2):
 det₂ (coeff₁ b c x y) (coeff₂ b c x y)
      (coeff₁ b c z w) (coeff₂ b c z w)=r^2*det₂ x y z w:=by
 simp only [coeff₁,coeff₂,det₂];grind
/-- Barycenters of an affected wall and of the prism split its one
quadrant into two equal projected triangles. Repeat in four congruent
sectors to get full area qbar_j qbar_k/(n^2 r). -/
theorem square_triangles (a b:R):
 det₂ a 0 a b+det₂ a b 0 b=2*(a*b):=by unfold det₂;grind
/-- If z=bc/r and q_j q_k=n^2 r Adual, the exact rotation deficit 4θ
gives sectional curvature (v_j v_k)/(q_j q_k) times atan(z)/z.
The quotient extends as 1 across z=0. Notice there is no residual
order-1/n^2 boost Gram factor. -/
theorem true_rotation (b c r z theta sinc n vj vk qj qk Adual:R)
 (arg:r*z=b*c)(branch:theta=z*sinc)(speedj:vj=2*n*b)
 (speedk:vk=2*n*c)(area:qj*qk=n^2*r*Adual):
 (4*theta)*(qj*qk)=(vj*vk*sinc)*Adual:=by grind
/-- Normal-plane barycenters for a spacelike hinge: tip (0,0), spatial
face (0,−a), prism (u,−a), sidewall (u,bu). Proper triangle areas are
positive (a>0 and a+bu>0). Two spatial sides per slab restore the
factor of two lost in each triangular piece. -/
def temporal_sector (a u b:R):R:=det₂ 0 (-a) u (-a)+det₂ u (-a) u (b*u)
theorem two_sided_dual (a up um bp bm:R):
 temporal_sector a up bp+temporal_sector a um (-bm)=
 2*a*(up+um)+bp*up^2-bm*um^2:=by
 simp only [temporal_sector,det₂];grind
/-- Cancellation at a single common endpoint. Using independent
O(h^2) bounds on adjacent velocities and dividing them by h would
incorrectly appear to degrade the curvature to first order. -/
theorem adjacent_jets (f b c ep em hp hm:R):
 (f+b*hp+c*hp^2+ep)-(f-b*hm+c*hm^2+em)=
 b*(hp+hm)+c*(hp-hm)*(hp+hm)+(ep-em):=by grind
theorem temporal_skew (bp bm u v:R):
 bp*u^2-bm*v^2=(bp-bm)*u^2+bm*(u-v)*(u+v):=by grind
/-- Interpolating the two circular hinges to one common node removes
the first time derivative even when the positive lapses are unequal. -/
theorem staggered_node (v d xp xm up um:R):
 um*(v+up*d+xp)+up*(v-um*d+xm)=(up+um)*v+um*xp+up*xm:=by grind
/-- Bianchi-I Riemann squared in an orthonormal frame:
four times the sum of SIX squared sectional curvatures. On a vacuum
Kasner orbit whose exponents satisfy σ₁=1, σ₂=0 the dimensionless
coefficient equals −16 p₁p₂p₃. -/
def kretschmann (a b c:R):R:=
 4*((a*(a-1))^2+(b*(b-1))^2+(c*(c-1))^2+(a*b)^2+(a*c)^2+(b*c)^2)
theorem nonlinear_curvature (a b c:R)(one:a+b+c=1)(two:a*b+b*c+c*a=0):
 kretschmann a b c = -16*a*b*c:=by
 unfold kretschmann
 have E:(a+b+c)^2=1:=by rw [one];grind
 have S:(a*b+b*c+c*a)^2=0:=by rw [two];grind
 have K:(a+b+c)*(a*b+b*c+c*a)=0:=by rw [one,two];grind
 have M:(a+b+c)^2*(a*b+b*c+c*a)=0:=by rw [one,two];grind
 grind
theorem nonflat_LRS : kretschmann (-1/3:Rat) (2/3) (2/3)=64/27:=by decide +kernel
#print axioms area_jacobian
#print axioms true_rotation
#print axioms two_sided_dual
#print axioms nonlinear_curvature
end LQG.Continuum.KasnerHolonomy
