import LQG.Kinematics.WilsonGraphFrame
/-! The actual linearized real Barbero connection B=σ ω q+γ p
at helicity σ, with conjugate triad Π=−q/γ.  Its free-GR evolution
has a helicity cross term.  The true rank-two transverse-traceless
projector, not a scalar field estimate, controls a normal flux. -/
namespace LQG.Kinematics.TTBarberoReadout
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[CommRing R]
def B (σ ω γ q p:R):R:=σ*ω*q+γ*p
def flux (ι q:R):R:=-ι*q
theorem free_connection (σ ω r γ ι q p c s:R)
 (hel:σ^2=1)(freq:ω*r=1)(imm:γ*ι=1):
 B σ ω γ (c*q+s*r*p) (c*p-s*ω*q) =
 (c+σ*ι*s)*B σ ω γ q p+(1+γ^2)*ω*s*flux ι q:=by
 dsimp [B,flux];grind
theorem free_flux (σ ω r γ ι q p c s:R)
 (hel:σ^2=1)(freq:ω*r=1)(imm:γ*ι=1):
 flux ι (c*q+s*r*p) =
 -ι^2*r*s*B σ ω γ q p+(c-σ*ι*s)*flux ι q:=by
 dsimp [B,flux];grind
theorem vacuum_purity (σ ω r γ ι:R)(hel:σ^2=1)(freq:ω*r=1)(imm:γ*ι=1):
 ((1+γ^2)*ω)*(ι^2*r)-(-σ*ι)^2=1:=by grind
def norm2 (a b:R):R:=a^2+b^2
/-- Four times |alpha|² minus four times |beta|² with their common
covariance-shear imaginary part, evaluated without division. -/
theorem schur (r s k:R)(hr:r*s=1):
 norm2 (r+s) (2*k)-norm2 (r-s) (2*k)=4:=by dsimp [norm2];grind
theorem propagated_beta (a b c d t:R):
 norm2 (2*t*(a*d-b*c)) (2*t*(a*c+b*d))=
 4*t^2*norm2 a b*norm2 c d:=by dsimp [norm2];grind

def plane (n u v:V R):R:=u.dot v-(n.dot u)*(n.dot v)
def twiceTT (n u v r s:V R):R:=
 plane n u r*plane n v s+plane n u s*plane n v r-plane n u v*plane n r s
theorem true_flux_filter (n u v:V R):
 twiceTT n u v u v=plane n u u*plane n v v:=by
 have sym:plane n u v=plane n v u:=by dsimp [plane,V.dot];grind
 dsimp [twiceTT];grind
theorem no_longitudinal (n u v z:V R)(unit:n.dot n=1):
 twiceTT n n u v z=0:=by
 dsimp [twiceTT,plane];rw [unit];grind
theorem line_readout (n z:V R)(orth:n.dot z=0)(unit:z.dot z=1):
 twiceTT n z z z z=1:=by rw [true_flux_filter];dsimp [plane];rw [orth,unit];grind
#print axioms free_connection
#print axioms free_flux
#print axioms vacuum_purity
#print axioms propagated_beta
#print axioms true_flux_filter
end LQG.Kinematics.TTBarberoReadout

