import LQG.Geometry.CoherentGaussSupport
/-! Physical Bloch data and ordered covariance from direct multiplication
of actual 2x2 Pauli matrices. This is the algebra for the shape-CLT and
the general SU(2) Haar saddle, not an assumption that the two local
flux insertions have commuting classical moments. -/
namespace LQG.Geometry.HaarTangentGeometry
open Lean.Grind
open LQG.Geometry.CoherentGaussSupport (CSpin)
variable {R:Type} [CommRing R]
structure V (R:Type) where
  x:R
  y:R
  z:R
  deriving DecidableEq
def dot (p q:V R):R:=p.x*q.x+p.y*q.y+p.z*q.z
def cross (p q:V R):V R:=⟨p.y*q.z-p.z*q.y,p.z*q.x-p.x*q.z,p.x*q.y-p.y*q.x⟩
def plus (p q:V R):V R:=⟨p.x+q.x,p.y+q.y,p.z+q.z⟩
def minus (p q:V R):V R:=⟨p.x-q.x,p.y-q.y,p.z-q.z⟩
def times (c:R) (p:V R):V R:=⟨c*p.x,c*p.y,c*p.z⟩
def norm (p:V R):=dot p p
def perp (u p:V R):=minus p (times (dot u p) u)
def transverse (u p q:V R):=dot p q-dot p u*dot q u
def skew (u p q:V R):=dot (cross p q) u

abbrev C (R:Type) := R×R
def cadd (a b:C R):C R:=(a.1+b.1,a.2+b.2)
def csub (a b:C R):C R:=(a.1-b.1,a.2-b.2)
def cscale (t:R) (a:C R):C R:=(t*a.1,t*a.2)
def cmul (a b:C R):C R:=(a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def conj (a:C R):C R:=(a.1,-a.2)
def qnorm (a:C R):R:=a.1^2+a.2^2
def inner (u v:CSpin R):C R:=cadd (cmul (conj (u false)) (v false)) (cmul (conj (u true)) (v true))
def spinNorm (u:CSpin R):=qnorm (u false)+qnorm (u true)
def bloch (u:CSpin R):V R:=
 ⟨2*((u false).1*(u true).1+(u false).2*(u true).2),
  2*((u false).1*(u true).2-(u false).2*(u true).1),
  qnorm (u false)-qnorm (u true)⟩
/-- In the north/south magnetic basis Pauli(v)=
[[z,x-iy],[x+iy,-z]]. The half-spin operator is Pauli(v)/2. -/
def pauli (v:V R) (z:CSpin R):CSpin R:=fun b=>if b
 then cadd (cmul (v.x,v.y) (z false)) (cscale (-v.z) (z true))
 else cadd (cscale v.z (z false)) (cmul (v.x,-v.y) (z true))

theorem bloch_norm (u:CSpin R):norm (bloch u)=(spinNorm u)^2 := by
 simp only [norm,dot,bloch,spinNorm,qnorm];grind

theorem first (u:CSpin R) (p:V R):inner u (pauli p u)=(dot (bloch u) p,0) := by
 apply Prod.ext <;> simp [inner,pauli,cadd,cmul,cscale,conj,dot,bloch,qnorm] <;> grind

theorem second (u:CSpin R) (p q:V R):
 inner u (pauli p (pauli q u))=(spinNorm u*dot p q,skew (bloch u) p q) := by
 apply Prod.ext <;> simp [inner,pauli,cadd,cmul,cscale,conj,skew,cross,dot,bloch,spinNorm,qnorm] <;> grind

theorem ordered_cov (u:CSpin R) (hu:spinNorm u=1) (p q:V R):
 csub (inner u (pauli p (pauli q u))) (cmul (inner u (pauli p u)) (inner u (pauli q u)))=
 (transverse (bloch u) p q,skew (bloch u) p q) := by
 rw [second,first,first,hu];apply Prod.ext <;> simp only [csub,cmul,transverse,dot] <;> grind

def haarAction (a:R) (b:V R) (z:CSpin R):CSpin R:=fun j=>
 cadd (cscale a (z j)) (cmul (0,1) (pauli b z j))

theorem true_overlap (u:CSpin R) (a:R) (b:V R):
 inner u (haarAction a b u)=(a*spinNorm u,dot (bloch u) b) := by
 apply Prod.ext <;> simp [inner,haarAction,pauli,cadd,cmul,cscale,conj,dot,bloch,spinNorm,qnorm] <;> grind

/-- The exact loss in squared modulus is quadratic in b globally on
the unit quaternion sphere. This is the source of the integrable
majorant in the Haar asymptotic; not a truncated Taylor series. -/
theorem exact_loss (u:CSpin R) (hu:spinNorm u=1) (a:R) (b:V R) (h:a^2+norm b=1):
 1-qnorm (inner u (haarAction a b u))=transverse (bloch u) b b := by
 rw [true_overlap,hu];simp only [qnorm,transverse,norm,dot] at *;grind

theorem projection (u p q:V R) (hu:norm u=1):
 dot (perp u p) (perp u q)=transverse u p q ∧ dot (perp u p) u=0 := by
 have e:dot (perp u p) (perp u q)=dot p q+(norm u-2)*(dot u p)*(dot u q) := by
  simp only [perp,minus,times,norm,dot];grind
 have e':dot (perp u p) u=(1-norm u)*dot p u := by simp only [perp,minus,times,norm,dot];grind
 rw [hu] at e e'
 unfold transverse dot at *;constructor <;> grind

theorem cross_loss (p n:V R) (h:norm n=1):norm (cross p n)=transverse n p p := by
 have e:norm (cross p n)=norm p*norm n-(dot p n)^2 := by unfold norm cross dot;grind
 rw [e,h];unfold transverse norm;grind

/-- A complex tangent line per nonzero leg: frame dot and oriented
triple retain different real/imaginary parts after projection. -/
theorem one_leg_minor (n p q:V R) (hn:norm n=1):
 transverse n p p*transverse n q q-(transverse n p q)^2=(skew n p q)^2 := by
 have e:(skew n p q)^2=norm n*norm p*norm q+2*dot p n*dot q n*dot p q-
    norm n*(dot p q)^2-norm p*(dot q n)^2-norm q*(dot p n)^2 := by
  unfold skew cross norm dot;grind
 rw [e,hn];unfold transverse norm;grind

#print axioms ordered_cov
#print axioms exact_loss
#print axioms one_leg_minor
end LQG.Geometry.HaarTangentGeometry
