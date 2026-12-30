import Std

/-!
Finite algebra of material-volume susceptibility reconstruction. The genuine
continuum charge-transport identity and its time derivative are proved in
the companion analytic note, not axiomatized as consequences of this leaf.
-/
namespace LQG.Canonical.CubicDustVolumeResponseReconstruction

/-- Entries in dust-label coordinates, in the order xx, yy, zz, xy, xz, yz. -/
structure Sym where
  xx : Rat
  yy : Rat
  zz : Rat
  xy : Rat
  xz : Rat
  yz : Rat
deriving DecidableEq

def quad (b : Sym) (x y z : Rat) : Rat :=
  b.xx*x*x+b.yy*y*y+b.zz*z*z+2*(b.xy*x*y+b.xz*x*z+b.yz*y*z)

def six (b : Sym) : Sym :=
  ⟨quad b 1 0 0, quad b 0 1 0, quad b 0 0 1,
   quad b 1 1 0, quad b 1 0 1, quad b 0 1 1⟩

def fromSix (u : Sym) : Sym :=
  ⟨u.xx,u.yy,u.zz,(u.xy-u.xx-u.yy)/2,
   (u.xz-u.xx-u.zz)/2,(u.yz-u.yy-u.zz)/2⟩

/-- Six *directions*, not six spatial averages. Each is measured at every cutoff. -/
theorem resolve (b : Sym) : fromSix (six b) = b := by
  cases b; congr 1 <;> simp [fromSix,six,quad] <;> grind

theorem coefficientsUnique (a b : Sym) (h : six a = six b) : a = b := by
  rw [← resolve a, ← resolve b, h]

/-- Pair a compactly weighted cosine with an unweighted cosine and do likewise
for sine. Exact at finite carrier: u is d(chi)_i, h is chi, ki and kj are
coordinate components of the carrier. No limiting oscillatory integral. -/
theorem carrierCancellation (c s u h ki kj : Rat) (one : c*c+s*s=1) :
    (c*u-h*s*ki)*(-s*kj) + (s*u+h*c*ki)*(c*kj) = h*ki*kj := by
  have eq := congrArg (fun r : Rat => h*ki*kj*r) one
  grind

def det (b : Sym) : Rat :=
  b.xx*b.yy*b.zz+2*b.xy*b.xz*b.yz-b.xx*b.yz*b.yz-
  b.yy*b.xz*b.xz-b.zz*b.xy*b.xy

def scale (u : Rat) (b : Sym) : Sym :=
  ⟨u*b.xx,u*b.yy,u*b.zz,u*b.xy,u*b.xz,u*b.yz⟩

theorem detScale (u : Rat) (b : Sym) :
    det (scale u b) = u*u*u*det b := by
  simp [det,scale]; grind

/-- If the instantaneous kernel has m*b=v²*qInv and v²*det(qInv)=1,
its determinant fixes the positive mass density cubed. -/
theorem massIdentity (b qInv : Sym) (m v : Rat)
    (hmetric : scale m b = scale (v*v) qInv)
    (hvol : (v*v)*det qInv=1) : m*m*m*det b=(v*v)*(v*v) := by
  have hm := congrArg det hmetric
  rw [detScale, detScale] at hm
  have hv := congrArg (fun x : Rat => (v*v)*(v*v)*x) hvol
  grind

/-- Cross-multiplied additivity is directly tested on three unnormalized
two-time kernels. It does not require differentiating a measurement. -/
theorem crossTime (vs vu vt a b : Rat) :
  vu*(vs*vt*(a+b))=vt*(vs*vu*a)+vs*(vu*vt*b) := by grind

/-- A three-axis comoving anisotropy has rates h1,h2, with common logarithmic
mass/volume prefactor l. Cross multiplication avoids division by a small
directional response. -/
theorem directionalShear (b1 b2 d1 d2 l h1 h2 : Rat)
    (p1 : d1=b1*(l-2*h1)) (p2 : d2=b2*(l-2*h2)) :
    b1*d2-b2*d1=2*b1*b2*(h1-h2) := by grind

/-- The sectional curvatures for dx²+exp(2u)dy²+exp(-2u)dz² collapse
to R=-2(u')²; no second derivative survives in the scalar. -/
theorem solScalar (d dd : Rat) :
    2*((-dd-d*d)+(dd-d*d)+d*d) = -2*d*d := by grind

/-- The off-diagonal second fundamental form has two equal entries, not
one. The positive-density constraint contains both contractions. -/
theorem solConstraint (d tilt invBeta lam : Rat) (h : tilt = -d*invBeta) :
    -2*d*d - (tilt*tilt+tilt*tilt) - 2*lam =
      -2*(lam + (1+invBeta*invBeta)*d*d) := by grind

/-- With q_yy q_zz=1, raising both indices of K_yz leaves its value
unchanged; the inverse metric's first off-diagonal derivative reverses it. -/
theorem solCrossRate (qy qz d b : Rat) (h : qy*qz=1) :
    -2*qy*qz*(-d*b)=2*d*b := by
  have h' := congrArg (fun x : Rat => 2*x*d*b) h
  grind

end LQG.Canonical.CubicDustVolumeResponseReconstruction
