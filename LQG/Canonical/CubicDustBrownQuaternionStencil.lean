import Std

/-! Raw SU(2) group products and adjoint insertions of the HLL axial
clover. Rational variables give universal polynomial identities of its
half-angle coefficients; normalization is stated at the simplification
where an inverse is interpreted as conjugation. -/
namespace LQG.Canonical.CubicDustBrownQuaternionStencil

structure Q where
  w : Rat
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq

def mul (a b : Q) : Q :=
  ⟨a.w*b.w-a.x*b.x-a.y*b.y-a.z*b.z,
   a.w*b.x+a.x*b.w+a.y*b.z-a.z*b.y,
   a.w*b.y-a.x*b.z+a.y*b.w+a.z*b.x,
   a.w*b.z+a.x*b.y-a.y*b.x+a.z*b.w⟩
def adj (a : Q) : Q := ⟨a.w,-a.x,-a.y,-a.z⟩
def qx (c s : Rat) : Q := ⟨c,s,0,0⟩
def qy (c s : Rat) : Q := ⟨c,0,s,0⟩
def qz (c s : Rat) : Q := ⟨c,0,0,s⟩
def scal (k : Rat) (a : Q) : Q := ⟨k*a.w,k*a.x,k*a.y,k*a.z⟩
def sumQ (a b : Q) : Q := ⟨a.w+b.w,a.x+b.x,a.y+b.y,a.z+b.z⟩
def subQ (a b : Q) : Q := sumQ a (scal (-1) b)
def quatWord (a b c d : Q) := mul (mul a b) (mul c d)
def four (pp mp pm mm : Q) := sumQ (subQ pp mp) (subQ mm pm)

/-- Every one of the four signed y-z plaquettes is a bare directed
four-link commutator. No Lie algebra approximation is used. -/
def yzWord (c s a b : Rat) :=
  quatWord (qy c (a*s)) (qz c (b*s)) (qy c (-a*s)) (qz c (-b*s))

theorem longitudinalClover (c s : Rat) :
    let q := four (yzWord c s 1 1) (yzWord c s (-1) 1)
           (yzWord c s 1 (-1)) (yzWord c s (-1) (-1))
    q.x=8*c*c*s*s ∧ q.y=0 ∧ q.z=0 := by
  dsimp [four,yzWord,quatWord,qy,qz,mul,sumQ,subQ,scal]
  grind

/-- The ±x limbs are at different neighbouring x-layers. The second sign
in the ordered four words reverses the PREVIOUS longitudinal link. -/
def zxWord (c s d t u v sign : Rat) :=
  quatWord (qz c (sign*s)) (qx u v) (qz d (-sign*t)) (qx u (-v))
def zxSigned (c s cp sp u v cm sm a b : Rat) :=
  four (zxWord c s cp sp u v 1) (zxWord c s cp sp u v (-1))
       (zxWord c s cm sm a (-b) 1) (zxWord c s cm sm a (-b) (-1))
def xyWord (c s d t u v sign : Rat) :=
  quatWord (qx u v) (qy d (sign*t)) (qx u (-v)) (qy c (-sign*s))
def xySigned (c s cp sp u v cm sm a b : Rat) :=
  four (xyWord c s cp sp u v 1) (xyWord c s cp sp u v (-1))
       (xyWord c s cm sm a (-b) 1) (xyWord c s cm sm a (-b) (-1))

def yPart (c sp u v sm a b : Rat) := 4*c*(sp*u*v+sm*a*b)
def zPart (c s cp sp u v cm sm a b : Rat) :=
  2*(s*(cp*(u*u+v*v)-cm*(a*a+b*b))-c*(sp*(u*u-v*v)-sm*(a*a-b*b)))

/-- The genuine z-x word and the x-y word, with both midpoint sign flips;
all six non-scalar components are checked against one formula. No
half-angle unit assumption even needed prior to the next simplification. -/
theorem transverseClovers (c s cp sp u v cm sm a b : Rat) :
    let y := zxSigned c s cp sp u v cm sm a b
    let z := xySigned c s cp sp u v cm sm a b
    let G := yPart c sp u v sm a b
    let H := zPart c s cp sp u v cm sm a b
    y.x=0 ∧ y.y=G ∧ y.z=H ∧ z.x=0 ∧ z.y= -H ∧ z.z=G := by
  dsimp [zxSigned,xySigned,xyWord,zxWord,quatWord,
         qx,qy,qz,mul,four,subQ,sumQ,scal,yPart,zPart]
  grind

theorem unitSimplify (c s cp sp u v cm sm a b : Rat)
    (hu : u*u+v*v=1) (ha : a*a+b*b=1) :
    zPart c s cp sp u v cm sm a b =
      2*(s*(cp-cm)-c*(sp*(u*u-v*v)-sm*(a*a-b*b))) := by
  dsimp [zPart]
  rw [hu,ha]
  grind

/-- The scalar and three vector insertions have the SAME absolute trace
normalization for a pure anti-oriented clover; the real loop term cancels
when the first two indices in the original epsilon sum are exchanged. -/
theorem primitiveTrace (w x y z i j k : Rat) :
    let loop : Q := ⟨w,x,y,z⟩
    let vec : Q := ⟨0,i,j,k⟩
    let hg := mul (subQ loop (adj loop)) vec
    hg.w= -2*(x*i+y*j+z*k) ∧
    (mul (qx 0 1) hg).w= -2*(y*k-z*j) ∧
    (mul (qy 0 1) hg).w= -2*(z*i-x*k) ∧
    (mul (qz 0 1) hg).w= -2*(x*j-y*i) := by
  dsimp [mul,subQ,sumQ,scal,adj,qx,qy,qz]
  grind

/-- Differentiate exp(b n(phi)·tau/2) at phi=0 WITHOUT dropping the
Gauss-azimuth velocity P. Right and left transported Maurer-Cartan
velocities have opposite x components and equal z components. -/
theorem centeredMaurerCartan (c s B P : Rat) (hu : c*c+s*s=1) :
    let h := qy c s
    let dh : Q := ⟨-s*B/2,0,c*B/2,s*P⟩
    let vr := scal 2 (mul dh (adj h))
    let vl := scal 2 (mul (adj h) dh)
    vr.x=2*s*s*P ∧ vl.x= -2*s*s*P ∧
       (vr.y+vl.y)/2=B ∧ (vr.z+vl.z)/2=2*c*s*P := by
  dsimp [scal,mul,adj,qy]
  have m := congrArg (fun t : Rat => t*B) hu
  grind

end LQG.Canonical.CubicDustBrownQuaternionStencil
