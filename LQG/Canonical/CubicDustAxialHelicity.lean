import Std
namespace LQG.Canonical.CubicDustAxialHelicity
structure V where
  x : Rat
  y : Rat
  z : Rat
def turn (p : V) : V := ⟨p.x, -p.z, p.y⟩
def minus (a b : V) : V := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def dot (a b : V) : Rat := a.x*b.x+a.y*b.y+a.z*b.z
def axis (w : Rat) : V := ⟨w,0,0⟩
def gaussX (w prev : Rat) (p : V) : Rat :=
  w-prev+p.x+(turn p).x+(turn (turn p)).x+(turn (turn (turn p))).x
/-- The raw and centered triad readouts on an actual quarter-turn orbit of four
outgoing germs. No length, angle, nonzero wave number or small-mesh hypothesis. -/
theorem gauss_readouts (w prev : Rat) (p : V) (h : gaussX w prev p=0) :
    4*p.x=prev-w ∧ 4*dot (axis w) p=w*(prev-w) ∧
    16*dot p (turn p)=(prev-w)^2 := by
  have k : prev-w=4*p.x := by change w-prev+p.x+p.x+p.x+p.x=0 at h; grind
  rw [k]
  unfold dot axis turn
  grind
theorem centered_readouts (w : Rat) (p : V) :
    let a := minus p (turn (turn p))
    dot (axis w) a=0 ∧ dot a (turn a)=0 ∧ dot a a=dot (turn a) (turn a) := by
  dsimp [minus,turn,dot,axis]
  grind
/-- Rational tangent-half-angle form of the actual negative-edge transport. -/
theorem inverse_transverse (t z u : Rat) (h : u=t*z) :
    (1-t*t)*u-2*t*z= -(1+t*t)*u ∧ 2*t*u+(1-t*t)*z=(1+t*t)*z := by
  rw [h]
  grind
/-- Positive z side followed by the inverse z side rotated by the true
longitudinal holonomy. The omitted scalar quaternion coordinate is not used. -/
def limb (c s d t C S : Rat) : V :=
  ⟨-s*t*S,c*t*S,s*d-c*t*C⟩
def signedLimb (c s d t C S : Rat) : V :=
  minus (limb c s d t C S) (limb c (-s) d (-t) C S)
/-- The exact four-signed transverse clover; both neighboring longitudinal
holonomies may differ and no spatial derivative approximation is taken. -/
theorem clover (c s d t a b C S A B : Rat) :
    let four := minus (signedLimb c s d t C S) (signedLimb c s a b A (-B))
    four.x=0 ∧ four.y=2*c*(t*S+b*B) ∧
      four.z=2*(s*(d-a)-c*(t*C-b*A)) := by
  dsimp [signedLimb,limb,minus]
  grind
/-- One cell of the reduced canonical Liouville one-form, including its
telescoping remainder on a periodic x chain. -/
theorem canonical_cell (w prev dtheta dphi dnext J : Rat) :
    w*dtheta+J*dphi =
      w*(dtheta-dphi+dnext)+(J+w-prev)*dphi+prev*dphi-w*dnext := by
  grind
/-- Cyclic contraction of the two true holonomy-K insertions. In the radial
gauge both transverse insertions are one exact quarter turn apart. -/
def cross (v w : V) : V :=
  ⟨v.y*w.z-v.z*w.y,v.z*w.x-v.x*w.z,v.x*w.y-v.y*w.x⟩
theorem lorentz (a u v h y z : Rat) :
    let g : V := ⟨0,u,v⟩
    let e : V := ⟨0,y,z⟩
    dot (cross g (turn g)) (axis h) +
      dot (cross (turn g) (axis a)) e + dot (cross (axis a) g) (turn e)
       = h*(u*u+v*v)+2*a*(u*y+v*z) := by
  dsimp [dot,cross,turn,axis]
  grind
/-- Last contraction of the nonuniform four-layer exact dual replay. -/
theorem lift_contact :
    ((-27/500 : Rat)^2+(-10757/65000)*(107/4080+1277/106080))
        = -39260433/11492000000 := by decide +kernel
end LQG.Canonical.CubicDustAxialHelicity
