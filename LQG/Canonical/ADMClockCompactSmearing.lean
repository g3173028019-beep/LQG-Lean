import LQG.Canonical.ADMClockSurfaceCurrent
/-! The true clock surface current belongs to the compact test ideal if
*one* lapse belongs to it. This licenses passing to the integrated
Poisson bracket on an open chart; smooth background metric, momentum
and regular clock coefficients do not themselves need compact support. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]
structure TestIdeal (D:Derivs R) where
  good:R→Prop
  add:∀{f g},good f→good g→good (f+g)
  sub:∀{f g},good f→good g→good (f-g)
  mul:∀{f},good f→∀g,good (f*g)
  diff:∀i {f},good f→good (D.d i f)
theorem good_left {D:Derivs R}(J:TestIdeal D){f:R}(g:R)(h:J.good f):J.good (g*f):=by
  have c:g*f=f*g:=by grind
  rw [c];exact J.mul h g
theorem good_three {D:Derivs R}(J:TestIdeal D)(f:Ix→R)(g:∀i,J.good (f i)):
    J.good (three f):=J.add (J.add (g .x) (g .y)) (g .z)
theorem good_beta (D:Derivs R)(J:TestIdeal D)(n s:R)(hn:J.good n)(i:Ix):
    J.good (beta D n s i):=J.sub (J.mul hn _) (good_left J s (J.diff i hn))
theorem good_lie_lower (D:Derivs R)(J:TestIdeal D)(x:Vec R)(q:Mat R)(hx:∀i,J.good (x i))(i j:Ix):
    J.good (lieLower D x q i j):=J.add (good_three J _ (fun k=>J.mul (hx k) _))
      (good_three J _ (fun k=>J.add (J.mul (J.diff i (hx k)) _) (J.mul (J.diff j (hx k)) _)))
theorem good_shift_charge (D:Derivs R)(J:TestIdeal D)(x:Vec R)(q p:Mat R)(hx:∀i,J.good (x i)):
    J.good (shiftCharge D x q p):=good_three J _ (fun i=>good_three J _ (fun j=>
      good_left J (p i j) (good_lie_lower D J x q hx i j)))
theorem good_clock_surface (D:Derivs R)(J:TestIdeal D)(m:MetricData R)(p:Mat R)(n s a:R)(w:Vec R)
    (hn:J.good n)(i:Ix):
    J.good (compositeSurface D m p n s a w i) :=by
  have beta0(j):J.good (beta D n s j):=good_beta D J n s hn j
  have beta1(j):J.good (beta D (n*a) (s*a) j):=good_beta D J (n*a) (s*a) (J.mul hn a) j
  have des:J.good (dotV w (beta D n s)):=good_three J _ (fun j=>good_left J (w j) (beta0 j))
  have sx(j):J.good (asVec (dotV w (beta D n s)) w j):=J.mul des (w j)
  have ded:J.good (shiftCharge D (asVec n w) m.q p):=good_shift_charge D J _ _ _ (fun j=>J.mul hn (w j))
  apply J.add
  · apply J.add
    · exact good_left J _ (good_three J _ (fun j=>good_left J (p i j) (beta1 j)))
    · exact good_left J _ (good_three J _ (fun j=>good_three J _ (fun k=>J.mul (J.mul (sx j) _) _)))
  · exact good_left J _ ded

structure StokesTrace (D:Derivs R)(J:TestIdeal D)(S:Type) [CommRing S] where
  I:R→S
  add:∀{f g},J.good f→J.good g→I (f+g)=I f+I g
  exact0:∀i {f},J.good f→I (D.d i f)=0

theorem compact_stokes {S:Type} [CommRing S](D:Derivs R)(J:TestIdeal D)(I:StokesTrace D J S)
    (v:Vec R)(hv:∀i,J.good (v i)):
    I.I (ordinaryDiv D v)=0 :=by
  unfold ordinaryDiv three
  rw [I.add (J.add (J.diff .x (hv .x)) (J.diff .y (hv .y))) (J.diff .z (hv .z)),
    I.add (J.diff .x (hv .x)) (J.diff .y (hv .y)),I.exact0 .x (hv .x),
    I.exact0 .y (hv .y),I.exact0 .z (hv .z)];grind

theorem integrated_abelian_clock {S:Type} [CommRing S](D:Derivs R)(dc:commuteSpace D)
    (J:TestIdeal D)(I:StokesTrace D J S)(m:MetricData R)(p:Mat R)(ps:∀i j,p i j=p j i)
    (K a t n s:R)(hn:J.good n)(pde:clockPDE (clockD m (covMomentum D m p)) K a t=0):
    I.I (clockCanonical D m p K a t n s)=0 :=by
  have z (u:R):0+u=u:=by grind
  rw [actual_clock_current D dc m p ps K a t n s,pde,Semiring.zero_mul,z]
  exact compact_stokes D J I _ (good_clock_surface D J m p n s a _ hn)

#print axioms good_clock_surface
#print axioms integrated_abelian_clock
end LQG.Canonical.CurvedADM
