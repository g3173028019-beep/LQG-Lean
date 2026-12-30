import LQG.Canonical.ADMCurvedSpatialBracket
/-! Local functionals modulo *actual* ordinary divergences. No
multiplication by arbitrary functions is defined on this equivalence:
a lapse-dependent smearing must be inserted BEFORE quotienting.
Use it to combine the independently calculated H-H, D-H and D-D
brackets with arbitrary smooth phase-dependent coefficients. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]
def modBoundary (D:Derivs R)(a b:R):Prop:=∃v:Vec R,a=b+ordinaryDiv D v
theorem mod_refl (D:Derivs R)(a:R):modBoundary D a a:=by
  refine ⟨fun _=>0,?_⟩
  have z i:D.d i 0=0:=d_zero (spatialDer D i)
  simp only [ordinaryDiv,three,z];grind
theorem mod_add (D:Derivs R){a b c d:R}(ab:modBoundary D a b)(cd:modBoundary D c d):
    modBoundary D (a+c) (b+d) := by
  obtain ⟨v,e⟩:=ab;obtain ⟨w,f⟩:=cd
  refine ⟨fun i=>v i+w i,?_⟩
  simp only [ordinaryDiv,D.add,three_add] at e f ⊢;grind
theorem mod_sub (D:Derivs R){a b c d:R}(ab:modBoundary D a b)(cd:modBoundary D c d):
    modBoundary D (a-c) (b-d) := by
  obtain ⟨v,e⟩:=ab;obtain ⟨w,f⟩:=cd
  refine ⟨fun i=>v i-w i,?_⟩
  simp only [ordinaryDiv,D.sub,three_sub] at e f ⊢;grind
theorem mod_of_sub (D:Derivs R){a b:R}(v:Vec R)(eq:a=b-ordinaryDiv D v):modBoundary D a b:=by
  refine ⟨fun i=> -v i,?_⟩
  have neg i f:D.d i (-f)= -(D.d i f):=by
    have h:(0:R)-f= -f:=by grind
    rw [←h,D.sub];have z:D.d i 0=0:=d_zero (spatialDer D i);grind
  simp only [ordinaryDiv,neg,three] at eq ⊢;grind

def asVec (t:R)(x:Vec R)(i:Ix):R:=t*x i
def dotV (a b:Vec R):R:=three (fun i=>a i*b i)

theorem shiftScale (D:Derivs R)(m:MetricData R)(p:Mat R)(l:R)(v:Vec R):
    shiftDensity D m p (asVec l v)=l*shiftDensity D m p v :=by
  simp only [shiftDensity,asVec,three];grind
theorem scaledBeta (D:Derivs R)(a n s:R):
    beta D (n*a) (s*a)=asVec (a*a) (beta D n s) :=by
  funext i;simp only [beta,D.mul,asVec];grind
theorem raisedScale (u:Mat R)(b:Vec R)(a:R):
    shiftVector u (asVec a b)=asVec a (shiftVector u b) :=by
  funext i;simp only [shiftVector,asVec,three];grind
theorem adv_weighted (D:Derivs R)(w:Vec R)(a n s:R):
    transportX D (asVec n w) (s*a)-transportX D (asVec s w) (n*a)=
      a*dotV w (beta D n s) :=by simp only [transportX,asVec,dotV,beta,D.mul,three];grind
theorem lie_weighted (D:Derivs R)(w:Vec R)(n s:R):
    vectorBracket D (asVec n w) (asVec s w)=asVec (dotV w (beta D n s)) w :=by
  funext i;simp only [vectorBracket,asVec,transportX,dotV,beta,D.mul,three];grind

/-- Field-space chain-rule contact: the explicit q variation couples
to the actual metric velocity of BOTH H and D. The derivative of the
shift smearing, absent in an ultralocal treatment, survives here. -/
def contactTerm (D:Derivs R)(m:MetricData R)(p:Mat R)(n s a:R)(w:Vec R)(b:Mat R):R:=
  n*pair b (matPlus (sm (s*a) (velocity m p)) (lieLower D (asVec s w) m.q))-
  s*pair b (matPlus (sm (n*a) (velocity m p)) (lieLower D (asVec n w) m.q))
theorem contact_tensor (D:Derivs R)(m:MetricData R)(p:Mat R)(n s a:R)(w:Vec R):
    sub (sm n (matPlus (sm (s*a) (velocity m p)) (lieLower D (asVec s w) m.q)))
      (sm s (matPlus (sm (n*a) (velocity m p)) (lieLower D (asVec n w) m.q)))=
      fun i j=>three (fun k=>w k*(m.q k j*beta D n s i+m.q i k*beta D n s j)) :=by
  funext i j
  simp only [sub,sm,matPlus,lieLower,asVec,transportX,beta,D.mul,three];grind
theorem contact_evaluated (D:Derivs R)(m:MetricData R)(p:Mat R)(n s a:R)(w:Vec R)(b:Mat R)
    (bs:∀i j,b i j=b j i):
    contactTerm D m p n s a w b=
      2*three (fun i=>three (fun j=>three (fun k=>b i j*m.q i k*w k*beta D n s j))) :=by
  have e:=congrArg (fun t:Mat R=>pair b t) (contact_tensor D m p n s a w)
  simp only [pair_sub_second] at e
  have scale(t:R)(z:Mat R):pair b (sm t z)=t*pair b z:=by simp only [pair,sm,three];grind
  simp only [scale] at e
  rw [contactTerm,e]
  simp only [pair,three,m.qs,bs];grind

/-- Canonical first-variation pairing for a gradient expanded as:
a δC + wⁱ δCᵢ + bⁱʲ δqᵢⱼ. The four standard brackets are the real
jet brackets derived above, not postulated algebraic generators. -/
def compositeCanonical (D:Derivs R)(m:MetricData R)(p b:Mat R)(a:R)(w:Vec R)(n s:R):R:=
  canonicalJet D m p (n*a) (s*a)+mixedCanonical D m p (asVec n w) (s*a)-
    mixedCanonical D m p (asVec s w) (n*a)+
    spatialCanonical D m.q p (asVec n w) (asVec s w)+contactTerm D m p n s a w b

theorem composite_bulk (D:Derivs R)(dc:commuteSpace D)(m:MetricData R)(p b:Mat R)
    (ps:∀i j,p i j=p j i)(a:R)(w:Vec R)(n s:R):
    modBoundary D (compositeCanonical D m p b a w n s)
      (a*a*shiftDensity D m p (shiftVector m.u (beta D n s))+
       a*dotV w (beta D n s)*scalarDensity D m p+
       dotV w (beta D n s)*shiftDensity D m p w+contactTerm D m p n s a w b) := by
  have hh:modBoundary D (canonicalJet D m p (n*a) (s*a)) _ :=
    ⟨_,curved_HH_jet D m p ps (n*a) (s*a)⟩
  have dh nm sm:=mod_of_sub D _ (curved_DH_local D dc m p (asVec nm w) (sm*a))
  have dd:=curved_DD_local D dc m p ps (asVec n w) (asVec s w)
  have dd':modBoundary D (spatialCanonical D m.q p (asVec n w) (asVec s w))
      (shiftDensity D m p (vectorBracket D (asVec n w) (asVec s w))) :=by
    refine ⟨fun i=>shiftCurrent (vectorBracket D (asVec n w) (asVec s w)) m.q p i+
       (asVec s w) i*shiftCharge D (asVec n w) m.q p,?_⟩
    simp only [ordinaryDiv,D.add,three_add] at dd ⊢;grind
  have all:=mod_add D (mod_add D (mod_sub D (mod_add D hh (dh n s)) (dh s n)) dd')
    (mod_refl D (contactTerm D m p n s a w b))
  obtain ⟨v,e⟩:=all
  refine ⟨v,?_⟩
  simp only [scaledBeta,raisedScale,shiftScale,lie_weighted] at e
  have ad:=congrArg (fun z:R=>z*scalarDensity D m p) (adv_weighted D w a n s)
  unfold compositeCanonical;grind

#print axioms composite_bulk
end LQG.Canonical.CurvedADM
