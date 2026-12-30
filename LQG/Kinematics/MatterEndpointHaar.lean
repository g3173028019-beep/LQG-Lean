import LQG.Kinematics.MatterFermionSpatialSwap

/-! What the two endpoint spin detectors see if the intervening holonomy
is not read. For fixed holonomy U the tensor U ε is maximally entangled;
after tracing the link with its AL marginal the normalized two-spin
density is I₄/4. This differs from treating two gauge-related local
magnetic axes as a common physical reference frame. The latter reduced
density is a kinematical tensor readout in fixed local frames, not a
new gauge-invariant local spin observable. The compact polynomial moment
uses only normalization, linearity and left invariance; the genuine
four-element quadrature on this degree is proved, not assumed. -/
namespace LQG.Kinematics.Matter
open TwoPetal ClosedCarrier ClosedCarrier.Laws
universe u
variable {K:Type u} [Lean.Grind.CommRing K] (s:Scalars K)
def col (C:M K) (j l:Bool):M K:=
  ⟨entry C false j*s.bar (entry C false l),entry C false j*s.bar (entry C true l),
   entry C true j*s.bar (entry C false l),entry C true j*s.bar (entry C true l)⟩
def rotate (g:U s) (X:M K):M K:=(g.val.prod X).prod (dagger s g.val)
theorem col_rotated (C:M K) (g:U s) (j l:Bool):
    col s (g.val.prod C) j l=rotate s g (col s C j l):=by
  cases j <;> cases l <;> apply M.ext <;> dsimp [col,entry,M.prod,rotate,dagger] <;> simp only [s.mul,s.add] <;> grind
theorem four_rotations (X:M K):
    ((X.add (rotate s (phaseFrame s) X)).add (rotate s (flipFrame s) X)).add
    (rotate s (phaseFrame s*flipFrame s) X)=M.scale (2*X.tr) M.eye:=by
  have z:=s.isq
  change ((X.add (rotate s (phaseFrame s) X)).add (rotate s (flipFrame s) X)).add
    (((phaseFrame s).val.prod (flipFrame s).val).prod X |>.prod (dagger s ((phaseFrame s).val.prod (flipFrame s).val)))=_
  apply M.ext <;> dsimp [rotate,phaseFrame,flipFrame,eps,dagger,M.prod,M.add,M.tr,M.scale,M.eye] <;>
    simp only [s.zero,s.one,s.mul,s.add,s.neg,s.bar_i] <;> grind
def δ (i k:Bool):K:=if i=k then 1 else 0
theorem col_trace (a:U s) (j l:Bool):(col s (line s a) j l).tr=δ j l:=by
  have unit:=(special_unitary s a.val).mp a.property
  have aa:=congrArg M.a unit.2;have ab:=congrArg M.b unit.2
  have cc:=congrArg M.c unit.2;have dd:=congrArg M.d unit.2
  dsimp [dagger,M.prod,M.eye] at aa ab cc dd
  cases j <;> cases l <;> dsimp [col,line,eps,entry,δ,M.prod,M.tr] <;>
    simp only [s.zero,s.one,s.add,s.mul,s.neg] <;> grind
def rawEntry (i j k l:Bool) (a:U s):K:=entry (col s (line s a) j l) i k
theorem four_point (i j k l:Bool) (a:U s):
    rawEntry s i j k l a+rawEntry s i j k l (phaseFrame s*a)+rawEntry s i j k l (flipFrame s*a)+
      rawEntry s i j k l ((phaseFrame s*flipFrame s)*a)=2*δ i k*δ j l:=by
  let C:=line s a
  have map (g:U s):line s (g*a)=g.val.prod C:=(M.assoc ..)
  have test:=four_rotations s (col s C j l)
  rw [←col_rotated,←col_rotated,←col_rotated,←map,←map,←map] at test
  have tr:(col s C j l).tr=δ j l:=col_trace s a j l
  rw [tr] at test
  have e:=congrArg (fun X=>entry X i k) test
  cases i <;> cases k <;> dsimp [entry,M.add,M.scale,M.eye,δ] at e ⊢ <;> exact (by
    unfold rawEntry;dsimp [entry];dsimp only [C] at e;grind)
inductive BoundedPolynomial :(U s→K)→Prop where
  | constant (c:K):BoundedPolynomial (fun _=>c)
  | coeff (i j:Bool):BoundedPolynomial (fun g=>entry g.val i j)
  | add {f h}:BoundedPolynomial f→BoundedPolynomial h→BoundedPolynomial (fun x=>f x+h x)
  | mul {f h}:BoundedPolynomial f→BoundedPolynomial h→BoundedPolynomial (fun x=>f x*h x)
  | bar {f}:BoundedPolynomial f→BoundedPolynomial (fun x=>s.bar (f x))
  | shift {f}:BoundedPolynomial f→(g:U s)→BoundedPolynomial (fun x=>f (g*x))
/-- These are only identities on bounded matrix polynomials; no invariant
mean on all unbounded or nonmeasurable functions is assumed. -/
structure LinkHaar where
  integral:(U s→K)→K
  const:∀c,integral (fun _=>c)=c
  add:∀{f h},BoundedPolynomial s f→BoundedPolynomial s h→
    integral (fun x=>f x+h x)=integral f+integral h
  left:∀{f},BoundedPolynomial s f→∀g:U s,integral (fun x=>f (g*x))=integral f
theorem quadrature (M:LinkHaar s) {f:U s→K} (p:BoundedPolynomial s f) (n:K)
  (h:∀g,f g+f (phaseFrame s*g)+f (flipFrame s*g)+f ((phaseFrame s*flipFrame s)*g)=n):
    4*M.integral f=n:=by
  have eq:=congrArg M.integral (funext h)
  rw [M.add ((p.add (p.shift _)).add (p.shift _)) (p.shift _),M.add (p.add (p.shift _)) (p.shift _),
    M.add p (p.shift _),M.left p,M.left p,M.left p,M.const] at eq
  grind
theorem line_poly (i j:Bool):BoundedPolynomial s (fun a=>entry (line s a) i j):=by
  have negshift (f:U s→K) (h:BoundedPolynomial s f):BoundedPolynomial s (fun a=> -f a):=by
    have rep:(fun a=> -f a)=(fun a=> (-1:K)*f a):=funext fun _=>by grind
    rw [rep];exact (BoundedPolynomial.constant (-1:K)).mul h
  have coord (i j:Bool):BoundedPolynomial s (fun a=>entry a.val i j):=.coeff i j
  cases i <;> cases j
  · have eq:(fun a:U s=>entry (line s a) false false)=fun a=> -entry a.val false true:=by funext a;dsimp [line,entry,M.prod,eps];grind
    rw [eq];exact negshift _ (coord ..)
  · have eq:(fun a:U s=>entry (line s a) false true)=fun a=>entry a.val false false:=by funext a;dsimp [line,entry,M.prod,eps];grind
    rw [eq];exact coord ..
  · have eq:(fun a:U s=>entry (line s a) true false)=fun a=> -entry a.val true true:=by funext a;dsimp [line,entry,M.prod,eps];grind
    rw [eq];exact negshift _ (coord ..)
  · have eq:(fun a:U s=>entry (line s a) true true)=fun a=>entry a.val true false:=by funext a;dsimp [line,entry,M.prod,eps];grind
    rw [eq];exact coord ..
theorem reduced_density (M:LinkHaar s) (i j k l:Bool):
    4*M.integral (rawEntry s i j k l)=2*δ i k*δ j l:=by
  apply quadrature s M _ _ (four_point s i j k l)
  cases i <;> cases k <;>
    exact (line_poly s _ j).mul ((line_poly s _ l).bar)
#print axioms four_point
#print axioms reduced_density
end LQG.Kinematics.Matter
