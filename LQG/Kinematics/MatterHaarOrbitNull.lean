import LQG.Kinematics.ClosedCarrierDeckGroup
/-! A closed stabilizer with an explicitly infinite conjugacy orbit has
zero normalized Haar mass. The reduction uses only finite unions of
Borel fibers; no cardinal-counting interpretation of continuum Haar
measure and no limiting density at a singular conjugacy class. -/
namespace LQG.Kinematics.Matter.OrbitMeasure
open ClosedCarrier ClosedCarrier.Laws Lean.Grind
universe u v
variable {G:Type u} [One G] [Mul G] [Inv G] [Laws G]
variable {R:Type v} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def orbit (a h:G):G:=h*a*h⁻¹
def stabilizer (a:G) (h:G):Prop:=orbit a h=a
theorem stays (a h:G):stabilizer a h ↔ h*a=a*h:=by
  constructor
  · intro e;have eq:=congrArg (fun v=>v*h) e
    simpa only [orbit,assoc,inverseL,unitR] using eq
  · intro e;unfold stabilizer orbit;rw [e,assoc,inverseR,unitR]
def left (g:G) (P:G→Prop) (x:G):Prop:=P (g⁻¹*x)
theorem orbit_mul (a g h:G):orbit a (g*h)=orbit (orbit a h) g:=by
  unfold orbit;simp only [inv_mul,assoc]
theorem left_stabilizer (a g x:G):left g (stabilizer a) x ↔ orbit a x=orbit a g:=by
  change orbit a (g⁻¹*x)=a ↔ orbit a x=orbit a g
  constructor
  · intro e
    simpa only [←orbit_mul,inv_right] using congrArg (fun q=>orbit q g) e
  · intro e;rw [orbit_mul,e,←orbit_mul,inverseL];unfold orbit;rw [unitL,inv_unit,unitR]
def copies (a:R):Nat→R
  | 0=>0
  | n+1=>copies a n+a
def ArchBound (R:Type v) [Field R] [LE R]:Prop:=∀a:R,(∀n,copies a n≤1)→a≤0
structure FiniteBorel (G:Type u) [One G] [Mul G] [Inv G] (R:Type v) [Field R] [LE R] where
  meas:(G→Prop)→Prop
  mass:(G→Prop)→R
  zero:mass (fun _=>False)=0
  full:mass (fun _=>True)=1
  empty:meas (fun _=>False)
  shift:∀g P,meas P→meas (left g P)
  invariant:∀g P,meas P→mass (left g P)=mass P
  join:∀P Q,meas P→meas Q→meas (fun x=>P x ∨ Q x)
  mono:∀P Q,(∀x,P x→Q x)→mass P≤mass Q
  additive:∀P Q,meas P→meas Q→(∀x,P x→Q x→False)→
    mass (fun x=>P x ∨ Q x)=mass P+mass Q
variable (μ:FiniteBorel G R)
def first (P:Nat→G→Prop):Nat→G→Prop
  | 0,_=>False
  | n+1,x=>first P n x ∨ P n x
theorem which {P:Nat→G→Prop} {n:Nat} {x:G} (w:first P n x):∃j,j<n ∧ P j x:=by
  induction n with
  | zero=>exact False.elim w
  | succ n ih=>rcases w with old|new
               · obtain ⟨j,h,p⟩:=ih old;exact ⟨j,by omega,p⟩
               · exact ⟨n,by omega,new⟩
theorem disjoint_count (P:Nat→G→Prop) (a:R) (m:∀j,μ.meas (P j))
    (each:∀j,μ.mass (P j)=a) (sep:∀j k,j≠k→∀x,P j x→P k x→False)
    (n:Nat): μ.meas (first P n) ∧ μ.mass (first P n)=copies a n:=by
  induction n with
  | zero=>exact ⟨μ.empty,μ.zero⟩
  | succ n ih=>
    refine ⟨μ.join _ _ ih.1 (m n),?_⟩
    have eq:=μ.additive (first P n) (P n) ih.1 (m n) (by
      intro x l r;obtain ⟨j,jl,w⟩:=which l;exact sep j n (by omega) x w r)
    rw [ih.2,each] at eq;exact eq
theorem stabilizer_bound (a:G) (meas:μ.meas (stabilizer a)) (r:Nat→G)
    (sep:∀j k,orbit a (r j)=orbit a (r k)→j=k) (n:Nat):copies (μ.mass (stabilizer a)) n≤1:=by
  let P:=fun n=>left (r n) (stabilizer a)
  have separated (j k:Nat) (h:j≠k) (x:G) (l:P j x) (w:P k x):False:=
    h (sep j k (((left_stabilizer a (r j) x).mp l).symm.trans ((left_stabilizer a (r k) x).mp w)))
  have total:=(disjoint_count μ P (μ.mass (stabilizer a)) (fun j=>μ.shift _ _ meas)
    (fun j=>μ.invariant _ _ meas) separated n).2
  rw [←total,←μ.full];exact μ.mono _ _ (fun _ _=>True.intro)
theorem stabilizer_null (arch:ArchBound R) (a:G) (meas:μ.meas (stabilizer a)) (r:Nat→G)
    (sep:∀j k,orbit a (r j)=orbit a (r k)→j=k):μ.mass (stabilizer a)=0:=by
  have upper:=arch _ (stabilizer_bound μ a meas r sep)
  have lower:=μ.mono (fun _=>False) (stabilizer a) (fun _ h=>False.elim h);rw [μ.zero] at lower
  grind
#print axioms stabilizer_bound
#print axioms stabilizer_null
end LQG.Kinematics.Matter.OrbitMeasure
