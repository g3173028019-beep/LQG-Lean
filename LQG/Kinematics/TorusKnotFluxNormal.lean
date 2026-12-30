import LQG.Kinematics.RationalSurfaceJets
import LQG.Kinematics.TorusKnotRationalAtlas
/-! At EVERY phase of every coprime torus winding graph at least one of
two explicit ambient screens cuts the graph transversely. There is no
generic-embedding or arbitrarily-prescribed tangent input. The local
parameter is s=tan(angle/2), so the signed speed is twice the winding.
The squared equation for the whole knot would have zero derivative. -/
namespace LQG.Kinematics.Trefoil.TorusKnot
open Lean.Grind RationalContacts ClosedCarrier ClosedCarrier.Laws
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def rateNat:Nat→R
  | 0=>0
  | n+1=>2+rateNat n
def rate:Int→R
  | .ofNat n=>rateNat n
  | .negSucc n=> -(rateNat (n+1))
theorem rate_positive (n:Nat):0<rateNat (R:=R) (n+1):=by
  induction n with
  | zero=>change 0<(2:R)+0;grind
  | succ n ih=>change 0<2+rateNat (n+1);grind
theorem rate_nonzero {n:Int} (ne:n≠0):rate (R:=R) n≠0:=by
  cases n with
  | ofNat n=>cases n with
    | zero=>contradiction
    | succ n=>have h:=rate_positive (R:=R) n;change rateNat (n+1)≠0;grind
  | negSucc n=>have p:=rate_positive (R:=R) n;change -(rateNat (n+1):R)≠0;grind
private theorem recenter {f:R→R} {a b c d:R} (J:Jet f a b) (e:a=c) (g:b=d):Jet f c d:=by simpa only [←e,←g] using J
private theorem base_step:Jet (fun x:R=>(base x).val.re) 1 0 ∧ Jet (fun x:R=>(base x).val.im) 0 2:=by
  let d:=fun x:R=>(1+x*x)⁻¹
  have nz (x:R):1+x*x≠0:=by have q:=OrderedRing.sq_nonneg (a:=x);grind
  have good:Rational d:=((Jet.C 1).add (Jet.X.mul Jet.X)).inv nz
  constructor
  · refine ⟨fun x=> -2*d x,(Jet.C (-2)).mul good,?_⟩
    intro x;have h:=Field.mul_inv_cancel (nz x);change (1-x*x)*(1+x*x)⁻¹=1+0*x+x*x*(-2*(1+x*x)⁻¹);grind
  · refine ⟨fun x=> -2*x*d x,((Jet.C (-2)).mul Jet.X).mul good,?_⟩
    intro x;have h:=Field.mul_inv_cancel (nz x);change 2*x*(1+x*x)⁻¹=0+2*x+x*x*(-2*x*(1+x*x)⁻¹);grind
theorem power_step_jet (n:Nat):
    Jet (fun x:R=>(rawNat (base x).val n).re) 1 0 ∧
    Jet (fun x:R=>(rawNat (base x).val n).im) 0 (rateNat n):=by
  induction n with
  | zero=>exact ⟨Jet.const 1,Jet.const 0⟩
  | succ n ih=>
    obtain ⟨r,i⟩:=base_step (R:=R)
    have A:=(r.prod ih.1).sub (i.prod ih.2)
    have B:=(r.prod ih.2).plus (i.prod ih.1)
    exact ⟨recenter A (by grind) (by grind),recenter B (by grind) (by dsimp only [rateNat];grind)⟩
theorem signed_jet (z:Int):Jet (fun x:R=>(rawInt (base x).val z).im) 0 (rate z):=by
  cases z with
  | ofNat n=>exact (power_step_jet n).2
  | negSucc n=>exact recenter (power_step_jet (R:=R) (n+1)).2.neg (by grind) rfl

def coord (pick:Bool) {T:Type _} (v:T×T):T:=if pick then v.2 else v.1
def nzTurn (s:Slope):Bool:=if s.first=0 then true else false
def slopeOf (s:Slope) (pick:Bool):Int:=coord pick (s.first,s.second)
theorem chosen_nonzero (s:Slope):slopeOf s (nzTurn s)≠0:=by
  by_cases h:s.first=0
  · simp only [nzTurn,h,if_true,slopeOf,coord];have k:=s.primitive;intro n;rw [h,n] at k;omega
  · simpa [nzTurn,h,slopeOf,coord]
/-- For pick=false this is a positive multiple of the vertical affine
plane A.re*y−A.im*x. For pick=true its numerator is
A.re*(|p|²−1)-2*A.im*z, a sphere (or a plane). Both are globally
regular functions on R³; orientation uses the indicated numerator. -/
def screen (pick:Bool) (l r:R) (A:Phase R) (p:Space R):R:=
  (A.val.bar.mul (coord pick (decode l r p))).im
theorem screen_trace {l r:R} (h:Radii l r) (s:Slope) (b:Bool) (t:Phase R) (x:R):
    screen b l r (coord b (winding s t)) (spacePoint s l r (t*base x))=
      (rawInt (base x).val (slopeOf s b)).im:=by
  unfold screen spacePoint;rw [read_phase h]
  have read (m:Int):(deckPower t m).val.bar.mul (deckPower (t*base x) m).val=(rawInt (base x).val m):=by
    rw [power_product,←value_int];exact congrArg Subtype.val (inv_left (deckPower t m) (deckPower (base x) m))
  cases b
  · exact congrArg Z.im (read s.first)
  · exact congrArg Z.im (read s.second)
theorem every_point_transverse {l r:R} (h:Radii l r) (s:Slope) (t:Phase R):
    ∃b:Bool,Jet (fun x:R=>screen b l r (coord b (winding s t)) (spacePoint s l r (t*base x)))
      0 (rate (slopeOf s b)) ∧ rate (R:=R) (slopeOf s b)≠0:=by
  refine ⟨nzTurn s,?_,rate_nonzero (chosen_nonzero s)⟩
  have f:=funext (screen_trace h s (nzTurn s) t)
  rw [f];exact signed_jet _
#print axioms screen_trace
#print axioms every_point_transverse
end LQG.Kinematics.Trefoil.TorusKnot
