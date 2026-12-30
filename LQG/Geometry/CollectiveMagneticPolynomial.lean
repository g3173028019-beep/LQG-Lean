import LQG.Geometry.NamedMagneticPauli
import LQG.Geometry.CutBondCrossings
/-! Noncommutative ordered polynomials in genuine constituent spin
matrices, evaluated against the full magnetic singlet projector at any
finite valence. Repeated insertions on the same constituent rotate the
same spinor in operator order; distinct constituents remain independent.
Hafnians are an output of the magnetic contraction theorem. -/
namespace LQG.Geometry.CollectiveMagneticPolynomial
open Lean.Grind
open LQG.Geometry.NamedMagneticPauli LQG.Geometry.PhysicalPauliPermutations
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.LabeledMagneticFunctional
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.MarkedMagneticRead
open LQG.Geometry.SubsetFluxCasimir LQG.Geometry.CutBondCrossings
variable {R A:Type} [CommRing R] [DecidableEq A]

inductive Op (A R:Type) where
  | id | atSite (a:A) (k:Axis) | add (p q:Op A R) | smul (c:R) (p:Op A R) | comp (p q:Op A R)
def mix (a b:R) (f h:Wf A R) : Wf A R := fun s=>a*f s+b*h s
def supported (g:List A) : Op A R→Prop
  | .id=>True | .atSite a _=>a∈g | .add p q | .comp p q=>supported g p ∧ supported g q
  | .smul _ p=>supported g p
def eval (i:R) : Op A R→Wf A R→Wf A R
  | .id,f=>f | .atSite a k,f=>one i a k f
  | .add p q,f=>fun s=>eval i p f s+eval i q f s
  | .smul c p,f=>fun s=>c*eval i p f s
  | .comp p q,f=>eval i p (eval i q f)

/-- Readout on rotated product spinors. In p∘q, q first rotates the
input ket; p acts on the resulting spinors, including all same-site
collisions. Under a sum, the continuation branches linearly. -/
def val (i:R) : Op A R→((A→Spinor R)→R)→(A→Spinor R)→R
  | .id,F,z=>F z | .atSite a k,F,z=>F (rotate i a k z)
  | .add p q,F,z=>val i p F z+val i q F z
  | .smul c p,F,z=>c*val i p F z
  | .comp p q,F,z=>val i q (fun y=>val i p F y) z

theorem eval_lin (i:R) (p:Op A R) (a b:R) (f h:Wf A R) :
    eval i p (mix a b f h)=mix a b (eval i p f) (eval i p h) := by
  induction p generalizing f h with
  | id=>rfl
  | atSite x k=>exact one_lin i x k a b f h
  | add p q ip iq=>funext s;simp only [eval,ip,iq,mix];grind
  | smul c p ih=>funext s;simp only [eval,ih,mix];grind
  | comp p q ip iq=>simp only [eval,iq,ip]

def Linearity (F:Wf A R→R) := ∀a b f h,F (mix a b f h)=a*F f+b*F h

theorem linear_add (F:Wf A R→R) (hF:Linearity F) (f h:Wf A R) :
    F (fun s=>f s+h s)=F f+F h := by
  have e:mix 1 1 f h=fun s=>f s+h s:=by funext s;unfold mix;grind
  have hi:=hF 1 1 f h;rw [e] at hi;grind
theorem linear_smul (F:Wf A R→R) (hF:Linearity F) (c:R) (f:Wf A R) :
    F (fun s=>c*f s)=c*F f := by
  have e:mix c 0 f f=fun s=>c*f s:=by funext s;unfold mix;grind
  have h:=hF c 0 f f;rw [e] at h;grind

theorem telescope (i:R) (g:List A) (hd:g.Nodup) (p:Op A R) (hp:supported g p)
    (F:Wf A R→R) (hF:Linearity F) (z:A→Spinor R) :
    F (eval i p (waveOn g z))=val i p (fun w=>F (waveOn g w)) z := by
  induction p generalizing F z with
  | id=>rfl
  | atSite x k=>simp only [eval,val,actual_site i g hd x hp]
  | add p q ip iq=>simp only [eval,val,linear_add F hF,ip hp.1 F hF,iq hp.2 F hF]
  | smul c p ih=>simp only [eval,val,linear_smul F hF,ih hp F hF]
  | comp p q ip iq=>
    let G:Wf A R→R:=fun f=>F (eval i p f)
    have hG:Linearity G:=by intro a b f h;dsimp [G];rw [eval_lin,hF]
    have h:=iq hp.2 G hG z
    have e:(fun w=>G (waveOn g w))=fun w=>val i p (fun y=>F (waveOn g y)) w:=by
      funext w;exact ip hp.1 F hF w
    rw [e] at h;exact h

/-- Full projector readout of any ordered polynomial. Scalar Casimirs and
invariant oriented triple sums commute with projection; an uncontracted
one-axis insertion here is the *one-sided* matrix amplitude. -/
theorem true_hafnian (i:R) (n:Nat) (g:List A) (hd:g.Nodup) (p:Op A R) (hp:supported g p)
    (u z:A→Spinor R) :
    fullRead n g u (eval i p (waveOn g z))=
      val i p (fun w=>haf bondW n (polars u w g)) z := by
  have h:=telescope i g hd p hp (fullRead n g u) (fun a b f k=>full_linear n g u a b f k) z
  rw [show (fun w=>fullRead n g u (waveOn g w))=fun w=>haf bondW n (polars u w g) by
      funext w;rw [read_pure n g hd,raw_haf];rfl] at h
  exact h

#print axioms true_hafnian
end LQG.Geometry.CollectiveMagneticPolynomial
