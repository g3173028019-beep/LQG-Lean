import Std.Tactic
/-! Four distinguishable spin-1/2 matter slots at one marked point.
For the triaxial left-invariant SU(2) spatial metric the true spin
little group at that point is Q_8. Its two diagonal-tensor Pauli
generators give a four-dimensional invariant fibre; the fundamental
z and real quarter rotations in the round little group force two
further independent constraints. No spin truncation or numerical
test is used. -/
namespace LQG.Kinematics.KS.MagneticFour
structure Word where
 a:Bool
 b:Bool
 c:Bool
 d:Bool
 deriving DecidableEq, Repr
def bar (w:Word):Word:=⟨!w.a,!w.b,!w.c,!w.d⟩
def odd (w:Word):Bool:=Bool.xor (Bool.xor w.a w.b) (Bool.xor w.c w.d)
def gaugeBit (a b:Bool):Bool:=Bool.xor a b
def anchor (b c:Bool):Word:=⟨false,b,c,Bool.xor b c⟩
def first (w:Word):Bool:=gaugeBit w.a w.b
def second (w:Word):Bool:=gaugeBit w.a w.c
theorem anchor_data (b c:Bool):
 odd (anchor b c)=false ∧ first (anchor b c)=b ∧ second (anchor b c)=c:=by
 cases b <;> cases c <;> decide
theorem orbit_data (w:Word):
 odd (bar w)=odd w ∧ first (bar w)=first w ∧ second (bar w)=second w ∧
 (odd w=false → anchor (first w) (second w)=w ∨ anchor (first w) (second w)=bar w):=by
 obtain ⟨a,b,c,d⟩:=w
 cases a <;> cases b <;> cases c <;> cases d <;> decide
def synth {R}[OfNat R 0] (q:Bool→Bool→R)(w:Word):R:=
 if odd w then 0 else q (first w) (second w)
def read {R} (F:Word→R)(b c:Bool):R:=F (anchor b c)
theorem read_synth {R}[OfNat R 0](q:Bool→Bool→R):read (synth q)=q:=by
 funext b c
 obtain ⟨h,i,j⟩:=anchor_data b c
 simp [read,synth,h,i,j]
theorem synth_injective {R}[OfNat R 0](p q:Bool→Bool→R)(h:synth p=synth q):p=q:=by
 have a:=congrArg (fun x=>read x) h
 simpa only [read_synth] using a
def xAction {R}(F:Word→R)(w:Word):R:=F (bar w)
def zAction {R}[Neg R](F:Word→R)(w:Word):R:=if odd w then -F w else F w
/-- These are the actual actions of (iσ₁)^⊗4 and (iσ₃)^⊗4;
the scalar i^4 is +1. -/
def quaternionInvariant {R}[Neg R](F:Word→R):Prop:=xAction F=F ∧ zAction F=F
theorem synth_fixed {R}[Lean.Grind.CommRing R](q:Bool→Bool→R):
 quaternionInvariant (synth q):=by
 constructor
 · funext w
   obtain ⟨a,b,c,-⟩:=orbit_data w
   simp [xAction,synth,a,b,c]
 · funext w
   cases h:odd w <;> simp [zAction,synth,h] <;> grind
theorem all_quaternion {R}[Lean.Grind.CommRing R](oddChar:∀x:R,-x=x→x=0)
 (F:Word→R)(h:quaternionInvariant F):synth (read F)=F:=by
 funext w
 obtain ⟨hx,hz⟩:=h
 obtain ⟨_,_,_,branches⟩:=orbit_data w
 have x:=congrFun hx w
 change F (bar w)=F w at x
 have z:=congrFun hz w
 cases hodd:odd w with
 | true =>
   have zero:=oddChar (F w) (by simpa [zAction,hodd] using z)
   simp [synth,hodd,zero]
 | false =>
   rcases branches hodd with direct|flipped
   · simp [synth,read,hodd,direct]
   · simp [synth,read,hodd,flipped,x]
def sumBits {R}[Add R](f:Bool→R):R:=f false+f true
def sumWords {R}[Add R](f:Word→R):R:=
 sumBits fun a=>sumBits fun b=>sumBits fun c=>sumBits fun d=>f ⟨a,b,c,d⟩
/-- Four times the 0000 output component of the determinant-one
real Hadamard rotation: its first row is (+1,+1)/sqrt(2). -/
theorem physical_hadamard_row {R}[Lean.Grind.CommRing R](q:Bool→Bool→R):
 sumWords (synth q)=2*(q false false+q false true+q true false+q true true):=by
 simp [sumWords,sumBits,synth,odd,first,second,gaugeBit,Bool.xor]
 grind
/-- In SU(2) first use diag(exp(iπ/4),exp(-iπ/4)):
the 0000 component has eigenvalue -1. The real Hadamard rotation
then gives a second independent constraint by its genuine 0000 row. -/
theorem round_necessary {R}[Lean.Grind.Field R](two:(2:R)≠0)
 (q:Bool→Bool→R)(zrot:-q false false=q false false)
 (hrot:sumWords (synth q)=4*q false false):
 q false false=0 ∧ q false true+q true false+q true true=0:=by
 have inv:=Lean.Grind.Field.mul_inv_cancel two
 have a:=congrArg (fun x:R=>x*(2:R)⁻¹) zrot
 have b:=congrArg (fun x:R=>x*(2:R)⁻¹) hrot
 rw [physical_hadamard_row] at b
 grind
#print axioms all_quaternion
#print axioms physical_hadamard_row
#print axioms round_necessary
end LQG.Kinematics.KS.MagneticFour
