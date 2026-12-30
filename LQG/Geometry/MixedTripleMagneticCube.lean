import LQG.Geometry.MixedLegMagneticCasimir
import LQG.Geometry.MixedTripleMagneticArms
/-! Full microscopic 1/2,1/2,j block: the cubic relation for
the actual signed grasp and its local absolute-value spectrum.
The third spin is an unbounded Schwinger representation, not a table. -/
namespace LQG.Geometry.MixedTripleMagneticCube
open Lean.Grind Std LQG.Geometry.MixedLegMagneticCasimir LQG.Geometry.MixedTripleMagneticArms
variable {R:Type} [CommRing R]
def sc (r:R) (f:Wave R):Wave R:=fun p q=>r*f p q
theorem ex (r:R) (f:Wave R):E (sc r f)=sc r (E f):=by
 funext p q;cases p <;>simp only [E,sc] <;> grind
theorem fx (r:R) (f:Wave R):F (sc r f)=sc r (F f):=by
 funext p q;cases q <;>simp only [F,sc] <;> grind
theorem xs (r:R) (f:Wave R):X (sc r f)=sc r (X f):=by funext p q;simp only [X,ex,fx,sc];grind
theorem ys (i r:R) (f:Wave R):Y i (sc r f)=sc r (Y i f):=by funext p q;simp only [Y,ex,fx,sc];grind
theorem zs (r:R) (f:Wave R):Z (sc r f)=sc r (Z f):=by funext p q;simp only [Z,sc];grind
structure Packet (R:Type) where
 s:Wave R
 x:Wave R
 y:Wave R
 z:Wave R
def row (i:R) (w:Packet R):Wave R:=fun p q=>X w.x p q+Y i w.y p q+Z w.z p q
def op (i:R) (w:Packet R):Packet R:=⟨sc (2*i) (row i w),sc (-2*i) (X w.s),sc (-2*i) (Y i w.s),sc (-2*i) (Z w.s)⟩
def c4 (w:Packet R):Packet R:=⟨sc 4 (C w.s),sc 4 (C w.x),sc 4 (C w.y),sc 4 (C w.z)⟩
theorem active (i:R) (ii:i*i= -1) (w:Packet R):
 (op i (op i w)).s=sc 4 (C w.s):=by
 funext p q;have h:=car i ii w.s p q
 simp only [op,sc,row,xs,ys,zs] at *;grind
theorem cube (i:R) (ii:i*i= -1) (w:Packet R):
 op i (op i (op i w))=c4 (op i w):=by
 have A:=active i ii (op i w);have B:=active i ii w
 have T (r:R) (f:Wave R):sc (-2*i) (sc 4 (C f))=sc 4 (C (sc (-2*i) f)):=by funext p q;simp only [sc,C];grind
 have xx:(op i (op i (op i w))).x=(c4 (op i w)).x:=by change sc (-2*i) (X (op i (op i w)).s)=_;rw [B,xs,xC];exact T 0 _
 have yy:(op i (op i (op i w))).y=(c4 (op i w)).y:=by change sc (-2*i) (Y i (op i (op i w)).s)=_;rw [B,ys,yC];exact T 0 _
 have zz:(op i (op i (op i w))).z=(c4 (op i w)).z:=by change sc (-2*i) (Z (op i (op i w)).s)=_;rw [B,zs,zC];exact T 0 _
 cases H:op i (op i (op i w));cases J:c4 (op i w);rw [H,J] at xx yy zz
 change (op i (op i (op i w))).s=(c4 (op i w)).s at A;rw [H,J] at A;grind
def view (i:R) (w:Packet R) (p q:Nat):Row R:=sheet i (w.s p q) (w.x p q) (w.y p q) (w.z p q)
def raw (i:R) (f:Nat→Nat→Row R) (p q:Nat):Row R:=fun a b=>
 arm i .x (fun u v=>X (fun r s=>f r s u v) p q) a b+
 arm i .y (fun u v=>Y i (fun r s=>f r s u v) p q) a b+
 arm i .z (fun u v=>Z (fun r s=>f r s u v) p q) a b
theorem measured (i:R) (ii:i*i= -1) (w:Packet R) (p q:Nat):
 raw i (view i w) p q=view i (op i w) p q:=by
 have exw (a b:Bool):E (fun r s=>view i w r s a b) p q=sheet i (E w.s p q) (E w.x p q) (E w.y p q) (E w.z p q) a b:=by
   cases p <;> simp only [E,view,sheet];all_goals grind
 have fxw (a b:Bool):F (fun r s=>view i w r s a b) p q=sheet i (F w.s p q) (F w.x p q) (F w.y p q) (F w.z p q) a b:=by
   cases q <;> simp only [F,view,sheet];all_goals grind
 have ax:(fun a b=>X (fun r s=>view i w r s a b) p q)=sheet i (X w.s p q) (X w.x p q) (X w.y p q) (X w.z p q):=by
   funext a b;simp only [X,exw,fxw,sheet];grind
 have ay:(fun a b=>Y i (fun r s=>view i w r s a b) p q)=sheet i (Y i w.s p q) (Y i w.x p q) (Y i w.y p q) (Y i w.z p q):=by
   funext a b;simp only [Y,exw,fxw,sheet];grind
 have az:(fun a b=>Z (fun r s=>view i w r s a b) p q)=sheet i (Z w.s p q) (Z w.x p q) (Z w.y p q) (Z w.z p q):=by
   funext a b;simp only [Z,view,sheet];grind
 funext a b;simp only [raw];rw [ax,ay,az,x i ii,y i ii,z i ii];simp only [view,op,sc,row,sheet];grind
#print axioms measured
#print axioms cube
end LQG.Geometry.MixedTripleMagneticCube
