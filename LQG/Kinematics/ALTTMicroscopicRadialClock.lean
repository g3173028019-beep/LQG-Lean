import Std.Tactic
/-! Spectral atoms for the microscopic positive Hamiltonian reconstructed
from genuinely ordered SU(2) subedges at several physical times.
Finite Fourier measures below certify the contraction loss and the
m-particle convolution before passage to the continuous radial law. -/
namespace LQG.Kinematics.TTRadialClock
open Lean.Grind
variable {R:Type}[CommRing R]
@[ext] structure C (R:Type) where
  re:R
  im:R
def C.zero:C R:=⟨0,0⟩
def C.one:C R:=⟨1,0⟩
def C.add (a b:C R):C R:=⟨a.re+b.re,a.im+b.im⟩
def C.sub (a b:C R):C R:=⟨a.re-b.re,a.im-b.im⟩
def C.mul (a b:C R):C R:=⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def C.scale (w:R)(p:C R):C R:=⟨w*p.re,w*p.im⟩
def C.dot (p q:C R):R:=p.re*q.re+p.im*q.im
def C.norm (p:C R):R:=p.dot p
structure Atom (R:Type) where
  w:R
  z:C R
def mass:List (Atom R)→R
 | []=>0
 | a::l=>a.w+mass l
def m2:List (Atom R)→R
 | []=>0
 | a::l=>a.w*a.z.norm+m2 l
def ch:List (Atom R)→C R
 | []=>C.zero
 | a::l=>(C.scale a.w a.z).add (ch l)
def around (a:C R):List (Atom R)→R
 | []=>0
 | b::l=>b.w*(a.sub b.z).norm+around a l
def separated:List (Atom R)→R
 | []=>0
 | a::l=>a.w*around a.z l+separated l
theorem distance_sum (a:C R)(l:List (Atom R)):
 around a l=mass l*a.norm+m2 l-2*a.dot (ch l):=by
 induction l with
 | nil=>dsimp [around,mass,m2,ch,C.zero,C.dot];grind
 | cons b l ih=>dsimp [around,mass,m2,ch];rw [ih];dsimp [C.norm,C.dot,C.sub,C.add,C.scale];grind
theorem clock_spread (l:List (Atom R)):
 mass l*m2 l-(ch l).norm=separated l:=by
 induction l with
 | nil=>dsimp [mass,m2,ch,separated,C.norm,C.dot,C.zero];grind
 | cons a l ih=>dsimp [mass,m2,ch,separated];rw [distance_sum];dsimp [C.norm,C.dot,C.add,C.scale] at *;grind
def combine (a b:Atom R):Atom R:=⟨a.w*b.w,a.z.mul b.z⟩
theorem ch_append (l r:List (Atom R)) :
 ch (l++r)=(ch l).add (ch r):=by
 induction l with
 | nil=>dsimp [ch,C.zero,C.add];apply C.ext <;> dsimp <;> grind
 | cons a l ih=>simp only [List.cons_append,ch,ih];apply C.ext <;>dsimp [C.add] <;> grind
theorem ch_shift (a:Atom R)(l:List (Atom R)):
 ch (l.map (combine a))=(C.scale a.w a.z).mul (ch l):=by
 induction l with
 | nil=>change C.zero=(C.scale a.w a.z).mul C.zero;apply C.ext <;> dsimp [C.zero,C.scale,C.mul] <;> grind
 | cons b l ih=>simp only [List.map_cons,ch,ih];apply C.ext <;>dsimp [combine,C.scale,C.mul,C.add] <;> grind
def conv (l r:List (Atom R)):List (Atom R):=l.flatMap (fun a=>r.map (combine a))
theorem ch_conv (l r:List (Atom R)):ch (conv l r)=(ch l).mul (ch r):=by
 induction l with
 | nil=>change C.zero=C.zero.mul (ch r);apply C.ext <;> dsimp [C.zero,C.mul] <;> grind
 | cons a l ih=>
   change ch ((r.map (combine a))++(conv l r))=_
   rw [ch_append,ch_shift,ih]
   apply C.ext <;> dsimp [ch,C.mul,C.add,C.scale] <;> grind
def law (l:List (Atom R)):Nat→List (Atom R)
 | 0=>[⟨1,C.one⟩]
 | n+1=>conv l (law l n)
def pow (z:C R):Nat→C R
 | 0=>C.one
 | n+1=>z.mul (pow z n)
theorem physical_convolution (l:List (Atom R))(n:Nat):
 ch (law l n)=pow (ch l) n:=by
 induction n with
 | zero=>dsimp [law,pow,ch,C.one,C.zero,C.add,C.scale];apply C.ext <;>dsimp <;>grind
 | succ n ih=>simp only [law,pow,ch_conv,ih]
#print axioms clock_spread
#print axioms physical_convolution
end LQG.Kinematics.TTRadialClock
