import LQG.Geometry.MagneticPathExchange
/-! Direct path-local construction of every valence-bond dyad for a
2n-legged spin-half node, on genuine magnetic configurations. The
normalization of the adjacent-singlet seed is fixed by the same gates.
No inverse overlaps and no assumption of a nondegenerate pairing Gram. -/
namespace LQG.Geometry.HalfSpinShapeMatrixUnits
open Lean.Grind Std LQG.Geometry.MagneticPathExchange
variable {R:Type} [CommRing R]
abbrev Bits:=List Bool
abbrev Wf (R:Type):=Bits→R
def sign : Bool→Bool→R | false,true=>1 | true,false=> -1 | _,_=>0
def ket : Bits→R | []=>1 | [_]=>0 | a::b::t=>sign a b*ket t
def bra : Nat→Wf R→R
 | 0,f=>f []
 | n+1,f=>bra n (fun s=>f (false::true::s))-bra n (fun s=>f (true::false::s))
def chain : Nat→Nat→Wf R→Wf R
 | 0,_,f=>f
 | n+1,j,f=>fun s=>chain n (j+2) f s-chain n (j+2) f (swapAt j s)

theorem bra_eq (n:Nat) (f g:Wf R) (h:∀s,f s=g s):bra n f=bra n g := by rw [funext h]
theorem bra_zero (n:Nat):bra n (fun _=> (0:R))=0 := by
 induction n with |zero=>rfl |succ n ih=>simp only [bra,ih];grind
theorem bra_linear (n:Nat) (a b:R) (f g:Wf R):
 bra n (fun s=>a*f s+b*g s)=a*bra n f+b*bra n g := by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih=>
   simp only [bra]
   rw [ih (fun s=>f (false::true::s)) (fun s=>g (false::true::s)),
       ih (fun s=>f (true::false::s)) (fun s=>g (true::false::s))];grind

theorem true_kernel (n:Nat) (p t:Bits) (f:Wf R) (h:t.length=2*n):
 chain n p.length f (p++t)=ket t*bra n (fun s=>f (p++s)) := by
 induction n generalizing p t with
 | zero=>
   have z:t=[]:=List.length_eq_zero_iff.mp (by omega);subst t;simp [chain,bra,ket];grind
 | succ n ih=>
   cases t with
   | nil=>simp at h <;> omega
   | cons a t=>cases t with
    | nil=>simp at h <;> omega
    | cons b t=>
     have len:t.length=2*n:=by simp at h <;> omega
     have front (a b:Bool):chain n (p.length+2) f (p++a::b::t)=ket t*bra n (fun s=>f (p++a::b::s)):=by
       simpa only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,List.cons_append,List.nil_append] using ih (p++[a,b]) t len
     simp only [chain,at_prefix,front,ket,bra]
     cases a <;> cases b <;> simp only [sign] <;> grind

def pulse (n:Nat) (w v:List Nat) (f:Wf R) (s:Bits):R:=chain n 0 (fun t=>f (run v t)) (run w s)
theorem oriented (n:Nat) (w v:List Nat) (f:Wf R) (s:Bits) (len:s.length=2*n):
 pulse n w v f s=ket (run w s)*bra n (fun t=>f (run v t)) := by
 have q:=true_kernel n [] (run w s) (fun t=>f (run v t)) (by rw [run_len,len]);exact q

def delta (t s:Bits):R:=if s=t then 1 else 0
theorem coefficient (n:Nat) (t:Bits) (len:t.length=2*n):bra n (delta t)=ket (R:=R) t := by
 induction n generalizing t with
 | zero=>
   have h:t=[]:=List.length_eq_zero_iff.mp (by omega);rw [h];simp [bra,delta,ket]
 | succ n ih=>
   cases t with
   | nil=>simp at len <;> omega
   | cons a t=>cases t with
    | nil=>simp at len <;> omega
    | cons b t=>
     have l:t.length=2*n:=by simp at len <;> omega
     have e:=ih t l
     cases a <;> cases b <;> simp only [bra,ket,sign,delta,List.cons.injEq,
      Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,reduceCtorEq,true_and,false_and,
      and_true,and_false,ite_false,ite_true,bra_zero] <;> first | exact e | (unfold delta at e;grind)

theorem routed (v:List Nat) (x t:Bits):run v x=t ↔ x=run v.reverse t := by
 constructor
 · intro e;rw [←e,undo]
 · intro e;rw [e];simpa using undo v.reverse t

/-- The raw matrix element is a product of two independent signed-valence
bond wavefunctions, with normalization 2^n relative to unit dyads. -/
theorem matrix_unit (n:Nat) (w v:List Nat) (s t:Bits) (hs:s.length=2*n) (ht:t.length=2*n):
 pulse n w v (delta (R:=R) t) s=ket (run w s)*ket (run v.reverse t) := by
 rw [oriented _ _ _ _ _ hs]
 have e:(fun x=>delta (R:=R) t (run v x))=delta (run v.reverse t):=by
    funext x;simp only [delta,routed]
 rw [e,coefficient _ _ (by rw [run_len,ht])]
#print axioms true_kernel
#print axioms matrix_unit
end LQG.Geometry.HalfSpinShapeMatrixUnits
