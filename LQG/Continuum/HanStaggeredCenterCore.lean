import Std
/-! Exact staggered centre on the parity quotient of an actual periodic
four-box: only the first three periods must be even. Temporal length
and wrap do not enter the tag. Four boundary links of every elementary
square have odd tag charge, even at the physical spatial seams.
The rectangular flux counts occurrences including repeated links. -/
namespace LQG.Continuum.HanStaggered
structure Bits where
 x : Bool
 y : Bool
 z : Bool
  deriving DecidableEq
def par (n : Nat) : Bool := decide (n%2=1)
theorem succ_par (n : Nat):par (n+1) = !(par n):=by
 unfold par;by_cases h:n%2=1 <;> simp [h] <;> omega
def plus (i:Fin 4)(s:Bits):Bits :=
 if i=0 then ⟨!s.x,s.y,s.z⟩ else if i=1 then ⟨s.x,!s.y,s.z⟩
 else if i=2 then ⟨s.x,s.y,!s.z⟩ else s
def tag (s:Bits)(j:Fin 4):Bool :=
 if j=0 then false else if j=1 then s.x else if j=2 then s.x ^^ s.y else s.x ^^ s.y ^^ s.z
def hit (s:Bits)(i j:Fin 4):Nat :=
 (tag s i).toNat+(tag (plus i s) j).toNat+(tag (plus j s) i).toNat+(tag s j).toNat
theorem odd_square (s:Bits)(i j:Fin 4)(ne:i≠j):par (hit s i j)=true:=by
 rcases s with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide +revert
theorem wrap {N k:Nat}(p:0<N)(h:k<2*N):
 par ((k+1)%(2*N))= !(par k):=by
 by_cases e:k+1=2*N
 · rw [e,Nat.mod_self];unfold par;simp;omega
 · rw [Nat.mod_eq_of_lt (by omega)];exact succ_par k

structure Point (X Y Z T:Nat) where
 x : Fin (2*X)
 y : Fin (2*Y)
 z : Fin (2*Z)
 t : Fin T
def inc {n:Nat}(x:Fin n):Fin n:=⟨(x.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩
def advance {X Y Z T:Nat}(p:Point X Y Z T)(i:Fin 4):Point X Y Z T:=
 if i=0 then {p with x:=inc p.x} else if i=1 then {p with y:=inc p.y}
 else if i=2 then {p with z:=inc p.z} else {p with t:=inc p.t}
def bits {X Y Z T:Nat}(p:Point X Y Z T):Bits:=⟨par p.x.val,par p.y.val,par p.z.val⟩
theorem mesh_step {X Y Z T:Nat}(p:Point X Y Z T)(i:Fin 4):
 bits (advance p i)=plus i (bits p):=by
 have xx:=p.x.isLt;have yy:=p.y.isLt;have zz:=p.z.isLt
 have hx:=wrap (N:=X) (by omega) xx;have hy:=wrap (N:=Y) (by omega) yy
 have hz:=wrap (N:=Z) (by omega) zz
 by_cases a:i=0 <;> by_cases b:i=1 <;> by_cases c:i=2 <;>
   simp [advance,plus,bits,inc,a,b,c,hx,hy,hz]
theorem on_mesh {X Y Z T:Nat}(p:Point X Y Z T)(i j:Fin 4)(ne:i≠j):
 par ((tag (bits p) i).toNat+(tag (bits (advance p i)) j).toNat+
      (tag (bits (advance p j)) i).toNat+(tag (bits p) j).toNat)=true:=by
 simpa only [mesh_step,hit] using odd_square (bits p) i j ne

/-- Iteration projects the full rectangle, including arbitrarily many
wraps around periodic sides, to its exact centre phase. -/
def edge (i:Fin 4)(s:Bits×Bool):Bits×Bool:=(plus i s.1,s.2 ^^ tag s.1 i)
theorem edge_twice (i:Fin 4)(s:Bits×Bool):edge i (edge i s)=s:=by
 rcases s with ⟨⟨a,b,c⟩,d⟩;cases a <;> cases b <;> cases c <;> cases d <;> decide +revert
def many {A:Type}(f:A→A):Nat→A→A
 | 0,s=>s
 | n+1,s=>f (many f n s)
theorem involution_power {A:Type}(f:A→A)(h:∀x,f (f x)=x)(n:Nat)(s:A):
 many f n s=if par n then f s else s:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [many,ih,succ_par];cases par n <;> simp [h]
theorem rectangle (i j:Fin 4)(ne:i≠j)(r c:Nat)(s:Bits×Bool):
 many (edge j) c (many (edge i) r (many (edge j) c (many (edge i) r s)))=
 (s.1,s.2 ^^ (par r && par c)):=by
 simp only [involution_power _ (edge_twice _)]
 generalize par r=u
 generalize par c=v
 rcases s with ⟨⟨a,b,d⟩,z⟩
 cases u <;> cases v <;> cases a <;> cases b <;> cases d <;> cases z <;> decide +revert
theorem product_parity (r c:Nat): par (r*c)=(par r && par c):=by
 unfold par;rw [Nat.mul_mod];by_cases a:r%2=1 <;> by_cases b:c%2=1
 · simp [a,b]
 · have z:c%2=0:=by omega
   simp [a,z]
 · have z:r%2=0:=by omega
   simp [z]
 · have z:r%2=0:=by omega
   simp [z]
#print axioms on_mesh
#print axioms rectangle
end LQG.Continuum.HanStaggered
