import Std.Tactic
/-! True Wilson trace W on a simple analytic graph loop after Hall
complexification. Keep the spinor tensor-power multiplicities: W² is
not a single damped character. The Hall isometry gives the weight
u^(d(d+2)) to doubled spin d, u=exp(s/2), with full loop heat s. -/
namespace LQG.Kinematics.ComplexWilsonHall
open Lean.Grind
def offspring : Nat → List Nat
 | 0=>[1]
 | n+1=>[n,n+2]
def step : List Nat→List Nat
 | []=>[]
 | n::ns=>offspring n++step ns
def words : Nat→List Nat
 | 0=>[0]
 | n+1=>step (words n)
section
variable {R:Type}[CommRing R]
/-- SU(2) irreducible characters indexed by twice spin, expressed as
universal polynomials in the complex fundamental trace. -/
def character (w:R):Nat→R
 | 0=>1
 | 1=>w
 | n+2=>w*character w (n+1)-character w n
def traceSum (w:R):List Nat→R
 | []=>0
 | d::ds=>character w d + traceSum w ds
theorem trace_append (w:R)(p q:List Nat):
 traceSum w (p++q)=traceSum w p+traceSum w q:=by
 induction p with
 | nil=>simp only [List.nil_append,traceSum];grind
 | cons d p ih=>simp only [List.cons_append,traceSum,ih];grind
theorem real_fusion (w:R)(d:Nat):traceSum w (offspring d)=w*character w d:=by
 cases d with
 | zero=>simp only [offspring,traceSum,character];grind
 | succ n=>simp only [offspring,traceSum,character];grind
theorem evaluate_step (w:R)(p:List Nat):traceSum w (step p)=w*traceSum w p:=by
 induction p with
 | nil=>simp only [step,traceSum];grind
 | cons d ds ih=>simp only [step,trace_append,real_fusion,ih,traceSum];grind
theorem character_power (w:R)(n:Nat):traceSum w (words n)=w^n:=by
 induction n with
 | zero=>simp only [words,traceSum,character];grind
 | succ n ih=>rw [words,evaluate_step,ih];grind
/-- Finite Hermitian overlap, after Hall isometry and actual Haar
orthogonality of the characters. No summand from a forbidden spin. -/
def crossMode (u:R)(d e:Nat):R:=if d=e then u^(d*(d+2)) else 0
def row (u:R)(d:Nat):List Nat→R
 | []=>0
 | e::es=>crossMode u d e + row u d es
def joint (u:R):List Nat→List Nat→R
 | [],_=>0
 | d::ds,p=>row u d p + joint u ds p
def complexMoment (u:R)(m n:Nat):R:=joint u (words m) (words n)
theorem full_second (u:R):complexMoment u 1 1=u^3 ∧ complexMoment u 2 0=1:=by
 simp [complexMoment,words,step,offspring,joint,row,crossMode];grind
theorem full_fourth (u:R):complexMoment u 2 2=1+u^8:=by
 simp [complexMoment,words,step,offspring,joint,row,crossMode];grind
theorem magnetic_interference (u:R):
 complexMoment u 3 1=2*u^3 ∧ complexMoment u 3 3=4*u^3+u^15:=by
 simp [complexMoment,words,step,offspring,joint,row,crossMode];grind
theorem imaginary_signal (u re im:R)
 (hermitian:re+im=complexMoment u 1 1)
 (holomorphic:re-im=complexMoment u 2 0):2*im=u^3-1:=by
 obtain ⟨a,b⟩:=full_second u
 rw [a] at hermitian;rw [b] at holomorphic;grind
end
#print axioms character_power
#print axioms full_fourth
#print axioms imaginary_signal
end LQG.Kinematics.ComplexWilsonHall
