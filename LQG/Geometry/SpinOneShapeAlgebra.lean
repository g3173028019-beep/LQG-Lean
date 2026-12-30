import LQG.Geometry.SpinOneShapeOperators
/-! The two measured face-pair operators generate every matrix unit of the
full spin-one tetrahedral singlet, not merely an irreducibility heuristic.
Also resolves the exact oriented-volume kernel and both nonzero squared
eigenspaces (Q=i[D01,D12]). -/
namespace LQG.Geometry.SpinOneShapeAlgebra
open Lean.Grind LQG.Geometry.SpinOneShapeOperators
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast
inductive Axis | s | t | u deriving DecidableEq
def coord : Axis→Amp R→R | .s,v=>v.s | .t,v=>v.t | .u,v=>v.u
def unitV : Axis→R→Amp R | .s,z=>⟨z,0,0⟩ | .t,z=>⟨0,z,0⟩ | .u,z=>⟨0,0,z⟩

inductive Shape (R:Type)
 | id | x | y
 | lin (a b:R) (f g:Shape R)
 | comp (f g:Shape R)
def read : Shape R→Amp R→Amp R
 | .id,v=>v | .x,v=>X v | .y,v=>Y v
 | .lin a b f g,v=>add (mul a (read f v)) (mul b (read g v))
 | .comp f g,v=>read f (read g v)

def diag : Axis→Shape R
 | .s=>.lin 1 (-1) (.comp .x .x) .id
 | .t=>.comp (.lin 1 2 .x .id) (.lin (-1) 1 .x .id)
 | .u=>.comp (.lin 1 2 .x .id) (.lin 1 1 .x .id)
def hop (i j:Axis) : Shape R := .comp (diag i) (.comp .y (diag j))
def chain (i j:Axis) : Shape R := .comp (diag i) (.comp .y (.comp (diag .t) (.comp .y (diag j))))
def raw : Axis→Axis→Shape R
 | .s,.s=>diag .s | .t,.t=>diag .t | .u,.u=>diag .u
 | .s,.u=>chain .s .u | .u,.s=>chain .u .s | i,j=>hop i j

def weight : Axis→Axis→Int
 | .s,.s=>3 | .s,.t=>48 | .s,.u=>4320
 | .t,.s=>36 | .t,.t=>2 | .t,.u=>180
 | .u,.s=>216 | .u,.t=>12 | .u,.u=>6

theorem matrix_units (i j:Axis) (v:Amp R) :
    read (raw i j) v=unitV i ((weight i j:R)*coord j v) := by
 cases i <;> cases j <;> simp [raw,chain,hop,diag,read,X,Y,add,mul,unitV,coord,weight] <;> grind

def clears (i j:Axis) : Int := 4320/weight i j
theorem coefficients (i j:Axis) : clears i j*weight i j=4320 := by cases i <;> cases j <;> decide
def oneUnit (inv:R) (i j:Axis) : Shape R := .lin ((clears i j:R)*inv) 0 (raw i j) .id
theorem all_units (inv:R) (h:4320*inv=1) (i j:Axis) (v:Amp R) :
    read (oneUnit inv i j) v=unitV i (coord j v) := by
 have e:=congrArg (fun z:Int=>(z:R)) (coefficients i j)
 simp only [Ring.intCast_mul] at e
 simp only [oneUnit,read,matrix_units];cases i <;> simp [add,mul,unitV] <;> grind

def combine (k:Axis→Axis→R) (d:R) (i:Axis) : Shape R :=
 .lin 1 (k i .u) (.lin (k i .s) (k i .t) (oneUnit d i .s) (oneUnit d i .t)) (oneUnit d i .u)
def matrixWord (k:Axis→Axis→R) (d:R) : Shape R :=
 .lin 1 1 (.lin 1 1 (combine k d .s) (combine k d .t)) (combine k d .u)
def dotRow (k:Axis→Axis→R) (v:Amp R) (i:Axis) := k i .s*v.s+k i .t*v.t+k i .u*v.u
theorem full_algebra (k:Axis→Axis→R) (d:R) (hd:4320*d=1) (v:Amp R) :
    read (matrixWord k d) v=⟨dotRow k v .s,dotRow k v .t,dotRow k v .u⟩ := by
 simp only [matrixWord,combine,read,all_units d hd,coord,unitV,add,mul,dotRow,Amp.mk.injEq];grind

/-- K=6[D01,D12].  Q=iK/6, so the positive Q² is −K²/36. -/
def K (v:Amp R) := sub (X (Y v)) (Y (X v))
theorem K_action (v:Amp R) : K v=⟨-8*v.t,6*v.s-30*v.u,2*v.t⟩ := by
 simp [K,X,Y,sub];grind

/-- P0num/9 is the rank-one zero spectral projector. The zero state is
5S+U=3(A+B+C). The orthogonal two-space has Q²=3 (dimensionless). -/
def P0num (v:Amp R) : Amp R := ⟨5*(v.s+4*v.u),0,v.s+4*v.u⟩
theorem volume_projectors (v:Amp R) :
    P0num (P0num v)=mul 9 (P0num v) ∧
    K (P0num v)=⟨0,0,0⟩ ∧ P0num (K v)=⟨0,0,0⟩ ∧
    mul (-1) (K (K v))=mul 12 (sub (mul 9 v) (P0num v)) := by
 simp only [K_action,P0num,mul,sub,Amp.mk.injEq];grind

theorem cubic (v:Amp R) : K (K (K v))=mul (-108) (K v) := by
 simp only [K_action,mul,Amp.mk.injEq];grind
#print axioms full_algebra
#print axioms volume_projectors
end LQG.Geometry.SpinOneShapeAlgebra
