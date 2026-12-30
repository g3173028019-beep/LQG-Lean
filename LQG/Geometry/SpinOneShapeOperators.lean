import LQG.Geometry.SpinOneSingletSpace
/-! Actual angle operators on every four-face spin-one singlet. The two-leg
measurement is minus the sum of ordered Cartesian infinitesimal rotations
on its two faces. No 6j entries or effective matrices are inputs: the
action and the magnetic inner products are checked on the full tensor. -/
namespace LQG.Geometry.SpinOneShapeOperators
open Lean.Grind LQG.Geometry.SpinOneCartesianGauss LQG.Geometry.SpinOneSingletSpace
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
attribute [local instance] Ring.intCast Semiring.natCast

def pairRow (i j p:Nat) : Form := (List.range 3).flatMap (fun a=>
    scaled (-1) (combo (fun q=>oneLeg a q j) (oneLeg a p i)))
def S := A
def T (p:Nat) := B p-C p
def U (p:Nat) := 3*(B p+C p)-2*A p

def pairValue (i j:Nat) (f:Nat→Int) (p:Nat) := val f (pairRow i j p)
def inner (f g:Nat→Int) := ((List.range 81).map (fun p=>f p*g p)).sum

theorem actual_basis_metric : (inner S S,inner S T,inner S U,inner T T,inner T U,inner U U)=
    (9,0,0,12,0,180) := by decide

/-- In the orthogonal S,T,U chart, D01 is diagonal. 6D12 is tridiagonal
with both adjacent magnetic transition amplitudes strictly nonzero. -/
theorem action_table : (List.range 81).all (fun p=>
    (pairValue 0 1 S p,pairValue 0 1 T p,pairValue 0 1 U p,
      6*pairValue 1 2 S p,6*pairValue 1 2 T p,6*pairValue 1 2 U p)==
    (-2*S p,-T p,U p,6*T p,8*S p-3*T p+U p,15*T p-9*U p))=true := by decide

structure Amp (R:Type) where
  s:R
  t:R
  u:R
deriving DecidableEq, Repr
variable {R:Type} [CommRing R]
def ket (v:Amp R) (p:Nat) := v.s*(S p:R)+v.t*(T p:R)+v.u*(U p:R)
def X (v:Amp R) : Amp R := ⟨-2*v.s,-v.t,v.u⟩
def Y (v:Amp R) : Amp R := ⟨8*v.t,6*v.s-3*v.t+15*v.u,v.t-9*v.u⟩
def add (v w:Amp R) : Amp R := ⟨v.s+w.s,v.t+w.t,v.u+w.u⟩
def sub (v w:Amp R) : Amp R := ⟨v.s-w.s,v.t-w.t,v.u-w.u⟩
def mul (a:R) (v:Amp R) : Amp R := ⟨a*v.s,a*v.t,a*v.u⟩

theorem convert (v:Amp R) (p:Nat) : ket v p=
    wave (v.s-2*v.u) (v.t+3*v.u) (-v.t+3*v.u) p := by
 unfold ket wave S T U
 simp only [Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_add];grind

theorem ket_physical (v:Amp R) : physical (ket v) := by
 rw [show ket v=wave (v.s-2*v.u) (v.t+3*v.u) (-v.t+3*v.u) by funext p;exact convert v p]
 exact from_components _ _ _

/-- The reduced chart is onto the magnetic singlet space, componentwise;
iterating its two angle matrices never introduces an unphysical vector. -/
theorem all_singlets (w:Nat→R) (hw:physical w) (d:R) (hd:6*d=1) :
    ∃v:Amp R,∀p,p<81→w p=ket v p := by
 let a:=w 36; let b:=w 30; let c:=w 12
 refine ⟨⟨a+2*d*(b+c),3*d*(b-c),d*(b+c)⟩,?_⟩
 intro p hp
 have hc:=complete w hw p hp (3*d) (by grind)
 rw [convert];change w p=wave _ _ _ p
 rw [hc];unfold wave;dsimp [a,b,c];grind

theorem read_ket (v:Amp R) (q:Form) : val (ket v) q =
     v.s*(val (R:=Int) S q:R)+v.t*(val (R:=Int) T q:R)+v.u*(val (R:=Int) U q:R) := by
 induction q with
 | nil=>simp [val];grind
 | cons hd q ih=>
   rcases hd with ⟨k,c⟩
   simp only [val,ket,Ring.intCast_add,Ring.intCast_mul]
   change _=v.s*((c:R)*(S k:R)+_)+v.t*((c:R)*(T k:R)+_)+v.u*((c:R)*(U k:R)+_)
   rw [ih];grind

theorem physical_actions (v:Amp R) (p:Nat) (hp:p<81) :
    val (ket v) (pairRow 0 1 p)=ket (X v) p ∧
    6*val (ket v) (pairRow 1 2 p)=ket (Y v) p := by
 have h:=eq_of_beq (List.all_eq_true.mp action_table p (List.mem_range.mpr hp))
 simp only [Prod.mk.injEq] at h
 rcases h with ⟨h0,h1,h2,h3,h4,h5⟩
 have c3:=congrArg (fun z:Int=>(z:R)) h3
 have c4:=congrArg (fun z:Int=>(z:R)) h4
 have c5:=congrArg (fun z:Int=>(z:R)) h5
 change val (R:=Int) S (pairRow 0 1 p)=_ at h0
 change val (R:=Int) T (pairRow 0 1 p)=_ at h1
 change val (R:=Int) U (pairRow 0 1 p)=_ at h2
 simp only [pairValue,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul] at c3 c4 c5
 simp only [read_ket,ket,X,Y,h0,h1,h2,Ring.intCast_neg,Ring.intCast_mul]
 constructor <;> grind
#print axioms physical_actions
#print axioms all_singlets
end LQG.Geometry.SpinOneShapeOperators
