import Std
/-! The vector (spin-one) representation in the real Cartesian basis. Four
faces have 81 components. Infinitesimal rotation of the a-th axis replaces
a Cartesian index b by c with coefficient ε_abc. Integer linear forms below
are actually evaluated on wave amplitudes over a characteristic-zero field,
rather than treating the three invariant matchings as a chosen subspace. -/
namespace LQG.Geometry.SpinOneCartesianGauss
open Lean.Grind
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast
abbrev Form := List (Nat × Int)

def val (w:Nat→R) : Form → R
 | [] => 0
 | (i,a)::s => (a:R)*w i+val w s

def insertTerm (i:Nat) (a:Int) : Form → Form
 | [] => if a=0 then [] else [(i,a)]
 | (j,b)::s => if i=j then if a+b=0 then s else (j,a+b)::s else (j,b)::insertTerm i a s

def reduce : Form → Form
 | [] => []
 | (i,a)::s => insertTerm i a (reduce s)

def scaled (a:Int) (s:Form) : Form := s.map fun z=>(z.1,a*z.2)
def combo (rows:Nat→Form) : Form → Form
 | []=>[]
 | (i,a)::s=>scaled a (rows i) ++ combo rows s

theorem val_append (w:Nat→R) (s t:Form) : val w (s++t)=val w s+val w t := by
 induction s with
 | nil=>simp [val];grind
 | cons h s ih=>rcases h with ⟨i,c⟩;simp [val,ih];grind

theorem val_scaled (w:Nat→R) (a:Int) (s:Form) : val w (scaled a s)=(a:R)*val w s := by
 induction s with
 | nil=>simp [scaled,val];grind
 | cons h s ih=>rcases h with ⟨i,c⟩;simp [scaled,val,Ring.intCast_mul] at ih ⊢;grind

theorem val_combo (rows:Nat→Form) (w:Nat→R) (s:Form) :
    val w (combo rows s)=val (fun i=>val w (rows i)) s := by
 induction s with
 | nil=>rfl
 | cons h s ih=>rcases h with ⟨i,c⟩;simp only [combo,val_append,val_scaled,ih,val]

theorem val_insert (w:Nat→R) (i:Nat) (a:Int) (s:Form) :
    val w (insertTerm i a s)=(a:R)*w i+val w s := by
 induction s with
 | nil=>by_cases h:a=0 <;> simp [insertTerm,h,val] <;> grind
 | cons h s ih=>
   rcases h with ⟨j,b⟩
   by_cases e:i=j
   · subst j
     by_cases ez:a+b=0
     · have z:=congrArg (fun x:Int=>(x:R)) ez
       simp only [Ring.intCast_add,Ring.intCast_zero] at z
       simp [insertTerm,ez,val];grind
     · simp [insertTerm,ez,val,Ring.intCast_add];grind
   · simp [insertTerm,e,val,ih];grind

theorem val_reduce (w:Nat→R) (s:Form) : val w (reduce s)=val w s := by
 induction s with
 | nil=>rfl
 | cons h s ih=>rcases h with ⟨i,c⟩;simp [reduce,val_insert,ih,val]

theorem val_vanishing (w:Nat→R) (s:Form) (h:∀i,w i=0) : val w s=0 := by
 induction s with
 | nil=>rfl
 | cons hd s ih=>rcases hd with ⟨i,c⟩;simp [val,h,ih];grind

def digit (p k:Nat) := p/3^k%3
def put (p k c:Nat) := p-3^k*digit p k+3^k*c
def eps (a b c:Nat) : Int := if a=b ∨ b=c ∨ c=a then 0 else if b=(a+1)%3 then 1 else -1
def oneLeg (a p k:Nat) : Form :=
 let b:=digit p k
 if a=b then [] else let c:=3-a-b; [(put p k c,eps a b c)]
def generator (r:Nat) : Form :=
 let a:=r/81; let p:=r%81
 ((List.range 4).flatMap (oneLeg a p))
def delta (p i j:Nat) : Int := if digit p i=digit p j then 1 else 0
def A (p:Nat) : Int := delta p 0 1*delta p 2 3
def B (p:Nat) : Int := delta p 0 2*delta p 1 3
def C (p:Nat) : Int := delta p 0 3*delta p 1 2
def discrepancy (p:Nat) : Form := [(p,1),(36,-A p),(30,-B p),(12,-C p)]

/-- The three Cartesian pairings are annihilated by all three total
rotation generators on every one of the 81 configurations. -/
theorem invariant_table : (List.range 243).all (fun r=>
    val (R:=Int) A (generator r)==0 && val B (generator r)==0 && val C (generator r)==0)=true := by decide

theorem pivots : (A 36,B 36,C 36)=(1,0,0) ∧ (A 30,B 30,C 30)=(0,1,0) ∧
    (A 12,B 12,C 12)=(0,0,1) := by decide
#print axioms val_reduce
#print axioms invariant_table
end LQG.Geometry.SpinOneCartesianGauss
