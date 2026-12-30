import Std
/-! Actual factorial Fock inner product for unequal-degree magnetic
Schwinger polynomials. A weak coefficient test allows finite oscillator
words and equality without sorting or quotienting polynomial lists. -/
namespace LQG.Geometry.SchwingerFockAdjoint
open Lean.Grind Std
structure M where
 x:Nat
 y:Nat
 z:Nat
 w:Nat
 deriving DecidableEq
def fac : Nat→Rat | 0=>1 | n+1=>((n:Rat)+1)*fac n
def measure (m:M):Rat:=fac m.x*fac m.y*fac m.z*fac m.w
def inner (m n:M):Rat:=if m=n then measure m else 0
def xw (m:M):M:=⟨m.x+1,m.y,m.z,m.w+1⟩
def yz (m:M):M:=⟨m.x,m.y+1,m.z+1,m.w⟩
abbrev Test:=M→Rat
def add (f:Test) (m:M):Rat:=f (xw m)-f (yz m)
def lowerXW (f:Test):Test
 | ⟨x+1,y,z,w+1⟩=>((x:Rat)+1)*((w:Rat)+1)*f ⟨x,y,z,w⟩
 | _=>0
def lowerYZ (f:Test):Test
 | ⟨x,y+1,z+1,w⟩=>((y:Rat)+1)*((z:Rat)+1)*f ⟨x,y,z,w⟩
 | _=>0
def remove (f:Test) (m:M):Rat:=lowerXW f m-lowerYZ f m
def degree (m:M):Rat:=(m.x:Rat)+(m.y:Rat)+(m.z:Rat)+(m.w:Rat)
def seed (a b:Nat):M:=⟨a,0,b,0⟩

theorem xw_adj (m n:M):inner (xw m) n=lowerXW (inner m) n := by
 rcases m with ⟨a,b,c,d⟩;rcases n with ⟨x,y,z,w⟩;cases x <;> cases w
 all_goals simp only [inner,xw,lowerXW,M.mk.injEq,Nat.succ_ne_zero,false_and,and_false,reduceIte,
   Nat.succ.injEq]
 rename_i x w
 by_cases h:a=x ∧ b=y ∧ c=z ∧ d=w
 · simp [h,measure,fac];grind
 · simp [h]

theorem yz_adj (m n:M):inner (yz m) n=lowerYZ (inner m) n := by
 rcases m with ⟨a,b,c,d⟩;rcases n with ⟨x,y,z,w⟩;cases y <;> cases z
 all_goals simp only [inner,yz,lowerYZ,M.mk.injEq,Nat.succ_ne_zero,false_and,and_false,reduceIte,
   Nat.succ.injEq]
 rename_i y z
 by_cases h:a=x ∧ b=y ∧ c=z ∧ d=w
 · simp [h,measure,fac];grind
 · simp [h]

theorem adjoint (m n:M):add (fun q=>inner q n) m=remove (inner m) n := by
 change inner (xw m) n-inner (yz m) n=lowerXW (inner m) n-lowerYZ (inner m) n
 rw [xw_adj,yz_adj]

/-- Exact oscillator commutator, including empty modes on coordinate
hyperplanes. The second constant comes from the two monomial products. -/
theorem commutator (f:Test) (m:M):
 add (remove f) m=remove (add f) m+(degree m+2)*f m := by
 rcases m with ⟨x,y,z,w⟩
 cases x <;> cases y <;> cases z <;> cases w <;>
   simp only [add,remove,lowerXW,lowerYZ,xw,yz,degree,Semiring.natCast_succ,Semiring.natCast_zero] <;> grind

theorem add_linear (f g:Test) (a b:Rat) (m:M):
 add (fun i=>a*f i+b*g i) m=a*add f m+b*add g m := by unfold add;grind

def power (f:Test):Nat→Test | 0=>f | n+1=>add (power f n)
theorem degree_xw (m:M):degree (xw m)=degree m+2 := by simp [xw,degree,Semiring.natCast_succ];grind
theorem degree_yz (m:M):degree (yz m)=degree m+2 := by simp [yz,degree,Semiring.natCast_succ];grind

theorem commute_power (f:Test) (m:M) (r:Nat):
 power (remove f) (r+1) m=remove (power f (r+1)) m+((r:Rat)+1)*(degree m+(r:Rat)+2)*(power f r m) := by
 induction r generalizing m with
 | zero=>simp only [power,Semiring.natCast_zero];have h:=commutator f m;change _=remove (add f) m+_;grind
 | succ r ih=>
   change add (power (remove f) (r+1)) m=_
   rw [add,ih (xw m),ih (yz m),degree_xw,degree_yz]
   have h:=commutator (power f (r+1)) m
   change remove (power f (r+1)) (xw m)-remove (power f (r+1)) (yz m)=_ at h
   simp only [Semiring.natCast_succ]
   change _=remove (add (power f (r+1))) m+_*_*add (power f r) m
   have e:power f (r+1) m=power f r (xw m)-power f r (yz m):=rfl
   rw [e] at h
   change _=remove (add (power f (r+1))) m+_*_*(power f r (xw m)-power f r (yz m))
   grind

theorem lower_seed (f:Test) (a b:Nat):remove f (seed a b)=0 := by cases a <;> simp [remove,lowerXW,lowerYZ,seed] <;> grind
theorem singlet_annihilator (f:Test) (a b r:Nat):
 power (remove f) (r+1) (seed a b)=((r:Rat)+1)*((a:Rat)+(b:Rat)+(r:Rat)+2)*power f r (seed a b) := by
 rw [commute_power,lower_seed];simp [seed,degree,Semiring.natCast_zero];grind
#print axioms adjoint
#print axioms singlet_annihilator
end LQG.Geometry.SchwingerFockAdjoint
