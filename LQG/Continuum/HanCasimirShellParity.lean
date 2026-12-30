import LQG.Continuum.HanAllCutoffCasimirArea
import LQG.Continuum.HanWilsonColumnMeasurements
/-! The exact SU(2) centre acts by (−1)^k at doubled spin k.
At arbitrary cutoff the total Casimir E has the same parity, since
k(k+2)≡k mod 2. A uniform staggered translation therefore probes an
actual Casimir shell, rather than the generally different total
particle parity. Includes the physical threshold where they diverge. -/
namespace LQG.Continuum.HanCasimirArea
open WilsonSurface
open HanStaggered (par)
private theorem parent (n:Nat):par (n+3)=par (n+1):=by unfold par;congr 2 <;> omega
theorem cas_parity (n:Nat):par (cas n)=par (n+1):=by
 rw [cas,HanStaggered.product_parity,parent,Bool.and_self]
private theorem tail_parity (l:List Nat):par (enTail l)=par (spinSum l):=by
 induction l with
 | nil=>rfl
 | cons a l ih=>rw [enTail,spinSum,par_add,par_add,cas_parity,ih]
theorem stack_parity (S:Stack):par (energy S)= !(defect S):=by
 rcases S with ⟨k,L⟩;simp only [energy,defect,Bool.not_not]
 rw [par_add,par_add,cas_parity,tail_parity]
def phase (s:Stack):Bool:=par (s.first+1+spinSum s.more)
theorem physical_phase (s:Stack):par (energy s)=phase s:=by
 simpa [defect,phase] using stack_parity s
def fieldEnergy {W H}:List (Cell W H)→Nat | []=>0 | x::xs=>energy x.stack+fieldEnergy xs
def uniformCharge {W H}:List (Cell W H)→Bool | []=>false | x::xs=>phase x.stack ^^ uniformCharge xs
theorem shell_parity {W H}(L:List (Cell W H)):par (fieldEnergy L)=uniformCharge L:=by
 induction L with
 | nil=>rfl
 | cons a t ih=>rw [fieldEnergy,par_add,uniformCharge,physical_phase,ih]
def fluxWord {W H}:List (Cell W H)→Site W H→Dir→Bool
 | [],_,_=>false
 | x::xs,v,d=>(phase x.stack && boundary x.face v d) ^^ fluxWord xs v d
theorem exact_flux {W H}(L:List (Cell W H))(v:Site W H)(d:Dir):
 fluxWord L v d=(test (L.map Cell.face) v d ^^ test (charged L) v d):=by
 induction L with
 | nil=>rfl
 | cons x xs ih=>
  simp only [fluxWord,ih,List.map_cons,test]
  cases e:phase x.stack <;> 
   simp [charged,defect,show par (x.stack.first+1+spinSum x.stack.more)=phase x.stack from rfl,
    e,test,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem through_seven (s:Stack)(h:energy s≤7):s=base ∨ s=doubled:=by
 rcases s with ⟨n,r⟩;cases n with
 | succ n=>have J:=qeight' n;dsimp [energy] at h;omega
 | zero=>
   cases r with
   | nil=>exact Or.inl rfl
   | cons m t=>cases m with
     | succ m=>have J:=qeight' m;dsimp [energy,enTail,cas] at h;unfold cas at J;omega
     | zero=>cases t with
       | nil=>exact Or.inr rfl
       | cons u w=>have C:=qthree' u;dsimp [energy,enTail,cas] at h;unfold cas at C;omega
where
 qeight' (n:Nat):8≤cas (n+1):=by
    exact Nat.mul_le_mul (show 2≤n+1+1 by omega) (show 4≤n+1+3 by omega)
 qthree' (n:Nat):3≤cas n:=by 
    exact Nat.mul_le_mul (show 1≤n+1 by omega) (show 3≤n+3 by omega)
theorem through_five (s:Stack)(h:energy s≤5):s=base:=by
 rcases through_seven s (by omega) with a|a
 · exact a
 · subst s
   have E:energy doubled=6:=by decide
   omega
theorem cutoff_seven_population {W H}(L:List (Cell W H))(cap:∀l∈L,energy l.stack≤7):
 population L=(charged L).length:=by
 induction L with
 | nil=>rfl
 | cons x xs ih=>
   have h:=through_seven x.stack (cap _ (by simp));have g:=ih (fun z e=>cap _ (by simp [e]))
   cases h with
   | inl b=>simp [population,charged,b,base,defect,extra,spinSum,HanStaggered.par,g]
   | inr b=>simp [population,charged,b,doubled,defect,extra,spinSum,HanStaggered.par,g,Nat.add_comm]
#print axioms shell_parity
#print axioms exact_flux
#print axioms cutoff_seven_population
end LQG.Continuum.HanCasimirArea
