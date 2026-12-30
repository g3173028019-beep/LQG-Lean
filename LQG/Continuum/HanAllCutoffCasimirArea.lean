import LQG.Continuum.HanWilsonPerimeterGate
import LQG.Continuum.HanStaggeredCenterCore
/-! Uniform over ALL Han cutoffs. In a nonempty physical stack write
k=n+1=twice-spin, Casimir k(k+2). The compulsory single fundamental
costs 3, and its centre link charge cancels in the global 4D
background. A changed plaquette is one with even total doubled spin.
Such a change costs either extra population or extra Casimir. -/
namespace LQG.Continuum.HanCasimirArea
open WilsonSurface
def cas (n:Nat):Nat:=(n+1)*(n+3)
def enTail:List Nat→Nat | []=>0 | n::r=>cas n+enTail r
def spinSum:List Nat→Nat | []=>0 | n::r=>(n+1)+spinSum r
structure Stack where
 first:Nat
 more:List Nat
def energy (s:Stack):Nat:=cas s.first+enTail s.more
def extra (s:Stack):Nat:=s.more.length
def excess (s:Stack):Nat:=energy s-3
def defect (s:Stack):Bool:= !(HanStaggered.par (s.first+1+spinSum s.more))
private theorem qthree (n:Nat):3 ≤ cas n:=by
 have h:=Nat.mul_le_mul (show 1≤n+1 by omega) (show 3≤n+3 by omega)
 simpa [cas] using h
private theorem qeight (n:Nat):8 ≤ cas (n+1):=by
 have h:=Nat.mul_le_mul (show 2≤n+1+1 by omega) (show 4≤n+1+3 by omega)
 simpa [cas] using h
private theorem all_low (r:List Nat):3*r.length ≤ enTail r:=by
 induction r with
 | nil=>simp [enTail]
 | cons n l ih=>have C:=qthree n;simp only [List.length_cons,enTail];omega
theorem occupation_cost (s:Stack):3*extra s ≤ excess s:=by
 rcases s with ⟨n,r⟩;have q:=qthree n;have b:=all_low r;dsimp [extra,excess,energy];omega
theorem defect_cost (s:Stack):5*(defect s).toNat ≤ excess s+2*extra s:=by
 rcases s with ⟨n,r⟩
 cases r with
 | nil=>cases n with
   | zero=>decide
   | succ n=>
     have h:=qeight n
     change 5*(defect ⟨n+1,[]⟩).toNat ≤ (cas (n+1)+0-3)+2*0
     cases defect ⟨n+1,[]⟩ <;> simp <;> omega
 | cons a r=>
   have H:=occupation_cost ⟨n,a::r⟩
   have P:0<extra ⟨n,a::r⟩:=by simp [extra]
   cases defect ⟨n,a::r⟩ <;> simp <;> omega

structure Cell (W H:Nat) where
 face:Face W H
 stack:Stack
def charged {W H}:List (Cell W H)→List (Face W H)
 | []=>[] | x::xs=>if defect x.stack then x.face::charged xs else charged xs
def population {W H}:List (Cell W H)→Nat | []=>0 | x::xs=>extra x.stack+population xs
def cost {W H}:List (Cell W H)→Nat | []=>0 | x::xs=>excess x.stack+cost xs
theorem bound {W H}(L:List (Cell W H)):
 3*population L ≤ cost L ∧ 5*(charged L).length ≤ cost L+2*population L:=by
 induction L with
 | nil=>simp [population,cost,charged]
 | cons x xs ih=>
  have e:=occupation_cost x.stack;have d:=defect_cost x.stack
  cases h:defect x.stack <;> simp [charged,h,population,cost] at * <;> omega
/-- Original 4D Gauss-law source: each projected flux test agrees with
the corresponding true Wilson perimeter link. No individual dynamics
has been replaced by an independent plaquette partition function. -/
theorem sharp_casimir_gate {W H r c:Nat}(hr:r≤W+1)(hc:c≤H+1)(L:List (Cell W H))
 (x:∀s,test (charged L) s .x=horizontal r c s)(y:∀s,test (charged L) s .y=vertical r c s):
 let m:=min (r*c) ((W+1)*(H+1)-r*c)
 3*population L+5*(m-population L) ≤ cost L ∧ 3*m ≤ cost L:=by
 intro m
 have B:m ≤ (charged L).length:=rectangle_area hr hc _ 
   ⟨fun s=>(x (up s)).trans (lower_upper hc s),fun s=>(y (right s)).trans (right_left hr s)⟩
 have q:=bound L
 by_cases p:population L≤m <;> omega

def base:Stack:=⟨0,[]⟩
def doubled:Stack:=⟨0,[0]⟩
def triplet:Stack:=⟨1,[]⟩
theorem honest_stacks:
 (energy base,extra base,defect base)=(3,0,false) ∧
 (energy doubled,extra doubled,defect doubled)=(6,1,true) ∧
 (energy triplet,extra triplet,defect triplet)=(8,0,true):=by decide
def decorate {W H}(s:Stack)(L:List (Face W H)):List (Cell W H):=L.map (fun f=>⟨f,s⟩)
private theorem cert {W H}(s:Stack)(L:List (Face W H))(d:defect s=true):
 charged (decorate s L)=L ∧ population (decorate s L)=extra s*L.length ∧ cost (decorate s L)=excess s*L.length:=by
 induction L with
 | nil=>simp [decorate,charged,population,cost]
 | cons f fs ih=>
  obtain ⟨a,b,c⟩:=ih
  change (if defect s then f::charged (decorate s fs) else charged (decorate s fs))=_ ∧
    extra s+population (decorate s fs)=_ ∧ excess s+cost (decorate s fs)=_
  simp [d,a,b,c,Nat.mul_add,Nat.add_comm]
private theorem append {W H}(A B:List (Cell W H)):
 charged (A++B)=charged A++charged B ∧ population (A++B)=population A+population B ∧ cost (A++B)=cost A+cost B:=by
 induction A with
 | nil=>simp [charged,population,cost]
 | cons a t ih=>obtain ⟨x,y,z⟩:=ih;cases e:defect a.stack <;> simp [charged,population,cost,e,x,y,z,Nat.add_assoc]
def mix {W H}(p:Nat)(F:List (Face W H)):List (Cell W H):=
 decorate doubled (F.take p)++decorate triplet (F.drop p)
/-- For *each* number 0≤p≤|F| choose p double-fundamental faces and
|F|-p single spin-one faces. All remaining background faces can be
filled at energy 3. This is an occupation witness, not an assertion
of non-vanishing of the signed Lorentzian integral. -/
theorem frontier {W H}(F:List (Face W H))(p:Nat)(hp:p≤F.length):
 charged (mix p F)=F ∧ population (mix p F)=p ∧ cost (mix p F)=3*p+5*(F.length-p):=by
 have A:=cert doubled (F.take p) (by decide)
 have B:=cert triplet (F.drop p) (by decide)
 obtain ⟨e,v,c⟩:=append (decorate doubled (F.take p)) (decorate triplet (F.drop p))
 unfold mix
 rw [e,v,c,A.1,B.1,A.2.1,B.2.1,A.2.2,B.2.2,List.take_append_drop]
 simp [List.length_take,List.length_drop,Nat.min_eq_left hp,doubled,triplet,extra,excess,energy,cas,enTail]
#print axioms sharp_casimir_gate
#print axioms frontier
end LQG.Continuum.HanCasimirArea
