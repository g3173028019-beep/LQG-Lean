import Std.Tactic
/-! Pure square-root sum parity without Mathlib, squarefree
factorization, independence hypotheses or a rational-root axiom.
The element 1+2Y cannot vanish anywhere in an iterated integral
quadratic tower: taking a conjugate norm descends this assertion.
This applies even if successive roots are algebraically dependent.
It is the arithmetic reason why exact transverse AL area measures
the electric center of enclosed magnetic matter. -/
namespace LQG.Kinematics.AreaRadical
open Lean.Grind
variable {R:Type} [CommRing R]
structure ZMap (R:Type) [CommRing R] where
 c:Int→R
 z:c 0=0
 o:c 1=1
 add:∀i j,c (i+j)=c i+c j
 sub:∀i j,c (i-j)=c i-c j
 mul:∀i j,c (i*j)=c i*c j
 inj:∀i j,c i=c j→i=j
structure Whole (C:ZMap R) where
 mem:R→Prop
 integer:∀n,mem (C.c n)
 add:∀{a b},mem a→mem b→mem (a+b)
 sub:∀{a b},mem a→mem b→mem (a-b)
 mul:∀{a b},mem a→mem b→mem (a*b)
 odd_nonzero:∀{x},mem x→1+2*x≠0
def base (C:ZMap R):Whole C where
 mem x:=∃n:Int,C.c n=x
 integer n:=⟨n,rfl⟩
 add:=by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩;exact ⟨i+j,C.add i j⟩
 sub:=by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩;exact ⟨i-j,C.sub i j⟩
 mul:=by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩;exact ⟨i*j,C.mul i j⟩
 odd_nonzero:=by
  rintro _ ⟨k,rfl⟩ eq
  have ev:C.c (1+(k+k))=C.c 0:=by rw [C.add,C.add,C.o,C.z];grind
  have := C.inj _ _ ev;omega
def joinMem {C:ZMap R}(S:Whole C)(r x:R):Prop:=
 ∃a b:R,S.mem a ∧ S.mem b ∧ x=a+b*r
theorem old {C:ZMap R}(S:Whole C)(r:R){x:R}(h:S.mem x):joinMem S r x:=by
 have z:S.mem 0:=C.z ▸ S.integer 0
 exact ⟨x,0,h,z,by grind⟩
/-- If r²=k is integral, closure under its adjunction preserves
the exclusion of -1/2, even if the formal sign change r↦−r does
not induce a field automorphism. Only polynomial identities enter. -/
def adjoin {C:ZMap R}(S:Whole C)(r:R)(k:Int)(sq:r*r=C.c k):Whole C where
 mem:=joinMem S r
 integer n:=old S r (S.integer n)
 add:=by
  rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨u,v,hu,hv,rfl⟩
  exact ⟨a+u,b+v,S.add ha hu,S.add hb hv,by grind⟩
 sub:=by
  rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨u,v,hu,hv,rfl⟩
  exact ⟨a-u,b-v,S.sub ha hu,S.sub hb hv,by grind⟩
 mul:=by
  rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨u,v,hu,hv,rfl⟩
  refine ⟨a*u+(C.c k)*(b*v), a*v+b*u, S.add (S.mul ha hu) (S.mul (S.integer k) (S.mul hb hv)),
    S.add (S.mul ha hv) (S.mul hb hu),?_⟩
  grind
 odd_nonzero:=by
  rintro _ ⟨a,b,ha,hb,rfl⟩ eq
  let v:=a+a + (a*a+a*a) - ((C.c k)*(b*b)+(C.c k)*(b*b))
  have hv:S.mem v:=S.sub (S.add (S.add ha ha) (S.add (S.mul ha ha) (S.mul ha ha)))
   (S.add (S.mul (S.integer k) (S.mul hb hb)) (S.mul (S.integer k) (S.mul hb hb)))
  have prod:(1+2*(a+b*r))*(1+2*(a-b*r))=0:=by rw [eq];grind
  apply S.odd_nonzero hv
  dsimp [v];grind
theorem new_root {C:ZMap R}(S:Whole C)(r:R)(k:Int)(sq:r*r=C.c k):
 (adjoin S r k sq).mem r:=by
 have z:S.mem 0:=C.z ▸ S.integer 0
 have o:S.mem 1:=C.o ▸ S.integer 1
 exact ⟨0,1,z,o,by grind⟩
theorem tower (C:ZMap R)(xs:List R)(h:∀x∈xs,∃k:Int,x*x=C.c k):
 ∃S:Whole C,∀x∈xs,S.mem x:=by
 induction xs with
 | nil=>exact ⟨base C,by simp⟩
 | cons r xs ih=>
  obtain ⟨S,oldmem⟩:=ih (fun x hx=>h x (by simp [hx]))
  obtain ⟨k,sq⟩:=h r (by simp)
  refine ⟨adjoin S r k sq,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with eq|tl
  · subst x;exact new_root S r k sq
  · exact old S r (oldmem _ tl)
structure Root (C:ZMap R) where
 value:R
 rad:Int
 sq:value*value=C.c rad
def vSum {C:ZMap R}:List (Root C)→R | []=>0 | a::xs=>a.value+vSum xs
def iSum {C:ZMap R}:List (Root C)→Int | []=>0 | a::xs=>a.rad+iSum xs
def pairSum {C:ZMap R}:List (Root C)→R
 | []=>0 | a::xs=>a.value*vSum xs+pairSum xs
theorem squareSum {C:ZMap R}(xs:List (Root C)):vSum xs*vSum xs=C.c (iSum xs)+2*pairSum xs:=by
 induction xs with
 | nil=>simp only [vSum,iSum,pairSum,C.z];grind
 | cons a xs ih=>simp only [vSum,iSum,pairSum,C.add];have h:=a.sq;grind
theorem sums_whole {C:ZMap R}(S:Whole C)(xs:List (Root C))(h:∀x∈xs,S.mem x.value):
 S.mem (vSum xs) ∧ S.mem (pairSum xs):=by
 induction xs with
 | nil=>have z:S.mem 0:=C.z ▸ S.integer 0;exact ⟨z,z⟩
 | cons a xs ih=>
  have ha:=h a (by simp)
  obtain ⟨u,v⟩:=ih (fun x hx=>h x (by simp [hx]))
  exact ⟨S.add ha u,S.add (S.mul ha u) v⟩
theorem equal_sum_charge {C:ZMap R}(xs ys:List (Root C))(eq:vSum xs=vSum ys):
 iSum xs%2=iSum ys%2:=by
 let L:=xs++ys
 obtain ⟨S,all⟩:=tower C (L.map Root.value) (by
   intro r hr
   rcases List.mem_map.mp hr with ⟨p,_,rfl⟩
   exact ⟨p.rad,p.sq⟩)
 have hx:=sums_whole S xs (fun x h=>all x.value (List.mem_map.mpr ⟨x,by simp [L,h],rfl⟩))
 have hy:=sums_whole S ys (fun x h=>all x.value (List.mem_map.mpr ⟨x,by simp [L,h],rfl⟩))
 have delta:C.c (iSum xs-iSum ys)=2*(pairSum ys-pairSum xs):=by
  rw [C.sub];have a:=squareSum xs;have b:=squareSum ys;rw [eq] at a;grind
 apply Classical.byContradiction
 intro different
 let k:=(iSum xs-iSum ys)/2
 have odd:iSum xs-iSum ys=1+(k+k):=by dsimp [k];omega
 rw [odd,C.add,C.add,C.o] at delta
 have excl:=S.odd_nonzero (S.sub (S.integer k) (S.sub hy.2 hx.2))
 apply excl
 grind
#print axioms adjoin
#print axioms tower
#print axioms equal_sum_charge
end LQG.Kinematics.AreaRadical
