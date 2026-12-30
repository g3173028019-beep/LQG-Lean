import LQG.Geometry.DipoleSeparableShapeModel
/-! The geometric correlator table is informationally complete, not a
loophole in the separability test. Work in the complete unnormalized
local singlet basis S,T, and reconstruct every one- and two-node density
coefficient by a finite dual frame made of actual magnetic readouts. -/
namespace LQG.Geometry.DipoleShapeTomographicBasis
open Lean.Grind
open LQG.Geometry.TetraShapePolarization LQG.Geometry.TetraShapeMagnetic
open LQG.Geometry.CoherentMatchingTensor
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast
inductive Pos | ss | st | ts | tt
inductive Obs | unit | angle01 | angle12 | orient
def basis : Bool→Nat→Int | false=>S | true=>T
def left : Pos→Bool | .ss|.st=>false | .ts|.tt=>true
def right : Pos→Bool | .ss|.ts=>false | .st|.tt=>true
def select (g:Int×Int×Int×Int) : Pos→Int
  | .ss=>g.1 | .st=>g.2.1 | .ts=>g.2.2.1 | .tt=>g.2.2.2
def form (i:R) : Obs→Pos→R
  | .unit,p=>(select (row .identity) p:R)
  | .angle01,p=>(select (row (.pair 0 1)) p:R)-(select (row .identity) p:R)
  | .angle12,p=>(select (row (.pair 1 2)) p:R)-(select (row .identity) p:R)
  | .orient,p=>i*(select (row .orient) p:R)
def response (i:R) (w:Pos→R) (o:Obs) :=
  form i o .ss*w .ss+form i o .st*w .st+form i o .ts*w .ts+form i o .tt*w .tt
def joint (i:R) (w:Pos→Pos→R) (o q:Obs) :=
  response i (fun p=>response i (w p) q) o

/-- Actual magnetic operation: the real angle observable is -swap;
Q4=i(C123−C132) in the ket orientation convention. -/
def actO (i:R) : Obs→(Nat→R)→Nat→R
  | .unit,f,p=>f p
  | .angle01,f,p=> -f (swap p 0 1) | .angle12,f,p=> -f (swap p 1 2)
  | .orient,f,p=>i*(f (cyc p)-f (ant p))
theorem oneGram (o:Ob) (p:Pos) :
    ip (fun q=>(basis (left p) q:R)) (actR o (fun q=>(basis (right p) q:R)))=(select (row o) p:R) := by
  let f:=basis (left p);let g:=basis (right p)
  have e:∀q,actR o (fun q=>(g q:R)) q=(act o g q:R) := by intro q;cases o <;> simp [act,actR,Ring.intCast_sub]
  have h:=sum_int_cast (R:=R) ((List.range 16).map (fun q=>f q*act o g q))
  change sumF (List.range 16) (fun q=>(f q:R)*actR o (fun q=>(g q:R)) q)=_
  simp only [e,sumF];simp only [List.map_map,Function.comp_def,Ring.intCast_mul] at h;rw [h]
  cases p <;> rfl

theorem physical_row (i:R) (o:Obs) (p:Pos) :
    ip (fun q=>(basis (left p) q:R)) (actO i o (fun q=>(basis (right p) q:R)))=form i o p := by
  let f:=fun q=>(basis (left p) q:R);let g:=fun q=>(basis (right p) q:R)
  have gi:=oneGram (R:=R) .identity p
  have gb (a b:Nat) : ip f (fun q=> -g (swap q a b))=
      (select (row (.pair a b)) p:R)-(select (row .identity) p:R) := by
    have h:=oneGram (R:=R) (.pair a b) p
    have eq:(fun q=>f q*(-g (swap q a b)))=
      fun q=>1*(f q*actR (.pair a b) g q)+(-1)*(f q*actR .identity g q) := by
      funext q;simp [actR];grind
    unfold ip;rw [eq,sum_lin]
    change 1*ip f (actR (.pair a b) g)+ -1*ip f (actR .identity g)=_
    rw [h,gi];grind
  cases o with
  | unit=>exact gi
  | angle01=>exact gb 0 1
  | angle12=>exact gb 1 2
  | orient=>
    have h:=oneGram (R:=R) .orient p
    have e:(fun q=>f q*actO i .orient g q)=fun q=>i*(f q*actR .orient g q):=by
      funext q;simp [actO,actR];grind
    change sumF _ (fun q=>f q*actO i .orient g q)=_
    rw [e];unfold sumF;rw [TwoRayCoherentIntertwiner.sum_out_factor];exact congrArg (fun z=>i*z) h

theorem factor (f g:Nat→R) :
    sumF (List.range 16) (fun p=>sumF (List.range 16) (fun q=>f p*g q))=
    sumF (List.range 16) f*sumF (List.range 16) g := by
  have e:∀p,sumF (List.range 16) (fun q=>f p*g q)=f p*sumF (List.range 16) g:=
    fun _=>TwoRayCoherentIntertwiner.sum_out_factor _ _ _
  have z:(fun p=>f p*sumF (List.range 16) g)=(fun p=>sumF (List.range 16) g*f p):=by funext p;grind
  simp only [e,z];unfold sumF;rw [TwoRayCoherentIntertwiner.sum_out_factor];grind

theorem dual_frame (i:R) (hi:i*i= -1) (w:Pos→R) :
    24*w .ss=3*(response i w .unit+response i w .angle01) ∧
    24*w .tt=response i w .unit-response i w .angle01 ∧
    24*w .st= -(2*response i w .angle12+response i w .angle01)+i*response i w .orient ∧
    24*w .ts= -(2*response i w .angle12+response i w .angle01)-i*response i w .orient := by
  have h:=actual_grams
  simp only [response,form,h.1,h.2.1,h.2.2.1,h.2.2.2.2,select];grind

theorem local_injective (i inv:R) (hi:i*i= -1) (hi24:24*inv=1) (x y:Pos→R)
    (he:∀o,response i x o=response i y o) : x=y := by
  have hx:=dual_frame i hi x;have hy:=dual_frame i hi y;simp only [he] at hx
  have cancel (a b:R) (eq:24*a=24*b) : a=b := by
    have hh:=congrArg (fun z=>inv*z) eq;grind
  funext p;apply cancel;cases p <;> grind

theorem joint_injective (i inv:R) (hi:i*i= -1) (hi24:24*inv=1) (x y:Pos→Pos→R)
    (h:∀o q,joint i x o q=joint i y o q) : x=y := by
  have one (q:Obs) : (fun p=>response i (x p) q)=fun p=>response i (y p) q :=
    local_injective i inv hi hi24 _ _ (fun o=>h o q)
  funext p;exact local_injective i inv hi hi24 _ _ (fun q=>congrFun (one q) p)

#print axioms physical_row
#print axioms joint_injective
end LQG.Geometry.DipoleShapeTomographicBasis
