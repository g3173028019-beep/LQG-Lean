import LQG.Kinematics.MatterTreeGaussReduction
import LQG.Kinematics.MatterFermionSpatialSwap

/-! Actual screening readout on any connected tree, with any number
of branches and arbitrary link values, not just a one-link truncation.
The two endpoints occupy one fundamental each; other sites are empty.
A product of central insertions on all edges across a vertex cut is
exactly the matter charge character of its enclosed endpoints. -/
namespace LQG.Kinematics.Matter.GraphReduction
open PetalOrientation TwoPetal ClosedCarrier ClosedCarrier.Laws
universe u v w
variable {K:Type u} [Lean.Grind.CommRing K] (s:Scalars K)
variable {V:Type v} {E:Type w} {Γ:Graph V E} {r:V} (T:Tree Γ r)
def doubletAction (x y:V):SiteAction V (U s) (M K) where
  on g C:=act s (g x) (g y) C
  unit:=act_one s
  comp g h C:=act_comp s (g x) (g y) (h x) (h y) C
def between (A:E→U s) (x y:V):U s:=(frame T A x)⁻¹*frame T A y
theorem between_covariant (A:E→U s) (g:V→U s) (x y:V):
    between s T (gauge Γ g A) x y=g x*between s T A x y*(g y)⁻¹:=by
  unfold between;simp only [frame_gauge,inv_mul,inv_inv,assoc,inv_left]
def treePacket (x y:V) (c:K) (A:E→U s):M K:=packet s c (between s T A x y)
theorem treePacket_physical (x y:V) (c:K):Physical (Γ:=Γ) (doubletAction s x y) (treePacket s T x y c):=by
  intro g A;unfold treePacket;rw [between_covariant,physical_packet];rfl
theorem only_tree_packet (allTree:∀e,T.edge e) (x y:V) {F:(E→U s)→M K}
    (h:Physical (Γ:=Γ) (doubletAction s x y) F):
    F=treePacket s T x y (F (fun _=>1)).b:=by
  let flat:E→U s:=fun _=>1
  have fixAll (A:E→U s):fix T A=flat:=funext fun e=>fixed_tree T A e (allTree e)
  have flatInv (g:U s):gauge Γ (fun _=>g) flat=flat:=by
    funext e;dsimp [gauge,flat];rw [unitR,inverseR]
  have sing (g:U s):act s g g (F flat)=F flat:=by
    have p:=h (fun _=>g) flat;rw [flatInv] at p;exact p.symm
  have seed:= (diagonal_fixed s (F flat)).mp sing
  funext A
  let a:=frame T A x;let b:=frame T A y
  have w:=h (frame T A) A
  change F (fix T A)=act s a b (F A) at w
  rw [fixAll] at w
  have undo:=congrArg (act s a⁻¹ b⁻¹) w
  rw [act_comp,inverseL,inverseL,act_one,seed,scale_action] at undo
  have surf:line s (a⁻¹*b)=act s a⁻¹ b⁻¹ eps:=by
    have m:=covariance s a⁻¹ b⁻¹ 1
    rw [show line s 1=eps from M.eyeL _,unitR,inv_inv] at m;exact m
  exact undo.symm.trans (congrArg (M.scale _) surf.symm)
def central (b:V→Bool) (v:V):U s:=if b v then negative s else 1
theorem negative_squared:negative s*negative s=1:=by
  apply Subtype.ext;change (M.scale (-1) M.eye).prod (M.scale (-1) M.eye)=M.eye
  apply M.ext <;> dsimp [M.scale,M.eye,M.prod] <;> grind
theorem negative_left (a:U s):line s (negative s*a)=M.scale (-1) (line s a):=by
  change ((M.scale (-1) M.eye).prod a.val).prod eps=M.scale (-1) (a.val.prod eps)
  apply M.ext <;> dsimp [M.scale,M.eye,M.prod,eps] <;> grind
theorem negative_comm (a:U s):negative s*a=a*negative s:=by
  apply Subtype.ext;change (M.scale (-1) M.eye).prod a.val=a.val.prod (M.scale (-1) M.eye)
  apply M.ext <;> dsimp [M.scale,M.eye,M.prod] <;> grind
theorem self_inv:(negative s)⁻¹=negative s:=inverse_of_product_one (negative_squared s)
def puncture (b:V→Bool) (A:E→U s) (e:E):U s:=
  if b (Γ.s e)=b (Γ.t e) then A e else negative s*A e
theorem cut_is_gauge (b:V→Bool) (A:E→U s):puncture (Γ:=Γ) s b A=gauge Γ (central s b) A:=by
  funext e;unfold puncture gauge central;cases h:b (Γ.s e) <;> cases j:b (Γ.t e) <;>
    simp [inv_unit,unitL,unitR,negative_fixed]
  rw [self_inv];exact negative_comm s _
theorem charge_of_region (b:V→Bool) (x y:V) (c:K) (A:E→U s):
    treePacket s T x y c (puncture (Γ:=Γ) s b A)=
      if b x=b y then treePacket s T x y c A else M.scale (-1) (treePacket s T x y c A):=by
  rw [cut_is_gauge];unfold treePacket;rw [between_covariant];unfold central
  cases hx:b x <;> cases hy:b y <;> simp [inv_unit,unitL,unitR,negative_fixed]
  all_goals
    unfold packet
    first | rw [self_inv,←negative_comm,negative_left] | rw [negative_left]
    apply M.ext <;> dsimp [M.scale] <;> grind
#print axioms only_tree_packet
#print axioms cut_is_gauge
#print axioms charge_of_region
end LQG.Kinematics.Matter.GraphReduction
