import LQG.Kinematics.WilsonTwoPetalMatrix
import LQG.Kinematics.ClosedCarrierDeckGroup

/-! Coefficient-level SU(2), not a finite substitute for SU(2). The two
indices of a singly occupied pair of fundamental fermion sites carry
the defining 2-dimensional spin representation at their respective
vertices. The complex scalar field can be any commutative ring with the
stated conjugation, square root of -1, and cancellation of 2. For the
usual complex field these are just ordinary conjugation and i. -/
namespace LQG.Kinematics.Matter
open TwoPetal ClosedCarrier
universe u
variable {K : Type u} [Lean.Grind.CommRing K]

structure Scalars (K : Type u) [Lean.Grind.CommRing K] where
  bar : K → K
  zero : bar 0 = 0
  one : bar 1 = 1
  add : ∀ x y, bar (x+y) = bar x + bar y
  mul : ∀ x y, bar (x*y) = bar x * bar y
  neg : ∀ x, bar (-x) = -bar x
  twice : ∀ x : K, x+x=0 → x=0
  involutive : ∀ x, bar (bar x)=x
  i : K
  isq : i*i= -1
  bar_i : bar i= -i

variable (s : Scalars K)
def trans (p:M K):M K:=⟨p.a,p.c,p.b,p.d⟩
def dagger (p:M K):M K:=⟨s.bar p.a,s.bar p.c,s.bar p.b,s.bar p.d⟩
theorem trans_mul (p q:M K):trans (p.prod q)=(trans q).prod (trans p):=by
  apply M.ext <;> dsimp [trans,M.prod] <;> grind
theorem dagger_mul (p q:M K):dagger s (p.prod q)=(dagger s q).prod (dagger s p):=by
  apply M.ext <;> dsimp [dagger,M.prod] <;> simp only [s.add,s.mul] <;> grind
theorem adj_mul (p q:M K):(p.prod q).adj=q.adj.prod p.adj:=by
  apply M.ext <;> dsimp [M.adj,M.prod] <;> grind
theorem adj_twice (p:M K):p.adj.adj=p:=by
  apply M.ext <;> dsimp [M.adj] <;> grind
theorem adj_det (p:M K):p.adj.det=p.det:=by dsimp [M.det,M.adj];grind
theorem dagger_adj (p:M K):dagger s p.adj=(dagger s p).adj:=by
  apply M.ext <;> dsimp [dagger,M.adj] <;> simp only [s.neg]
/-- Equivalent to det=1 and g†g=I, not just a necessary condition. -/
def Valid (p:M K):Prop:=p.det=1 ∧ dagger s p=p.adj
theorem special_unitary (p:M K):Valid s p ↔ p.det=1 ∧ (dagger s p).prod p=M.eye:=by
  constructor
  · rintro ⟨hd,h⟩;exact ⟨hd,h ▸ M.adj_left p hd⟩
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    calc dagger s p=(dagger s p).prod M.eye:=(M.eyeR _).symm
         _=(dagger s p).prod (p.prod p.adj):=by rw [M.adj_right p hd]
         _=p.adj:=by rw [←M.assoc,h,M.eyeL]
abbrev U (s:Scalars K):={p:M K // Valid s p}
instance : One (U s):=⟨⟨M.eye,by
  constructor
  · dsimp [M.det,M.eye];grind
  · apply M.ext <;> dsimp [dagger,M.adj,M.eye] <;> simp only [s.zero,s.one] <;> grind⟩⟩
instance : Mul (U s):=⟨fun g h=>⟨g.val.prod h.val,by
  constructor
  · rw [M.det_prod,g.property.1,h.property.1];grind
  · rw [dagger_mul,g.property.2,h.property.2,adj_mul]⟩⟩
instance : Inv (U s):=⟨fun g=>⟨g.val.adj,by
  constructor
  · rw [adj_det,g.property.1]
  · rw [dagger_adj,g.property.2]⟩⟩
instance : Laws (U s) where
  assoc _ _ _:=Subtype.ext (M.assoc ..)
  unitL x:=Subtype.ext (M.eyeL x.val)
  unitR x:=Subtype.ext (M.eyeR x.val)
  inverseL x:=Subtype.ext (M.adj_left x.val x.property.1)
  inverseR x:=Subtype.ext (M.adj_right x.val x.property.1)

/-- Components of |↑↓⟩−|↓↑⟩ in source-then-target order. -/
def eps : M K := ⟨0,1,-1,0⟩
def flipFrame : U s := ⟨eps,by
  constructor
  · dsimp [eps,M.det];grind
  · apply M.ext <;> dsimp [eps,dagger,M.adj] <;> simp only [s.zero,s.one,s.neg] <;> grind⟩
def phaseFrame : U s := ⟨⟨s.i,0,0,-s.i⟩,by
  constructor
  · dsimp [M.det];have h:=s.isq;grind
  · apply M.ext <;> dsimp [dagger,M.adj] <;> simp only [s.zero,s.neg,s.bar_i] <;> grind⟩
def act (g h:U s) (C:M K):M K:=(g.val.prod C).prod (trans h.val)
theorem act_comp (g h k l:U s) (C:M K):
    act s g h (act s k l C)=act s (g*k) (h*l) C:=by
  change (g.val.prod ((k.val.prod C).prod (trans l.val))).prod (trans h.val)=
    ((g.val.prod k.val).prod C).prod (trans (h.val.prod l.val))
  rw [trans_mul];simp only [M.assoc]
theorem act_one (C:M K):act s 1 1 C=C:=by
  unfold act;change (M.eye.prod C).prod (trans M.eye)=C
  change (M.eye.prod C).prod M.eye=C;rw [M.eyeL,M.eyeR]
theorem preserves_eps (g:U s):act s g g eps=eps:=by
  have h:=g.property.1;dsimp [M.det] at h
  apply M.ext <;> dsimp [act,eps,M.prod,trans] <;> grind
theorem scale_action (g h:U s) (z:K) (C:M K):
    act s g h (M.scale z C)=M.scale z (act s g h C):=by
  apply M.ext <;> dsimp [act,M.scale,M.prod] <;> grind
theorem scalar_from_two_rotations (C:M K)
    (d:act s (phaseFrame s) (phaseFrame s) C=C)
    (j:act s (flipFrame s) (flipFrame s) C=C):
    C=M.scale C.b eps:=by
  have a:=congrArg M.a d;have e:=congrArg M.d d;have c:=congrArg M.c j
  dsimp [act,phaseFrame,flipFrame,M.prod,trans,eps] at a e c
  have m:=s.isq
  have aa:=s.twice C.a (by grind)
  have dd:=s.twice C.d (by grind)
  apply M.ext <;> dsimp [M.scale,eps] <;> grind
theorem diagonal_fixed (C:M K):
    (∀g:U s,act s g g C=C) ↔ C=M.scale C.b eps:=by
  constructor
  · intro h;exact scalar_from_two_rotations s C (h _) (h _)
  · intro h g;conv => lhs; rw [h]
    rw [scale_action,preserves_eps,←h]
#print axioms special_unitary
#print axioms preserves_eps
#print axioms diagonal_fixed
end LQG.Kinematics.Matter
