import LQG.Kinematics.MatterDoubletFrames

/-! The complete two-source Gauss sector on a single open link. Its wave
function is a complex two-index tensor, rather than a traced holonomy.
SU(2) gauges at both distinct endpoints are independent. No spin
truncation is made in the holonomy argument. -/
namespace LQG.Kinematics.Matter
open TwoPetal ClosedCarrier ClosedCarrier.Laws
universe u v
variable {K:Type u} [Lean.Grind.CommRing K] (s:Scalars K)
abbrev Wave (s:Scalars K):=U s→M K
def Gauss (F:Wave s):Prop:=∀g h a,F (g*a*h⁻¹)=act s g h (F a)
def line (a:U s):M K:=a.val.prod eps
def packet (z:K) (a:U s):M K:=M.scale z (line s a)
theorem at_identity (z:K):packet s z 1=M.scale z eps:=congrArg _ (M.eyeL _)
theorem transported_eps (a:U s):act s a 1 eps=line s a:=by
  change (a.val.prod eps).prod M.eye=a.val.prod eps;exact M.eyeR _
theorem covariance (g h a:U s):line s (g*a*h⁻¹)=act s g h (line s a):=by
  calc line s (g*a*h⁻¹)=act s (g*a*h⁻¹) 1 eps:=(transported_eps s _).symm
       _=act s (g*a*h⁻¹) 1 (act s h h eps):=by rw [preserves_eps]
       _=act s (g*a) h eps:=by rw [act_comp,assoc,inverseL,unitR,unitL]
       _=act s g h (act s a 1 eps):=by rw [act_comp,unitR]
       _=act s g h (line s a):=by rw [transported_eps]
theorem physical_packet (z:K):Gauss s (packet s z):=by
  intro g h a;rw [packet,covariance,←scale_action];rfl
def read (F:Wave s):K:=(F 1).b
theorem read_back (z:K):read s (packet s z)=z:=by
  unfold read;rw [at_identity];dsimp [M.scale,eps];grind
theorem classify {F:Wave s} (hf:Gauss s F):F=packet s (read s F):=by
  have diag (g:U s):act s g g (F 1)=F 1:=by
    rw [←hf,unitR,inverseR]
  have seed: F 1=M.scale (read s F) eps:=(diagonal_fixed s _).mp diag
  funext a
  have f:=hf a 1 1
  rw [unitR,ClosedCarrier.inv_unit,unitR,seed,scale_action,transported_eps] at f
  exact f
theorem exact_space (F:Wave s):Gauss s F ↔ ∃z:K,F=packet s z:=by
  constructor
  · exact fun h=>⟨_,classify s h⟩
  · rintro ⟨z,rfl⟩;exact physical_packet s _
theorem no_extra_radial_factor (a:U s){z w:K}(h:packet s z a=packet s w a):z=w:=by
  have h0:=congrArg (act s a⁻¹ 1) h
  have solve (c:K):act s a⁻¹ 1 (packet s c a)=packet s c 1:=by
    rw [←physical_packet s c,inverseL,ClosedCarrier.inv_unit,unitR]
  rw [solve,solve] at h0
  exact (read_back s z).symm.trans ((congrArg M.b h0).trans (read_back s w))
/-- `<X,Y>` uses the four ordinary spin component coordinates; no
Haar normalization is hidden in the tensor norm. -/
def hs (X Y:M K):K:=((dagger s X).prod Y).tr
theorem epsilon_inner (z w:K) (a:U s):
    hs s (packet s z a) (packet s w a)=(1+1)*(s.bar z)*w:=by
  have unit:=(special_unitary s a.val).mp a.property
  have c0:=congrArg M.a unit.2
  have c1:=congrArg M.d unit.2
  dsimp [dagger,M.prod,M.eye] at c0 c1
  dsimp [hs,packet,line,eps,dagger,M.scale,M.prod,M.tr]
  simp only [s.mul,s.add,s.neg,s.zero,s.one]
  grind
/-- One odd fundamental source cannot be locally screened on a graph
whose only other carriers are closed loops: common central gauge acts
trivially on all based holonomies, by -1 on the single occupied site. -/
def negative : U s := ⟨M.scale (-1) M.eye,by
  constructor
  · dsimp [M.scale,M.eye,M.det];grind
  · apply M.ext <;> dsimp [M.scale,M.eye,M.adj,dagger] <;> simp only [s.mul,s.neg,s.one,s.zero] <;> grind⟩
theorem negative_fixed (a:U s):negative s*a*(negative s)⁻¹=a:=by
  apply Subtype.ext
  change (M.prod (M.scale (-1) M.eye) a.val).prod (M.adj (M.scale (-1) M.eye))=a.val
  apply M.ext <;> dsimp [M.scale,M.eye,M.prod,M.adj] <;> grind
def leftSpin (g:U s) (x:K×K):K×K:=(g.val.a*x.1+g.val.b*x.2,g.val.c*x.1+g.val.d*x.2)
theorem single_source_vanishes {E:Type v} (F:(E→U s)→K×K)
    (gauss:∀g A,F (fun e=>g*A e*g⁻¹)=leftSpin s g (F A)) (A:E→U s):F A=(0,0):=by
  have h:=gauss (negative s) A
  simp only [negative_fixed] at h
  have a:=congrArg Prod.fst h;have b:=congrArg Prod.snd h
  dsimp [leftSpin,negative,M.eye,M.scale] at a b
  exact Prod.ext (s.twice _ (by grind)) (s.twice _ (by grind))
#print axioms exact_space
#print axioms epsilon_inner
#print axioms single_source_vanishes
end LQG.Kinematics.Matter
