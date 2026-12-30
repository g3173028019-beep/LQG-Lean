import LQG.Canonical.ChangingSpinConePencil
/-! Exact quadratic form of the signed spin-changing Hamiltonian on a
physical ball. Prove a lower/upper form bound by completing the two
child squares together, so the coupling constant is 2, NOT an artificial
degree-three row-sum constant. -/
namespace LQG.Canonical.SpinForm
open Lean.Grind Std ConePencil
variable {S R:Type}[Field R]
def weighted (next:S→Bool→S)(v:S→R):(n:Nat)→S→(V n→R)→R
  | 0,s,f=>v s*(f .root)^2
  | n+1,s,f=>v s*(f .root)^2+weighted next v n (next s true) (fun p=>f (.child true p))+
    weighted next v n (next s false) (fun p=>f (.child false p))
def hopping (next:S→Bool→S)(a:S→Bool→R):(n:Nat)→S→(V n→R)→R
  | 0,_,_=>0
  | n+1,s,f=>2*f .root*(a s true*f (.child true .root)+a s false*f (.child false .root))+
    hopping next a n (next s true) (fun p=>f (.child true p))+
    hopping next a n (next s false) (fun p=>f (.child false p))
abbrev mass (next:S→Bool→S)(n:Nat)(s:S)(f:V n→R):R:=weighted next (fun _=>1) n s f
abbrev energy(next:S→Bool→S)(v:S→R)(a:S→Bool→R)(g:R)(n:Nat)(s:S)(f:V n→R):=
  g*weighted next v n s f+hopping next a n s f
def pointSum:(n:Nat)→(V n→R)→R
  | 0,f=>f .root
  | n+1,f=>f .root+pointSum n (fun p=>f (.child true p))+pointSum n (fun p=>f (.child false p))
theorem sum_add (n:Nat)(f h:V n→R):pointSum n (fun p=>f p+h p)=pointSum n f+pointSum n h:=by
  induction n with | zero=>rfl | succ n ih=>simp only [pointSum,ih];grind
theorem spike_sum (n:Nat)(v:R)(f:V n→R):
    pointSum n (fun p=>f p*spike v p)=f .root*v:=by
  have zero(t:Nat): pointSum t (fun _=>(0:R))=0:=by
    induction t with | zero=>rfl | succ t ih=>simp only [pointSum,ih];grind
  cases n with
  | zero=>rfl
  | succ n=>simp only [pointSum,spike,Semiring.mul_zero,zero];grind

/-- Inner product with the *true finite pencil* at z=0, not a putative
layer-effective Hamiltonian. Separating real and imaginary parts gives
the complex Hermitian form because every coefficient is real. -/
theorem physical_form (next:S→Bool→S)(v:S→R)(a:S→Bool→R)(g:R)(n:Nat)(s:S)(f:V n→R):
    pointSum n (fun p=>f p*(-pencil next (fun t=> -(g*v t)) a n s f p))=energy next v a g n s f:=by
  induction n generalizing s with
  | zero=>simp only [pointSum,pencil,energy,weighted,hopping];grind
  | succ n ih=>
    let B:=fun (b:Bool)(p:V n)=>f (.child b p)
    have child(b:Bool):pointSum n (fun p=>B b p*(-pencil next (fun t=> -(g*v t)) a (n+1) s f (.child b p)))=
      energy next v a g n (next s b) (B b)+B b .root*(a s b*f .root):=by
      have self:=ih (next s b) (B b)
      have eq:(fun p=>B b p*(-pencil next (fun t=> -(g*v t)) a (n+1) s f (.child b p)))=
          fun p=>B b p*(-pencil next (fun t=> -(g*v t)) a n (next s b) (B b) p)+B b p*spike (a s b*f .root) p:=by
        funext p;simp only [pencil];dsimp only [B];grind
      rw [eq,sum_add,self,spike_sum]
    change f .root*(-pencil next (fun t=> -(g*v t)) a _ s f .root)+_+_=_
    rw [child true,child false]
    simp only [energy,hopping,weighted,pencil,B];grind

variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
/-- One simultaneous Cauchy bound for both outgoing channels. -/
theorem square_edge (α u w x y z:R)(αp:0<α)(norm:α^2=u^2+w^2):
    -(α*(x^2+y^2+z^2))≤2*x*(u*y+w*z) ∧
    2*x*(u*y+w*z)≤α*(x^2+y^2+z^2):=by
  have est(σ:R)(sg:σ^2=1):0≤α*(x^2+y^2+z^2)+σ*2*x*(u*y+w*z):=by
    have p:0≤(α*y+σ*u*x)^2:=OrderedRing.sq_nonneg
    have q:0≤(α*z+σ*w*x)^2:=OrderedRing.sq_nonneg
    have n:=congrArg (fun a:R=>x^2*a) norm
    have j:=congrArg (fun a:R=>(u^2+w^2)*x^2*a) sg
    have qt:α*(α*(x^2+y^2+z^2)+σ*2*x*(u*y+w*z))=
        (α*y+σ*u*x)^2+(α*z+σ*w*x)^2:=by grind
    apply Classical.byContradiction;intro h
    have neg:α*(x^2+y^2+z^2)+σ*2*x*(u*y+w*z)<0:=by grind
    have bad:=OrderedRing.mul_lt_mul_of_pos_left neg αp;grind
  have p:=est 1 (by grind)
  have q:=est (-1) (by grind)
  constructor <;>grind

/-- The parent may cost one unit of spin potential beyond the child.
This fixed additive price, unlike the high-spin potential, is harmless at
the critical |g|=2 and is kept in the proof. -/
theorem form_bound (next:S→Bool→S)(v A:S→R)(a:S→Bool→R)
    (posit:∀s,0<A s)(norm:∀s,(A s)^2=(a s true)^2+(a s false)^2)
    (loc:∀s,A s≤v s)(back:∀s b,A s≤v (next s b)+1)(n:Nat)(s:S)(f:V n→R):
    let X:=2*weighted next v n s f+mass next n s f;
    -X≤hopping next a n s f ∧ hopping next a n s f≤X:=by
  have bound (k:Nat)(t:S)(h:V k→R)(before:R)(low:0≤before)(ok:before≤v t+1):
      let Y:=2*weighted next v k t h+mass next k t h-before*(h .root)^2;
      -Y≤hopping next a k t h ∧ hopping next a k t h≤Y:=by
    induction k generalizing t before with
    | zero=>
      have vpos:=Std.le_trans (Preorder.le_of_lt (posit t)) (loc t)
      have sq:0≤(h .root)^2:=OrderedRing.sq_nonneg
      have extra:=OrderedRing.mul_nonneg vpos sq
      have e:=OrderedRing.mul_le_mul_of_nonneg_right ok sq
      simp only [weighted,mass,hopping];constructor <;>grind
    | succ k ih=>
      let hr:=h .root;let B:=fun (b:Bool)(p:V k)=>h (.child b p)
      have plus:=ih (next t true) (B true) (A t) (Preorder.le_of_lt (posit t)) (back t true)
      have minus:=ih (next t false) (B false) (A t) (Preorder.le_of_lt (posit t)) (back t false)
      have cross:=square_edge (A t) (a t true) (a t false) hr (B true .root) (B false .root) (posit t) (norm t)
      have sq:0≤hr^2:=OrderedRing.sq_nonneg
      have vbd:A t+before≤2*v t+1:=by have e:=loc t;grind
      have budget:=OrderedRing.mul_le_mul_of_nonneg_right vbd sq
      simp only [weighted,mass,hopping] at *
      dsimp only [B,hr] at *
      constructor <;>grind
  have vpos:=Std.le_trans (Preorder.le_of_lt (posit s)) (loc s)
  have root:=bound n s f 0 (by grind) (by grind)
  simp only [Semiring.zero_mul] at root;dsimp only;grind
#print axioms physical_form
#print axioms form_bound
end LQG.Canonical.SpinForm
