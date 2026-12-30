import LQG.Canonical.ChangingSpinNegativeMultiplicity
/-! No collapse from having many grafts: the parameter space actually
is R^N and embeds linearly. The normalized Rayleigh quotient is the
SAME strictly negative number for every nonzero vector there. The
uniform distance from zero matters for distinguishing an essential
negative part from a sequence of levels that could approach zero. -/
namespace LQG.Canonical.RiccatiTrial
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def tape (N:Nat)(c:Fin N→R)(k:Nat):R:=if h:k<N then c ⟨k,h⟩ else 0
def negFrame{J:RatLift R}(Q:Roots J)(N:Nat)(c:Fin N→R):V (28+N)→R:=superpose (sideBlock Q) (tape N c) N
theorem mass_copy {J:RatLift R}(Q:Roots J)(c:Nat→R)(N:Nat):
    mass nextT (28+N) 0 (superpose (sideBlock Q) c N)=normCoeffs c N*mass nextT 29 0 (bareBlock Q):=by
  unfold mass;rw [superpose_W]
  dsimp only [sideBlock,bareBlock]
  rw [place_weight nextT _ 24 4 2,place_weight nextT _ 24 5 0]
  rfl
private theorem mass_root(n t:Nat)(f:V n→R):(f .root)^2≤mass nextT n t f:=by
  induction n generalizing t with
  | zero=>simp only [mass,weighted,Semiring.one_mul];exact Std.le_refl _
  | succ n ih=>
    have a:=ih (nextT t true) (fun p=>f (.child true p))
    have b:=ih (nextT t false) (fun p=>f (.child false p))
    have s:0≤(f (.child true .root))^2:=OrderedRing.sq_nonneg
    have v:0≤(f (.child false .root))^2:=OrderedRing.sq_nonneg
    change _≤1*(f .root)^2+mass nextT n (nextT t true) (fun p=>f (.child true p))+
      mass nextT n (nextT t false) (fun p=>f (.child false p));grind
theorem positive_mass {J:RatLift R}(Q:Roots J):0<mass nextT 29 0 (bareBlock Q):=by
  dsimp only [mass,bareBlock]
  rw [place_weight nextT (fun _=>1) 24 5 0]
  change 0<mass nextT 24 6 (test Q U 24 6)
  have nn:=mass_root 24 6 (test Q U 24 6)
  change (1:R)^2≤_ at nn;grind
noncomputable def blockEnergy {J:RatLift R}(Q:Roots J)(g:R):R:=
  eng Q g 29 0 (bareBlock Q)*(mass nextT 29 0 (bareBlock Q))⁻¹
theorem rayleigh {J:RatLift R}(Q:Roots J)(g:R)(N:Nat)(c:Fin N→R):
    eng Q g (28+N) 0 (negFrame Q N c)=blockEnergy Q g*mass nextT (28+N) 0 (negFrame Q N c):=by
  have m:=Field.inv_mul_cancel (Preorder.ne_of_gt (positive_mass Q))
  have e:=congrArg (fun t:R=>eng Q g 29 0 (bareBlock Q)*normCoeffs (tape N c) N*t) m
  dsimp only [negFrame,blockEnergy];rw [copy_energy,mass_copy];grind
theorem uniform_negative {J:RatLift R}(Q:Roots J)(g:R)(hi:g≤J.f gRat):blockEnergy Q g<0:=by
  have m:=Field.IsOrdered.inv_pos_iff.mpr (positive_mass Q)
  have h:=OrderedRing.mul_lt_mul_of_pos_right (actual_negative Q g hi) m;unfold blockEnergy;grind
theorem frame_linear {J:RatLift R}(Q:Roots J)(N:Nat)(a b:R)(c d:Fin N→R)(p:V (28+N)):
    negFrame Q N (fun k=>a*c k+b*d k) p=a*negFrame Q N c p+b*negFrame Q N d p:=by
  have t:tape N (fun k=>a*c k+b*d k)=fun k=>a*tape N c k+b*tape N d k:=by
    funext k;by_cases h:k<N <;>simp only [tape,h,dite_true,dite_false] <;>grind
  unfold negFrame;rw [t];exact linear_packet _ _ _ a b N p
theorem trivial_kernel {J:RatLift R}(Q:Roots J)(N:Nat)(c:Fin N→R)(zero:∀p,negFrame Q N c p=0):
    ∀k:Fin N,c k=0:=by
  intro k
  apply Classical.byContradiction;intro nz
  have pos:0<normCoeffs (tape N c) N:=(touched _ N).2 k.val k.isLt (by simpa only [tape,dite_eq_left k.isLt] using nz)
  have big:=OrderedRing.mul_pos pos (positive_mass Q)
  have impossible:=mass_copy Q (tape N c) N
  change mass nextT (28+N) 0 (negFrame Q N c)=_ at impossible
  rw [funext zero] at impossible
  change weighted nextT (fun _=>1) _ 0 (fun _=>(0:R))=_ at impossible
  rw [zerosW] at impossible;grind
#print axioms rayleigh
#print axioms trivial_kernel
#print axioms uniform_negative
end LQG.Canonical.RiccatiTrial
