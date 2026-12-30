import LQG.Canonical.ChangingSpinAllHistoryEstimate
/-! Uniform bulk diagonal Green law, without restricting the spin history.
The terminal doubled spin and available outer generations alone control
the error. The bare spin-1/2 root, all earlier visits to it, and the
relative numbers of raising and lowering steps may be entirely arbitrary.
The spectral line is the upper imaginary ray through the rescaled
diagonal g. -/
namespace LQG.Canonical.OrderedTrace
open Lean.Grind Std ConeHP ConePencil SpinForm BulkSpin WordWard
variable {K R : Type} [CommRing K] [Field R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast

def errorA (G h:R):R := 4*(1+8*h^2)*h^2*(G+3*h)+26*h^3
def errorB (h:R):R := 4*(1+8*h^2)*h+2*h

theorem all_history_rate {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)(star:Adj L N)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (ConeHP.value L p)^2=size p)
    (g G v:R)(hg:-G≤g ∧ g≤G)(vp:0<v)(small:4*v≤1)(σ:Nat→Bool)(i d k:Nat)
    (outside:4*k+1≤tipAt σ i)(wide:(k+1)*(4*k+1)≤tipAt σ i+1):
    let h:=(v⁻¹-v)⁻¹
    ((k:R)+1)*N.norm (full L Q g g (v⁻¹-v) σ i (d+2*k)-interior L v)≤errorA G h+errorB h := by
  let T:=tipAt σ i;let h:=(v⁻¹-v)⁻¹;let q:=4*h^2;let e:=variation (R:=R) (4*k) T
  let B₁:=4*(1+8*h^2)*h;let B₂:=2*h
  have b:=all_estimate L N Q star embed coords g G v hg vp small σ i d k outside
  have lin:N.norm (full L Q g g (v⁻¹-v) σ i (d+2*k)-interior L v)≤
      errorA G h*e+B₁*q^(2*k)+B₂*q^k:=by
    change _≤2*((1+8*h^2)*(2*h^2*(G*e+3*e*h)+2*h*q^(2*k))+13*e*h^3)+2*h*q^k at b
    unfold errorA;dsimp only [B₁,B₂];grind
  obtain ⟨yp,fr,_,_⟩:=branch_value L N embed v vp small
  have hn:0≤h:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr yp)
  have s:0≤h^2:=OrderedRing.sq_nonneg
  have q0:0≤q:=by dsimp only [q];grind
  have qh:2*q≤1:=by dsimp only [q,h];grind
  have e1:=geometric q q0 (by grind) k
  have e2:=geometric q q0 (by grind) (2*k)
  have qn (n:Nat):0≤q^n:=by
    induction n with
    | zero=>rw [Semiring.pow_zero];grind
    | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih q0
  have kn:0≤(k:R):=OrderedRing.natCast_nonneg
  have sub:=OrderedRing.mul_nonneg kn (qn (2*k))
  rw [Semiring.natCast_mul] at e2
  have e2':((k:R)+1)*q^(2*k)≤1:=by grind
  have t0:0≤(T:R):=OrderedRing.natCast_nonneg;have tp:0<(T:R)+1:=by grind
  have safe:=J_mono J _ _ (Rat.natCast_le_natCast.mpr wide)
  rw [J_nat,J_nat,Semiring.natCast_mul,Semiring.natCast_succ,Semiring.natCast_succ,Semiring.natCast_succ] at safe
  change ((k:R)+1)*((4*k:Nat)+1:R)≤(T:R)+1 at safe
  have den:=OrderedRing.mul_le_mul_of_nonneg_right safe (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr tp))
  have unit:=Field.mul_inv_cancel (Preorder.ne_of_gt tp)
  have localWeight:((k:R)+1)*e≤1:=by dsimp only [e,variation];grind
  have z:0≤G+3*h:=by grind
  have A0:0≤errorA G h:=by
    have a:=OrderedRing.mul_nonneg (show 0≤1+8*h^2 by grind) s
    have b:=OrderedRing.mul_nonneg a z;have c:=OrderedRing.mul_nonneg s hn
    dsimp only [errorA];grind
  have b10:0≤B₁:=by have a:=OrderedRing.mul_nonneg (show 0≤1+8*h^2 by grind) hn;dsimp only [B₁];grind
  have b20:0≤B₂:=by dsimp only [B₂];grind
  have r:=OrderedRing.mul_le_mul_of_nonneg_left localWeight A0
  have s₁:=OrderedRing.mul_le_mul_of_nonneg_left e2' b10
  have s₂:=OrderedRing.mul_le_mul_of_nonneg_left e1 b20
  have res:=OrderedRing.mul_le_mul_of_nonneg_left lin (show 0≤(k:R)+1 by grind)
  change _≤errorA G h+errorB h
  have total:errorB h=B₁+B₂:=rfl
  grind

theorem all_history_law {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)(star:Adj L N)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (ConeHP.value L p)^2=size p)
    (arch:archimedean R)(g G v:R)(hg:-G≤g ∧ g≤G)(vp:0<v)(small:4*v≤1)(ε:R)(pos:0<ε):
    ∃k T₀:Nat,∀(σ:Nat→Bool)(i:Nat),T₀≤tipAt σ i→∀d:Nat,
      N.norm (full L Q g g (v⁻¹-v) σ i (d+2*k)-interior L v)<ε:=by
  let h:=(v⁻¹-v)⁻¹;let C:=errorA G h+errorB h
  obtain ⟨k,sk⟩:=arch (C*ε⁻¹)
  let T₀:=4*k+1+(k+1)*(4*k+1)
  refine ⟨k,T₀,?_⟩
  intro σ i hi d
  have s:=all_history_rate L N Q star embed coords g G v hg vp small σ i d k
    (by dsimp only [T₀] at hi;omega) (by dsimp only [T₀] at hi;omega)
  change ((k:R)+1)*_≤C at s
  have gt:=OrderedRing.mul_lt_mul_of_pos_right sk pos
  have u:=Field.inv_mul_cancel (Preorder.ne_of_gt pos);have cv:=congrArg (fun a:R=>C*a) u
  apply Classical.byContradiction;intro no
  have tn:0≤(k:R):=OrderedRing.natCast_nonneg
  have cmp:ε≤N.norm (full L Q g g (v⁻¹-v) σ i (d+2*k)-interior L v):=by grind
  have bad:=OrderedRing.mul_le_mul_of_nonneg_left cmp (show 0≤(k:R)+1 by grind);grind

#print axioms all_history_law
end LQG.Canonical.OrderedTrace
