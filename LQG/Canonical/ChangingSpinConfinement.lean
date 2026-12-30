import LQG.Canonical.ChangingSpinComplexThreshold
/-! Supercritical spin confinement without a claim of compact
resolvent. The estimate controls probability in HIGH SPIN, not the
length of the history word (arbitrarily many lowering moves can stay
at j=1/2). Valid for arbitrary complex packets, including interference
between nonradial states, and for the true finite Hamiltonian matrix. -/
namespace LQG.Canonical.SpinForm
open Lean.Grind Std ConeHP ConePencil
variable {X R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
def cutoff (S t:Nat):R:=if S≤t+1 then 1 else 0
def tailC(S n t:Nat)(f:V n→R×R):R:=
  weighted nextT (cutoff S) n t (rx f)+weighted nextT (cutoff S) n t (ix f)
def potentialC {J:RatLift R}(Q:Roots J)(n t:Nat)(f:V n→R×R):R:=
  weighted nextT (onSite Q) n t (rx f)+weighted nextT (onSite Q) n t (ix f)
theorem site_floor {J:RatLift R}(Q:Roots J)(S t:Nat):
    (S:R)*cutoff S t≤2*onSite Q t:=by
  unfold cutoff;split
  · rename_i h
    have hq:=Rat.natCast_le_natCast.mpr h
    have p: J.f (S:Rat)≤J.f ((t+1:Nat):Rat):=J_mono J _ _ hq
    rw [J_nat J S] at p
    let k:Rat:=((t+1:Nat):Rat)/2
    have dbl:k+k=((t+1:Nat):Rat):=by dsimp [k];grind
    have eq:=congrArg J.f dbl
    rw [J.plus] at eq
    have v:J.f k≤onSite Q t:=(on_bounds Q _).1
    grind
  · have pos:0≤onSite Q t:=Q.nonneg _ (cas_nneg _);grind
theorem tail_moment {J:RatLift R}(Q:Roots J)(S n t:Nat)(f:V n→R):
    (S:R)*weighted nextT (cutoff S) n t f≤2*weighted nextT (onSite Q) n t f:=by
  induction n generalizing t with
  | zero=>
    have e:=OrderedRing.mul_le_mul_of_nonneg_right (site_floor Q S t) (OrderedRing.sq_nonneg (a:=f .root))
    simp only [weighted];grind
  | succ n ih=>
    have e:=OrderedRing.mul_le_mul_of_nonneg_right (site_floor Q S t) (OrderedRing.sq_nonneg (a:=f .root))
    have p:=ih (nextT t true) (fun w=>f (.child true w))
    have q:=ih (nextT t false) (fun w=>f (.child false w))
    simp only [weighted];grind
theorem two_sided (g:R){J:RatLift R}(Q:Roots J)(n t:Nat)(f:V n→R):
    (g-2)*weighted nextT (onSite Q) n t f-mass nextT n t f≤eng Q g n t f ∧
    eng Q g n t f≤(g+2)*weighted nextT (onSite Q) n t f+mass nextT n t f:=by
  have p:=coefficients Q
  have e:=form_bound nextT (onSite Q) (outgoing Q) (signed Q) p.1 p.2.1 p.2.2.1 p.2.2.2.1 n t f
  dsimp only [eng,energy];dsimp only at e;constructor <;>grind

/-- Energy-moment bound for both signs of the diagonal. -/
theorem casimir_control {J:RatLift R}(Q:Roots J)(g:R)(n t:Nat)(f:V n→R×R):
    let e:=(expectationC nextT (onSite Q) (signed Q) g n t f).1
    (g-2)*potentialC Q n t f≤e+normC n f ∧ -(g+2)*potentialC Q n t f≤normC n f-e:=by
  have x:=two_sided g Q n t (rx f);have y:=two_sided g Q n t (ix f)
  dsimp only;rw [expectation_split,norm_split nextT n t]
  dsimp only [potentialC,Prod.fst];constructor <;>grind
/-- If g>2, bounded mean energy forces a O(1/S) tail for twice-spin
2j≥S. The estimate is stated without division (and still valid at S=0). -/
theorem spin_tight {J:RatLift R}(Q:Roots J)(g E:R)(hg:2<g)(S n t:Nat)(f:V n→R×R)
    (he:(expectationC nextT (onSite Q) (signed Q) g n t f).1≤E*normC n f):
    (g-2)*(S:R)*tailC S n t f≤2*(E+1)*normC n f:=by
  have x:=tail_moment Q S n t (rx f);have y:=tail_moment Q S n t (ix f)
  have d:(S:R)*tailC S n t f≤2*potentialC Q n t f:=by dsimp [tailC,potentialC];grind
  have gain:=OrderedRing.mul_le_mul_of_nonneg_left d (show 0≤g-2 by grind)
  have bound:=(casimir_control Q g n t f).1;grind
theorem spin_tight_negative {J:RatLift R}(Q:Roots J)(g E:R)(hg:g< -2)(S n t:Nat)(f:V n→R×R)
    (he: -E*normC n f≤(expectationC nextT (onSite Q) (signed Q) g n t f).1):
    (-g-2)*(S:R)*tailC S n t f≤2*(E+1)*normC n f:=by
  have x:=tail_moment Q S n t (rx f);have y:=tail_moment Q S n t (ix f)
  have d:(S:R)*tailC S n t f≤2*potentialC Q n t f:=by dsimp [tailC,potentialC];grind
  have gain:=OrderedRing.mul_le_mul_of_nonneg_left d (show 0≤ -g-2 by grind)
  have bound:=(casimir_control Q g n t f).2;grind
#print axioms casimir_control
#print axioms spin_tight
#print axioms spin_tight_negative
end LQG.Canonical.SpinForm
