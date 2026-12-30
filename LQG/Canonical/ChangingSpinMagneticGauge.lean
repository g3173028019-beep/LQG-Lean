import LQG.Canonical.ChangingSpinFormPhysical
import LQG.Canonical.ChangingSpinTrialEmbed
/-! Exact sign gauge and diamagnetic inequality on the ORIGINAL finite graph
sections. The sign flip counts **lowering creations**, not total depth or
terminal spin. This is the algebraic input for a positivity-improving
resolvent of the infinite semibounded signed graph Hamiltonian. -/
namespace LQG.Canonical.BareEdge
open Lean.Grind Std ConePencil SpinForm ConeHP
variable {R S:Type} [Field R]
def edgeSign (b:Bool):R:=if b then 1 else -1
def phase : {n:Nat}→V n→R
  | _,.root=>1
  | _,.child b p=>edgeSign b*phase p
theorem phase_square (p:V n):(phase p:R)^2=1:=by
  induction p with
  | root=>simp only [phase];grind
  | child b p ih=>cases b <;>simp only [phase,edgeSign,Bool.false_eq_true,ite_false,ite_true] <;>grind
def twist {n:Nat}(f:V n→R)(p:V n):R:=phase p*f p
theorem involution (f:V n→R)(p:V n):twist (twist f) p=f p:=by
  have s:=phase_square (R:=R) p
  simp only [twist];grind
theorem gauge_weight (next:S→Bool→S)(v:S→R)(s:S)(f:V n→R):
    weighted next v n s (twist f)=weighted next v n s f:=by
  induction n generalizing s with
  | zero=>simp only [weighted,twist,phase];grind
  | succ n ih=>
    let B:=fun b (p:V n)=>f (.child b p)
    have cl(b:Bool): (fun (p:V n)=>twist f (.child b p))=fun p=>edgeSign b*twist (B b) p:=by
      funext p;dsimp only [twist,phase,B];grind
    simp only [weighted]
    rw [cl true,cl false,w_scale,w_scale,ih,ih]
    simp only [twist,phase,edgeSign,B,Bool.false_eq_true,ite_false,ite_true];grind
theorem gauge_hop (next:S→Bool→S)(a:S→Bool→R)(s:S)(f:V n→R):
    hopping next a n s (twist f)=hopping next (fun t b=>a t b*edgeSign b) n s f:=by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    let B:=fun b (p:V n)=>f (.child b p)
    have cl(b:Bool): (fun (p:V n)=>twist f (.child b p))=fun p=>edgeSign b*twist (B b) p:=by
      funext p;dsimp only [twist,phase,B];grind
    simp only [hopping]
    rw [cl true,cl false,h_scale,h_scale,ih,ih]
    simp only [twist,phase,edgeSign,B,Bool.false_eq_true,ite_false,ite_true];grind
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def edge {J:RatLift R}(Q:Roots J)(t:Nat)(b:Bool):R:=Q.magnitude (ShellRates.rate (t+1) b)
theorem edge_pos {J:RatLift R}(Q:Roots J)(t:Nat)(b:Bool):0<edge Q t b:=by
  have r:=ShellRates.all_positive (t+1) b
  have h:=J_mul_pos J _ r
  have sq:=Q.square _ (Rat.le_of_lt r)
  have pos:=Q.nonneg _ (Rat.le_of_lt r)
  unfold edge
  apply Classical.byContradiction
  intro no; have z:Q.magnitude (ShellRates.rate (t+1) b)=0:=by grind
  rw [z] at sq;grind
theorem edge_gauge {J:RatLift R}(Q:Roots J)(t:Nat)(b:Bool):
    signed Q t b*edgeSign b= -edge Q t b:=by
  cases b <;>simp only [signed,edgeSign,edge,Bool.false_eq_true,ite_false,ite_true] <;>grind
abbrev energyMinus {J:RatLift R}(Q:Roots J)(g:R)(n t:Nat)(f:V n→R):R:=
  energy nextT (onSite Q) (fun t b=> -edge Q t b) g n t f
theorem physical_gauge {J:RatLift R}(Q:Roots J)(g:R)(n t:Nat)(f:V n→R):
    energy nextT (onSite Q) (signed Q) g n t (twist f)=energyMinus Q g n t f:=by
  unfold energyMinus energy
  rw [gauge_weight,gauge_hop];simp only [edge_gauge]
noncomputable def mag(x:R):R:=by classical exact if 0≤x then x else -x
theorem mag_nn(x:R):0≤mag x:=by unfold mag;split <;>grind
theorem mag_sq(x:R):(mag x)^2=x^2:=by unfold mag;split <;>grind
theorem mag_ge(x:R):x≤mag x:=by unfold mag;split <;>grind
theorem mag_mul_bound (x y:R):x*y≤mag x*mag y:=by
  have X:=mag_nn x;have Y:=mag_nn y
  unfold mag at *
  split <;>split <;>rename_i hx hy <;>first
    | grind
    | have H:=OrderedRing.mul_nonneg (show 0≤ -x by grind) (show 0≤y by grind);grind
    | have H:=OrderedRing.mul_nonneg (show 0≤x by grind) (show 0≤ -y by grind);grind
theorem w_mag(next:S→Bool→S)(v:S→R)(n:Nat)(s:S)(f:V n→R):
    weighted next v n s (fun p=>mag (f p))=weighted next v n s f:=by
  induction n generalizing s with
  | zero=>simp only [weighted,mag_sq]
  | succ n ih=>simp only [weighted,mag_sq,ih]
theorem diamagnetic {J:RatLift R}(Q:Roots J)(g:R)(n t:Nat)(f:V n→R):
    energyMinus Q g n t (fun p=>mag (f p))≤energyMinus Q g n t f:=by
  have h(n:Nat)(t:Nat)(f:V n→R):hopping nextT (fun t b=> -edge Q t b) n t (fun p=>mag (f p))≤
      hopping nextT (fun t b=> -edge Q t b) n t f:=by
    induction n generalizing t with
    | zero=>exact Std.le_refl _
    | succ n ih=>
      have l:=ih (nextT t true) (fun p=>f (.child true p))
      have r:=ih (nextT t false) (fun p=>f (.child false p))
      have b(k:Bool):=OrderedRing.mul_le_mul_of_nonneg_left
          (mag_mul_bound (f .root) (f (.child k .root))) (Std.le_of_lt (edge_pos Q t k))
      have u:=b true;have d:=b false;dsimp only [hopping] at ⊢;grind
  dsimp only [energyMinus,energy];rw [w_mag];have hh:=h n t f;grind
#print axioms physical_gauge
#print axioms diamagnetic
end LQG.Canonical.BareEdge
