import LQG.Canonical.ChangingSpinMagneticGauge
import LQG.Canonical.ChangingSpinComplexThreshold
/-! Positivity of the actual signed resolvent after the word sign gauge.
A nonnegative finite source has a nonnegative response at the fixed real
spectral parameter −2 throughout g≥2. The proof uses the negative part
and the global coercive bound; the raw diagonal is NOT row dominant. -/
namespace LQG.Canonical.BareEdge
open Lean.Grind Std ConePencil SpinForm ConeHP
variable {R S:Type} [Field R] [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem point_scale (n:Nat)(c:R)(f:V n→R):
    pointSum n (fun p=>c*f p)=c*pointSum n f:=by
  induction n with | zero=>rfl | succ n ih=>simp only [pointSum,ih];grind
private theorem point_nn (n:Nat)(f:V n→R)(hf:∀p,0≤f p):0≤pointSum n f:=by
  induction n with
  | zero=>exact hf .root
  | succ n ih=>
    have u:=ih (fun p=>f (.child true p)) (fun p=>hf (.child true p))
    have d:=ih (fun p=>f (.child false p)) (fun p=>hf (.child false p))
    have z:=hf .root;change 0≤f .root+_+_;grind
theorem point_at(n:Nat)(f:V n→R)(hf:∀p,0≤f p)(p:V n):f p≤pointSum n f:=by
  induction p with
  | @root n=>cases n with
    | zero=>exact Std.le_refl _
    | succ n=>
      have u:=point_nn n (fun p=>f (.child true p)) (fun p=>hf (.child true p))
      have d:=point_nn n (fun p=>f (.child false p)) (fun p=>hf (.child false p))
      change _≤f .root+_+_;grind
  | @child n b p ih=>
    have u:=point_nn n (fun p=>f (.child true p)) (fun p=>hf (.child true p))
    have d:=point_nn n (fun p=>f (.child false p)) (fun p=>hf (.child false p))
    have z:=hf .root
    have w:=ih (fun p=>f (.child b p)) (fun p=>hf (.child b p))
    cases b <;>dsimp only [pointSum] at * <;>grind

abbrev M {J:RatLift R}(Q:Roots J)(g:R)(n t:Nat)(u:V n→R):V n→R:=
  pencil nextT (fun t=>2+g*onSite Q t) (edge Q) n t u
private theorem shifted {J:RatLift R}(Q:Roots J)(g:R)(n t:Nat)(u:V n→R)(p:V n):
 M Q g n t u p=2*u p-pencil nextT (fun t=> -(g*onSite Q t)) (fun t b=> -edge Q t b) n t u p:=by
  induction n generalizing t with
  | zero=>cases p;dsimp only [M,pencil];grind
  | succ n ih=>
    cases p with
    | root=>dsimp only [M,pencil];grind
    | child b p=>
      have h:=ih (nextT t b) (fun q=>u (.child b q)) p
      change M Q g n (nextT t b) (fun q=>u (.child b q)) p - spike (edge Q t b*u .root) p =
        2*u (.child b p)-(pencil nextT (fun t=> -(g*onSite Q t)) (fun t b=> -edge Q t b) n (nextT t b)
          (fun q=>u (.child b q)) p-spike (-edge Q t b*u .root) p)
      rw [h];cases p <;>simp only [spike] <;>grind

theorem coercive {J:RatLift R}(Q:Roots J)(g:R)(ok:2≤g)(n t:Nat)(u:V n→R):
    mass nextT n t u≤pointSum n (fun p=>u p*M Q g n t u p):=by
  let P:=pencil nextT (fun t=> -(g*onSite Q t)) (fun t b=> -edge Q t b) n t u
  have expr:(fun p=>u p*M Q g n t u p)=(fun p=>2*(u p)^2+u p*(-P p)):=by
    funext p;have s:=shifted Q g n t u p;change M Q g n t u p=2*u p-P p at s;grind
  have en:=physical_form nextT (onSite Q) (fun t b=> -edge Q t b) g n t u
  change pointSum n (fun p=>u p*(-P p))=energyMinus Q g n t u at en
  rw [expr,sum_add,point_scale,sum_sq nextT n t,en]
  have e:=critical_lower Q g ok n t (twist u)
  change -mass nextT n t (twist u)≤energy nextT (onSite Q) (signed Q) g n t (twist u) at e
  rw [physical_gauge] at e
  have w:mass nextT n t (twist u)=mass nextT n t u:=gauge_weight _ _ _ _
  rw [w] at e;grind

private theorem sub_row(next:S→Bool→S)(v:S→R)(a:S→Bool→R)(n:Nat)(t:S)(u h:V n→R)(p:V n):
    pencil next v a n t (fun p=>u p-h p) p=pencil next v a n t u p-pencil next v a n t h p:=by
  induction n generalizing t with
  | zero=>cases p;simp only [pencil];grind
  | succ n ih=>
    cases p with
    | root=>simp only [pencil];grind
    | child b p=>
      have e:=ih (next t b) (fun q=>u (.child b q)) (fun q=>h (.child b q)) p
      simp only [pencil]
      rw [e];cases p <;>simp only [spike] <;>grind
private theorem row_zero_le {J:RatLift R}(Q:Roots J)(g:R)(n t:Nat)(u:V n→R)(nn:∀p,0≤u p)(p:V n)(z:u p=0):
    M Q g n t u p≤0:=by
  induction n generalizing t with
  | zero=>cases p;dsimp only [M,pencil];rw [z];grind
  | succ n ih=>
    cases p with
    | root=>
      have w(k:Bool):=OrderedRing.mul_nonneg (Std.le_of_lt (edge_pos Q t k)) (nn (.child k .root))
      have a:=w true;have b:=w false;dsimp only [M,pencil];rw [z];grind
    | child b p=>
      have w:=ih (nextT t b) (fun q=>u (.child b q)) (fun q=>nn (.child b q)) p z
      have a:=OrderedRing.mul_nonneg (Std.le_of_lt (edge_pos Q t b)) (nn .root)
      change M Q g n (nextT t b) (fun q=>u (.child b q)) p-spike (edge Q t b*u .root) p≤0
      have z:0≤spike (edge Q t b*u .root) p:=by cases p <;>simp only [spike] <;>grind
      grind

noncomputable def pos(x:R):R:=by classical exact if 0≤x then x else 0
noncomputable def neg(x:R):R:=by classical exact if 0≤x then 0 else -x
theorem parts(x:R):0≤pos x ∧ 0≤neg x ∧ x=pos x-neg x ∧ (neg x=0 ∨ pos x=0):=by
  unfold pos neg;split <;>grind
/-- Applies in particular to (H+2)⁻¹ after gauge. No existence is
assumed except the stated row solution; the finite pencil is injective
by coercivity, hence invertible over the reals. -/
theorem inverse_positive {J:RatLift R}(Q:Roots J)(g:R)(ok:2≤g)(n t:Nat)(u:V n→R)
    (src:∀p,0≤M Q g n t u p)(p:V n):0≤u p:=by
  let v:=fun p=>pos (u p);let w:=fun p=>neg (u p)
  have eq:u=fun p=>v p-w p:=by funext q;exact (parts (u q)).2.2.1
  have row(q:V n):M Q g n t u q=M Q g n t v q-M Q g n t w q:=by
    conv=>lhs;rw [eq]
    exact sub_row _ _ _ n t v w q
  have cross(q:V n):0≤ -(w q*M Q g n t w q):=by
    have z:=src q;rw [row q] at z
    have d:=parts (u q)
    rcases d.2.2.2 with a|a
    · change w q=0 at a;rw [a];grind
    · have h:=row_zero_le Q g n t v (fun q=>(parts (u q)).1) q a
      have hh:=OrderedRing.mul_nonneg (parts (u q)).2.1 (show 0≤ -M Q g n t w q by grind)
      change 0≤neg (u q)* -M Q g n t w q at hh;dsimp only [w] at *;grind
  have c:=point_nn n (fun q=>(-1)*(w q*M Q g n t w q)) (fun q=>by have h:=cross q;grind)
  rw [point_scale] at c
  have lower:=coercive Q g ok n t w
  have atp:=point_at n (fun q=>(w q)^2) (fun _=>OrderedRing.sq_nonneg) p
  rw [sum_sq nextT n t] at atp
  have wp:w p=0:=by
    apply Classical.byContradiction;intro nz
    have s:=OrderedRing.sq_pos nz;grind
  have h:=parts (u p)
  change neg (u p)=0 at wp;grind
#print axioms coercive
#print axioms inverse_positive
end LQG.Canonical.BareEdge
