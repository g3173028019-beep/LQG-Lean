import LQG.Phenomenology.ThiemannRiggingTrace

/-! # Why a single finite vertex counterterm cannot restore positivity
Positive-wave tests ψδ(v,y)=max(1−v/δ,0) all have the same vertex
value 1. Outside their support the renormalized radial integrand is
−1/v. Every dyadic annulus costs at least 1/4 in the *physical finite
part*, without assuming any particular Riemann mesh or logarithm
convention. This concerns the simple scalar finite-part prescription,
not positivity of the original regulated operators. -/
namespace LQG.Phenomenology.TRShellCore
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

noncomputable def vertexTent (d v:R):R:=by
  classical
  exact if v≤d then 1-v/d else 0
noncomputable def tentPair (d v _y:R):R:=vertexTent d v*vertexTent d v

theorem rightSum_upper {a b l h:R}(p:Partition R a b)(L:l≤a)(H:b≤h)(C:R)(f:R→R)
    (cap:∀v,l<v→v≤h→f v≤C):
    rightSum p f≤C*(b-a):=by
  induction p with
  | empty=>simp [rightSum];grind
  | @step a y b P q ih=>
    have Z:l<y:=Preorder.lt_of_le_of_lt L P
    have hy:=le_trans (ordered q) H
    have J:=ih (le_of_lt Z) H
    have M:=OrderedRing.mul_le_mul_of_nonneg_left (cap y Z hy) (show 0≤y-a by grind)
    simp only [rightSum];grind

theorem tent_origin {d:R}(D:0<d):tentPair d 0 0=1:=by
  classical
  simp [tentPair,vertexTent,le_of_lt D,Field.div_eq_mul_inv];grind

private theorem tent_range {d v:R}(D:0<d)(V:0<v)(U:v≤d):0≤vertexTent d v ∧ vertexTent d v≤1:=by
  classical
  have I:=Field.mul_inv_cancel (Preorder.ne_of_gt D)
  have L:=OrderedRing.mul_le_mul_of_nonneg_right U (le_of_lt (Field.IsOrdered.inv_pos_iff.mpr D))
  have N:=OrderedRing.mul_nonneg (le_of_lt V) (le_of_lt (Field.IsOrdered.inv_pos_iff.mpr D))
  simp only [vertexTent,if_pos U,Field.div_eq_mul_inv]
  constructor <;> grind

theorem tent_inside {d v:R}(D:0<d)(V:0<v)(U:v≤d):
    radialRemainder (tentPair d) v≤0:=by
  have ⟨L,M⟩:=tent_range D V U
  have K:=OrderedRing.mul_nonneg (show 0≤1-vertexTent d v by grind) (show 0≤1+vertexTent d v by grind)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right V).mp
  unfold radialRemainder
  rw [Field.div_mul_cancel (Preorder.ne_of_gt V),tent_origin D]
  unfold tentPair;grind

theorem tent_outside {d v:R}(D:0<d)(V:d≤v):radialRemainder (tentPair d) v= -(1/v):=by
  classical
  have t:vertexTent d v=0:=by
    by_cases H:v≤d
    · have e:=Std.le_antisymm H V
      have I:=Field.mul_inv_cancel (Preorder.ne_of_gt D)
      rw [e];simp only [vertexTent,if_pos (le_refl d),Field.div_eq_mul_inv];grind
    · simp only [vertexTent,if_neg H]
  rw [radialRemainder,tent_origin D];unfold tentPair;rw [t];simp only [Field.div_eq_mul_inv];grind

private theorem rcpr_order {x y:R}(X:0<x)(XY:x≤y):1/y≤1/x:=by
  have Y:=Preorder.lt_of_lt_of_le X XY
  have Xc:1/x*x=1:=Field.div_mul_cancel (Preorder.ne_of_gt X)
  have Yc:1/y*y=1:=Field.div_mul_cancel (Preorder.ne_of_gt Y)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (OrderedRing.mul_pos X Y)).mp
  calc _=x*(1/y*y):=by grind
       _≤y*(1/x*x):=by rw [Xc,Yc];grind
       _=_:=by grind

def annulusCount (n:Nat):R:=n.rec 0 (fun _ x=>x+1)

inductive Annuli (R:Type)[Field R][LT R] : Nat→R→R→Type where
| done (a:R):Annuli R 0 a a
| step {n:Nat}{a b:R}(mesh:Partition R a (a+a))(tail:Annuli R n (a+a) b):Annuli R (n+1) a b

def annularSum {n:Nat}{a b:R}(s:Annuli R n a b)(f:R→R):R:=match s with
| .done _=>0
| .step p t=>rightSum p f+annularSum t f

theorem annulus_cost {a d:R}(D:0<d)(A:d≤a)(p:Partition R a (a+a)):
    2*rightSum p (radialRemainder (tentPair d))≤ -1:=by
  have U:=Preorder.lt_of_lt_of_le D A
  have P:0<a+a:=by grind
  have C:=rightSum_upper p (le_refl a) (le_refl (a+a)) (-(1/(a+a))) (radialRemainder (tentPair d)) (fun v av vb=>by
    rw [tent_outside D (le_trans A (le_of_lt av))]
    have K:=rcpr_order (Preorder.lt_trans U av) vb;grind)
  have e:1/(a+a)*(a+a)=1:=Field.div_mul_cancel (Preorder.ne_of_gt P)
  grind

theorem trial_cost {n:Nat}{a b d:R}(D:0<d)(A:d≤a)(s:Annuli R n a b):
    2*annularSum s (radialRemainder (tentPair d))≤ -annulusCount (R:=R) n:=by
  induction s with
  | done=>change 2*(0:R)≤ -(0:R);grind
  | @step n a b mesh t ih=>
    have K:=annulus_cost D A mesh
    have B:d≤a+a:=by grind
    have J:=ih B
    change 2*(rightSum mesh (radialRemainder (tentPair d))+annularSum t (radialRemainder (tentPair d)))≤ -(annulusCount (R:=R) n+1);grind

/-- The integral finite part J is half the following raw radial sum.
Consequently J≤−n/4 on every mesh of a tent of width d=B/2^n, at
fixed trace. A fixed finite multiple of that trace cannot repair it. -/
theorem no_vertex_counterterm_witness {n:Nat}{d B:R}(D:0<d)
    (lo:Partition R 0 d)(hi:Annuli R n d B):
    tentPair d 0 0=1 ∧
    2*(rightSum lo (radialRemainder (tentPair d))+annularSum hi (radialRemainder (tentPair d)))≤ -annulusCount (R:=R) n:=by
  have L:=rightSum_upper lo (le_refl (0:R)) (le_refl d) 0 _ (fun v p q=>tent_inside D p q)
  have J:=trial_cost D (le_refl d) hi
  exact ⟨tent_origin D,by grind⟩


/-- Each dyadic depth really occurs inside a fixed positive cutoff B.
Thus the preceding witness does not rely on the existence of meshes as
an unproved premise that could fail for large n. -/
theorem fixed_cutoff_annuli {B:R}(Bpos:0<B)(n:Nat):
    ∃ d:R,0<d ∧ Nonempty (Annuli R n d B):=by
  induction n with
  | zero=>exact ⟨B,Bpos,⟨.done B⟩⟩
  | succ n ih=>
    obtain ⟨d,D,⟨t⟩⟩:=ih
    let a:=d/2
    have two:(0:R)<2:=by have J:=OrderedRing.zero_lt_one (R:=R);grind
    have H:0<a:=by
      dsimp only [a];rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_pos D (Field.IsOrdered.inv_pos_iff.mpr two)
    have eq:a+a=d:=by
      have Z:d/2*2=d:=Field.div_mul_cancel (Preorder.ne_of_gt two)
      dsimp only [a];grind
    have T:Annuli R n (a+a) B:=by rw [eq];exact t
    exact ⟨a,H,⟨.step (.step (by grind : a<a+a) (.empty (a+a))) T⟩⟩

theorem arbitrary_fixed_cutoff_cost {B:R}(Bpos:0<B)(n:Nat):
    ∃ d:R,∃ lo:Partition R 0 d,∃ hi:Annuli R n d B,
    tentPair d 0 0=1 ∧
    2*(rightSum lo (radialRemainder (tentPair d))+annularSum hi (radialRemainder (tentPair d)))≤
      -annulusCount (R:=R) n:=by
  obtain ⟨d,D,⟨hi⟩⟩:=fixed_cutoff_annuli Bpos n
  let lo:Partition R 0 d:=.step D (.empty d)
  exact ⟨d,lo,hi,no_vertex_counterterm_witness D lo hi⟩

end LQG.Phenomenology.TRShellCore
#print axioms LQG.Phenomenology.TRShellCore.no_vertex_counterterm_witness

#print axioms LQG.Phenomenology.TRShellCore.arbitrary_fixed_cutoff_cost
