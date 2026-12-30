import LQG.Geometry.TetraShapeTomography
/-! Every point of the measured four-half-spin shape ellipsoid is
realizable by at most two pure Gauss states. A square-root hypothesis
only expresses the usual scalar-field fact that nonnegative reals have
square roots. No assumption about spectral completeness of a density
matrix or an externally supplied two-level Bloch model is needed. -/
namespace LQG.Geometry.TetraShapeRealization
open Lean.Grind Std
open LQG.Geometry.TetraShapePolarization LQG.Geometry.TetraShapeTomography
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def HasRoots (R:Type) [Field R] [LE R] := ∀x:R,0≤x→∃s:R,s*s=x

theorem sq_nonneg (x:R) : 0≤x^2 := by
  by_cases h:0≤x
  · have hh:=OrderedRing.mul_nonneg h h;grind
  · have hh:=OrderedRing.mul_nonneg_of_nonpos_of_nonpos (show x≤0 by grind) (show x≤0 by grind);grind

theorem parameters (s:List (State R)) : 0≤sumF s X ∧ 0≤sumF s Y := by
  induction s with
  | nil=>simp [sumF] <;> grind
  | cons v s ih=>
    have x:=sq_nonneg v.x;have xi:=sq_nonneg v.xi;have y:=sq_nonneg v.y;have yi:=sq_nonneg v.yi
    simp only [sumF,List.map_cons,List.sum_cons] at ih ⊢;unfold X Y at *;grind

theorem realize (roots:HasRoots R) (a b c d:R) (ha:0≤a) (hb:0≤b) (hg:c^2+d^2≤a*b) :
    ∃s:List (State R),s.length≤2 ∧ sumF s X=a ∧ sumF s Y=b ∧ sumF s C=c ∧ sumF s D=d := by
  by_cases hz:a=0
  · subst a
    have cc:=sq_nonneg c;have dd:=sq_nonneg d
    have c0:c=0:=by
      apply Classical.byContradiction;intro hn;have hi:=Field.mul_inv_cancel hn
      have hc:c^2=0:=by grind
      have h:=congrArg (fun z=>z*c⁻¹*c⁻¹) hc;grind
    have d0:d=0:=by
      apply Classical.byContradiction;intro hn;have hi:=Field.mul_inv_cancel hn
      have hd:d^2=0:=by grind
      have h:=congrArg (fun z=>z*d⁻¹*d⁻¹) hd;grind
    obtain ⟨s,hs⟩:=roots b hb
    refine ⟨[⟨0,0,s,0⟩],by simp,?_⟩
    simp [sumF,X,Y,C,D];grind
  · obtain ⟨r,hr⟩:=roots a ha
    obtain ⟨q,hq⟩:=roots (a*b-c^2-d^2) (by grind)
    have hr0:r≠0:=by intro e;rw [e] at hr;grind
    have zi:=Field.mul_inv_cancel hr0
    let s:List (State R):=[⟨r,0,c*r⁻¹,d*r⁻¹⟩,⟨0,0,q*r⁻¹,0⟩]
    have sumy:(c*r⁻¹)^2+(d*r⁻¹)^2+(q*r⁻¹)^2=b := by
      calc
        _=(c^2+d^2+q*q)*(r⁻¹)^2 := by grind
        _=a*b*(r⁻¹)^2 := by rw [hq];grind
        _=b := by rw [←hr];grind
    refine ⟨s,by simp [s],?_⟩
    simp only [s,sumF,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,X,Y,C,D];grind

theorem cone (h b1 b2 b3 q:R) (hp:0≤h) (hs:b1+b2+b3=3*h)
    (he:2*((b1-h)^2+(b2-h)^2+(b3-h)^2)+q^2≤3*h^2) :
    0≤3*b1 ∧ 0≤2*h-b1 ∧ (b3-b2)^2+q^2≤(3*b1)*(2*h-b1) := by
  have eq:3*h^2-2*((b1-h)^2+(b2-h)^2+(b3-h)^2)-q^2=
    (3*b1)*(2*h-b1)-(b3-b2)^2-q^2 :=by rw [show b3=3*h-b1-b2 by grind];grind
  have hz:=sq_nonneg (b3-b2);have hq:=sq_nonneg q
  have hpos:0≤b1*(2*h-b1):=by grind
  have rr:=OrderedRing.mul_nonneg_iff.mp hpos
  constructor <;> grind

theorem measured_iff (roots:HasRoots R) (h b1 b2 b3 q:R) :
    (∃s:List (State R),s.length≤2 ∧ H s=h ∧ B1 s=b1 ∧ B2 s=b2 ∧ B3 s=b3 ∧ Q4 s=q) ↔
    0≤h ∧ b1+b2+b3=3*h ∧ 2*((b1-h)^2+(b2-h)^2+(b3-h)^2)+q^2≤3*h^2 := by
  constructor
  · rintro ⟨s,_,rfl,rfl,rfl,rfl,rfl⟩
    have ha:=parameters s;have hm:=mixture_readings s;have hr:=reconstruct s
    exact ⟨by grind,hr.2.2.2.2,mixed_bound s⟩
  · rintro ⟨hh,hs,he⟩;have hc:=cone h b1 b2 b3 q hh hs he
    let l:=(24:R)⁻¹
    have zi:(24:R)*l=1:=Field.mul_inv_cancel (by have h:=OrderedRing.zero_lt_one (R:=R);grind)
    have lp:0≤l:=by
      have h:0<(24:R)*l:=by rw [zi];exact OrderedRing.zero_lt_one
      have hz:=OrderedRing.mul_pos_iff.mp h;grind
    have det:=OrderedRing.mul_le_mul_of_nonneg_left hc.2.2 (sq_nonneg l)
    obtain ⟨s,hlen,hX,hY,hC,hD⟩:=realize roots (l*(3*b1)) (l*(2*h-b1)) (l*(b3-b2)) (l*q)
      (OrderedRing.mul_nonneg lp hc.1) (OrderedRing.mul_nonneg lp hc.2.1) (by grind)
    have hr:=mixture_readings s
    refine ⟨s,hlen,?_⟩
    rw [hX,hY,hC,hD] at hr;grind

#print axioms realize
#print axioms measured_iff
end LQG.Geometry.TetraShapeRealization
