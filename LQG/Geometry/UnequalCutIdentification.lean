import LQG.Geometry.UnequalShapeWitness
import LQG.Geometry.FourSpinLabelGap
/-! The envelopes and their two crossing polynomials know the true
physical intermediate spin interval, including both half-integral parities. -/
namespace LQG.Geometry.UnequalCutIdentification
open Lean.Grind Std LQG.Geometry.UnequalShapeEnvelope LQG.Geometry.UnequalShapeWitness
open LQG.Geometry.SchwingerShapeReduction LQG.Geometry.FourSpinLabelGap LQG.Geometry.FourFaceMatchingSpace
def A (m:Spins):=off m .ab+off m .cd
def C (m:Spins):=off m .ac+off m .bd
def E (m:Spins):=off m .ad+off m .bc

theorem lower (m:Spins) (T:Nat) (h:admissible m T):C m+E m=lo (m .a) (m .b) (m .c) (m .d) ∧
 dif (C m) (E m)=low (m .a) (m .b) (m .c) (m .d):=by
 rcases h with ⟨q,s⟩;have O:=half_off m T q;unfold total at q
 by_cases B:m .a≤m .b <;> by_cases D:m .c≤m .d <;> by_cases F:C m≤E m <;>
   simp only [lo,low,dif,B,D,F,ite_true,ite_false] <;>
   simp only [C,E,O,edgeEnds] at * <;> constructor <;> omega

theorem upper (m:Spins) (T:Nat) (h:admissible m T):
 2*rankDegree m+(C m+E m)=hi (m .a) (m .b) (m .c) (m .d) ∧
 2*rankDegree m+(C m+E m)+2*A m=high (m .a) (m .b) (m .c) (m .d):=by
 rcases h with ⟨q,s⟩;have O:=half_off m T q;unfold total at q
 have a:=s .a;have b:=s .b;have c:=s .c;have d:=s .d
 simp only [C,E,A,rankDegree,O,edgeEnds,hi,high]
 constructor <;> omega

theorem physical_cut (m:Spins) (T:Nat) (h:admissible m T):
 Admissible (m .a) (m .b) (m .c) (m .d) ∧
 width (m .a) (m .b) (m .c) (m .d)=rankDegree m:=by
 have w:Admissible (m .a) (m .b) (m .c) (m .d):=by
   have q:=h.1;unfold total at q
   have U:=(upper m T h).1;have L:=(lower m T h).1;constructor <;> omega
 have wh:=exact_width _ _ _ _ w
 have U:=(upper m T h).1;have L:=(lower m T h).1
 exact ⟨w,by omega⟩
#print axioms lower
#print axioms physical_cut
end LQG.Geometry.UnequalCutIdentification
