import LQG.Canonical.ChangingSpinRateReduction
namespace LQG.Canonical.ZeroExclusion
open Lean.Grind Std
/-- m_s a_s,+²=m_{s+1}a_{s+1},−² after clearing the true positive denominators. -/
theorem balance(k:Nat):
 (k+3)^2*(k+5)^2*ShellRates.N (k+2) true*ShellRates.D (k+3)=
 (k+2)^2*(k+4)^2*ShellRates.N (k+3) false*ShellRates.D (k+2):=by
 simp only [ShellRates.N,ShellRates.D,ite_eq_right (show ¬k+2<2 by omega),ite_eq_right (show ¬k+3<2 by omega),Bool.false_eq_true,ite_false,ite_true];grind
/-- Positive remainder proving q_{s+2}/q_s≤(s+1)/(s−1). -/
theorem growth(k:Nat):
 (k+1)*ShellRates.N (k+3) true*ShellRates.D (k+2)+8*(k+3)*(2*(k+2)*(k+4)+3)=
 (k+3)*ShellRates.N (k+2) true*ShellRates.D (k+3):=by
 simp only [ShellRates.N,ShellRates.D,ite_eq_right (show ¬k+2<2 by omega),ite_eq_right (show ¬k+3<2 by omega),ite_true];grind
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
/-- Product-covariance sign in the *positive* moment integral; z=t/(1+t). -/
theorem moment_cov(t u z w:R)(ht:(1+t)*z=t)(hu:(1+u)*w=u):
 ((1+t)*(1+u))*((t-u)*(z-w))=(t-u)^2:=by
 have a:=congrArg (fun x:R=>x*((1+u)*(t-u))) ht
 have b:=congrArg (fun x:R=>x*((1+t)*(t-u))) hu
 grind
/-- At every odd site, the two outer amplitudes must cancel the inner source. -/
theorem outgoing(a b x y c:R)(unit:a^2+b^2=1)(row:a*x+b*y= -c):c^2≤x^2+y^2:=by
 have h:=congrArg (fun z:R=>z*(x^2+y^2)) unit
 have w:=congrArg (fun z:R=>z^2) row
 have d:0≤(b*x-a*y)^2:=OrderedRing.sq_nonneg
 grind
/-- Total mass in the four grandchildren cannot be less than the parent. -/
theorem parity(a b a₀ a₁ b₀ b₁ x u v y z:R)
 (h:a^2+b^2=1)(ha:a₀^2+a₁^2=1)(hb:b₀^2+b₁^2=1)
 (urow:a₀*u+a₁*v= -(a*x))(vrow:b₀*y+b₁*z= -(b*x)):
 x^2≤u^2+v^2+y^2+z^2:=by
 have p:=outgoing a₀ a₁ u v (a*x) ha urow
 have q:=outgoing b₀ b₁ y z (b*x) hb vrow
 have e:=congrArg (fun t:R=>t*x^2) h
 grind
/-- Cleared scalar recurrence ensures both moving spin channels' unit law. -/
theorem complement(m mprev uprev down:R)(mpos:0<m)(sum:mprev*uprev+m*down=m)(qprev q:R)
 (prev:mprev*uprev=m*qprev)(now:q=down):qprev+q=1:=by
 apply Classical.byContradiction;intro bad
 have inv:=Field.mul_inv_cancel (Preorder.ne_of_gt mpos)
 have e:=congrArg (fun v:R=>m⁻¹*v) (show m*(qprev+q)=m by grind)
 grind
#print axioms balance
#print axioms growth
#print axioms moment_cov
#print axioms parity
end LQG.Canonical.ZeroExclusion
