import LQG.Canonical.ChangingSpinEdgeCertificate
import LQG.Canonical.ChangingSpinCriticalEdge
/-! Both compact certificates apply to the actual square-root Hamiltonian
COEFFICIENTS before the physical positive spectral projection. The
18-type computation proves a width 0.000002 interval for the threshold
of the INFINITE ordered graph, with no finite-volume extrapolation. -/
namespace LQG.Canonical.ConeCriterion.EdgeCertificate
open Lean.Grind Std ConeHP ConePencil SpinForm BareEdge Dual
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem Jpow(J:RatLift R)(q:Rat):J.f (q^2)=(J.f q)^2:=by rw [show q^2=q*q by grind,J.times];grind
private theorem Jtwo(J:RatLift R):J.f 2=2:=by rw [show (2:Rat)=1+1 by decide +kernel,J.plus,J.one];grind
private theorem Jinv(J:RatLift R)(q:Rat)(p:0<q):J.f q⁻¹=(J.f q)⁻¹:=by
  have t:=Rat.mul_inv_cancel q (Rat.ne_of_gt p)
  have h:(J.f q)*(J.f q⁻¹)=1:=by rw [←J.times,t,J.one]
  have id:=Field.mul_inv_cancel (Preorder.ne_of_gt (J_mul_pos J q p))
  have s:=congrArg (fun z:R=>z*(J.f q)⁻¹) h
  have r:=congrArg (fun z:R=>z*J.f q⁻¹) id;grind
private theorem Jstrict(J:RatLift R)(a b:Rat)(lt:a<b):J.f a<J.f b:=by
  have h:=J_mul_pos J (b-a) (by grind)
  have eq:=J.plus (b-a) a;rw [show b-a+a=b by grind] at eq;grind
private theorem Jsum(J:RatLift R)(f:Nat→Rat)(n:Nat):J.f (sum f n)=sum (fun i=>J.f (f i)) n:=by
  induction n with | zero=>exact J_zero J | succ n ih=>simp only [sum,J.plus,ih]
private theorem Jhop {J:RatLift R}(Q:Roots J)(t:Nat)(b:Bool):
    J.f (ShellRates.rate (t+1) b)=(signed Q t b)^2:=by
  have a:=Q.square _ (Rat.le_of_lt (ShellRates.all_positive (t+1) b))
  cases b <;>simp only [signed,ite_true,ite_false,Bool.false_eq_true] <;>grind
private theorem liftFlow {J:RatLift R}(Q:Roots J)(j:Nat):
    J.f (incoming j)=flow Q (fun i=>J.f (w i)) 18 j:=by
  unfold incoming flow;rw [Jsum];apply sum_congr;intro i _
  rw [J.times];apply congrArg;unfold rateTo K;rw [J.plus];split <;> split <;>simp only [Jhop Q,J_zero]

theorem fail_low {J:RatLift R}(Q:Roots J)(arch:archimedean R):¬conePos Q (J.f lo) 0:=by
  intro h
  have gl:=J_mul_pos J lo (by decide +kernel)
  have rows(i:Nat)(lt:i<18):0≤J.f (w i) ∧ 0≤J.f (B i) ∧
      (J.f (B i))^2≤J.f (w i)*flow Q (fun i=>J.f (w i)) 18 i ∧
      onSite Q i≤J.f (D i):=by
    have r:=dual_rows ⟨i,lt⟩
    change 0<w i ∧ 0≤B i ∧ (B i)^2≤w i*incoming i ∧ 0<D i ∧ cas (i+1)≤(D i)^2 at r
    have cap:=J_mono J _ _ r.2.2.1
    rw [Jpow,J.times,liftFlow Q] at cap
    have cr:=J_mono J _ _ r.2.2.2.2
    rw [←Q.square _ (cas_nneg _),Jpow] at cr
    exact ⟨Std.le_of_lt (J_mul_pos J _ r.1),J.nn _ r.2.1,cap,sqrt_order _ _ (Std.le_of_lt (J_mul_pos J _ r.2.2.2.1)) cr⟩
  have nec:=dual_necessary Q arch (J.f lo) gl h (fun i=>J.f (w i)) (fun i=>J.f (B i)) 18
    (fun i lt=>(rows i lt).1) (fun i lt=>(rows i lt).2.1) (fun i lt=>(rows i lt).2.2.1)
  have sup:Dsum Q (fun i=>J.f (w i)) 18≤J.f (sum (fun i=>w i*D i) 18):=by
    rw [Jsum];unfold Dsum;apply sum_le;intro i lt;rw [J.times]
    exact OrderedRing.mul_le_mul_of_nonneg_left (rows i lt).2.2.2 (rows i lt).1
  have mono:=OrderedRing.mul_le_mul_of_nonneg_left sup (Std.le_of_lt gl)
  have strict:=Jstrict J _ _ dual_margin
  rw [J.times,J.times,Jtwo,Jsum J B] at strict;grind

private theorem step_id(t:Nat)(b:Bool):ShellRates.next (t+1) b=nextT t b+1:=by
  unfold nextT ShellRates.next;cases b <;>simp <;>omega
theorem pass_high {J:RatLift R}(Q:Roots J):conePos Q (J.f hi) 0:=by
  have hp:=J_mul_pos J hi (by decide +kernel)
  apply primal_suffices Q _ hp (fun t=>J.f (charge (t+1))) (fun i=>J_mul_pos J _ (charge_pos _ (by omega)))
  intro i
  have u:=J_mono J _ _ (upper (i+1) (by omega))
  rw [Jpow,J.times,Jpow,←Q.square _ (cas_nneg _)] at u
  change (J.f (budget (i+1)))^2≤(J.f hi)^2*(onSite Q i)^2 at u
  have ls:J.f (budget (i+1))≤J.f hi*onSite Q i:=by
    have s:0≤onSite Q i:=Q.nonneg _ (cas_nneg _)
    apply sqrt_order _ _ (OrderedRing.mul_nonneg (Std.le_of_lt hp) s);grind
  unfold budget at ls;rw [J.plus,J.plus,J.times,J.times,Jhop Q,Jhop Q,step_id i true,step_id i false,
    Jinv _ _ (charge_pos _ (by omega)),Jinv _ _ (charge_pos _ (by omega))] at ls
  exact ls
theorem monotone {J:RatLift R}(Q:Roots J)(g h:R)(le:g≤h)(pos:conePos Q g 0):conePos Q h 0:=by
  intro n f;have v:=pos n f;have w:=OrderedRing.mul_le_mul_of_nonneg_right le (W_nonnegative Q n 0 f)
  dsimp only [eng,energy] at *;grind
theorem refined_threshold {J:RatLift R}(Q:Roots J)(arch:archimedean R)(c:R)(sharp:SignedEdge.Onset Q c):
    J.f lo<c ∧ c≤J.f hi:=by
  have pos:conePos Q c 0:=by intro n f;have h:=sharp.2.1 n f;grind
  constructor
  · apply Classical.byContradiction;intro no
    exact fail_low Q arch (monotone Q _ _ (by grind) pos)
  · apply Classical.byContradiction;intro no
    apply sharp.2.2 _ (show J.f hi<c by grind)
    intro n f;have h:=pass_high Q n f;grind
#print axioms fail_low
#print axioms pass_high
#print axioms refined_threshold
end LQG.Canonical.ConeCriterion.EdgeCertificate
