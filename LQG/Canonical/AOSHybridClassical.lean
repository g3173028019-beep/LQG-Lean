import LQG.Canonical.AOSHybridNoDarboux
namespace LQG.Canonical.AOS.Hybrid
noncomputable section
open Real Set
def asymptoticW (k:ℝ) := k*(k+2)/6
def classicalW (k R:ℝ):= asymptoticW k + 3*(R-1)/(R^2*(k*R+3))
def classicalW1 (k R:ℝ):=3*(R*(k*R+3)-(R-1)*(3*k*R+6))/(R^3*(k*R+3)^2)
theorem classicalW_slope {k R:ℝ}(hk:0<k)(hr:0<R):HasDerivAt (classicalW k) (classicalW1 k R) R := by
  have hR : HasDerivAt (fun x:ℝ=>x-1) 1 R := (hasDerivAt_id R).sub_const 1
  have hD : HasDerivAt (fun x:ℝ=>x^2*(k*x+3)) (2*R*(k*R+3)+R^2*k) R := by
    simpa using! ((hasDerivAt_id R).pow 2).fun_mul (((hasDerivAt_id R).const_mul k).add_const 3)
  have ne : R^2*(k*R+3)≠0 := by positivity
  have hh:=(((hR.const_mul 3).fun_div hD ne).const_add (asymptoticW k))
  convert hh using 1 <;> (try rfl) <;> (try (funext y;rfl)) <;> (try dsimp [classicalW,classicalW1]) <;> field_simp [hr.ne',show k*R+3≠0 by positivity] <;> ring
theorem schwarz_partners {k R:ℝ}(hk:0<k)(hr:1<R):
  rawAx k ((R-1)*R) (R-1) (R^2)= (classicalW k R)^2 - ((R-1)/R)*classicalW1 k R -(asymptoticW k)^2 ∧
  rawPo k ((R-1)*R) (R-1) (R^2)= (classicalW k R)^2 + ((R-1)/R)*classicalW1 k R -(asymptoticW k)^2 := by
  have rp:0<R:=by linarith
  have z:0<R-1:=by linarith
  have n:k*R+3≠0:=by positivity
  have E:k*((R-1)*R)+3*(R-1)=(R-1)*(k*R+3):=by ring
  constructor
  · unfold rawAx classicalW classicalW1 asymptoticW;field_simp [rp.ne',n] <;> ring
  · unfold rawPo classicalW classicalW1 asymptoticW;rw [E];field_simp [rp.ne',z.ne',n] <;> ring
theorem schwarz_chart (x:ℝ): w 0 x=exp x-1 ∧ u 0 x=(exp x)^2 := by
  constructor
  · simp [w] <;> ring
  · simp [u,two_mul,Real.exp_add,pow_two]
theorem classical_DarbouxOn (k r:ℝ)(hk:0<k): DarbouxOn 0 0 k r := by
  let W:=fun x:ℝ=>classicalW k (exp x)
  refine ⟨W,-(asymptoticW k)^2,?_⟩
  intro x hx
  let R:=exp x
  have Rpos:0<R:=exp_pos _
  have Rgt:1<R:=Real.one_lt_exp_iff.mpr hx.1
  have hw:HasDerivAt W (classicalW1 k R*R) x  := by
    have ho : HasDerivAt (classicalW k) (classicalW1 k (exp x)) (exp x) := classicalW_slope hk (exp_pos x)
    have hi := Real.hasDerivAt_exp x
    exact ho.comp x hi
  have sh:=schwarz_chart x
  have pb:pbSq 0 (chi 0 x)=(R-1)*R := by
    rw [physical_root 0 x (by norm_num),sh.1];change (R-1)*(R-1+1)=(R-1)*R;ring
  have tor:tort 0 0 W x=((R-1)/R)*classicalW1 k R := by
    rw [tort,hw.deriv,sh.1,sh.2];change (R-1)/R^2*(classicalW1 k R*R)=(R-1)/R*classicalW1 k R
    field_simp [Rpos.ne'] <;> ring
  refine ⟨hw.differentiableAt,?_⟩
  rw [pb,sh.1,sh.2,tor]
  simpa only [W,R,sub_eq_add_neg] using schwarz_partners hk Rgt
theorem darboux_iff_classical {e q k r:ℝ} (he:0≤e) (hq:0≤q) (hk:0<k) (hr:0<r) :
    DarbouxOn e q k r ↔ e=0 ∧ q=0 := by
  constructor
  · intro hd
    have no : ¬ (0<e ∨ 0<q) := fun hn=>no_ordinary_darboux he hq hk hn hr hd
    exact ⟨le_antisymm (le_of_not_gt (fun ep=>no (Or.inl ep))) he,
           le_antisymm (le_of_not_gt (fun qp=>no (Or.inr qp))) hq⟩
  · rintro ⟨rfl,rfl⟩
    exact classical_DarbouxOn k r hk
#print axioms classical_DarbouxOn
#print axioms darboux_iff_classical
end
end LQG.Canonical.AOS.Hybrid
