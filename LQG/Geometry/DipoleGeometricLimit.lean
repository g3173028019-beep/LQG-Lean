import LQG.Geometry.DipoleScalingFactors
/-! Microscopic excess spin in a macroscopic unbalanced coherent dipole
cut has a geometric limiting law. Uniform finite-scaling bounds in the
tail and individual atoms make the asymptotic interpretation checkable
without any numerical fits. Balanced (D=0) cuts are a singular regime. -/
namespace LQG.Geometry.DipoleGeometricLimit
open Lean.Grind Std
open LQG.Geometry.DipoleSpinSurvival LQG.Geometry.DipoleScalingFactors
open LQG.Geometry.DipoleFluxTailBounds

theorem pow_unit (x:Rat) (h0:0≤x) (h1:x≤1) (t:Nat) :
    0≤x^t ∧ x^t≤1 := by
  induction t with
  | zero=>simp only [Semiring.pow_zero];constructor <;> grind
  | succ t ih=>
    rw [Semiring.pow_succ]
    have h:=OrderedRing.mul_le_mul_of_nonneg_left h1 ih.1
    exact ⟨OrderedRing.mul_nonneg ih.1 h0,by grind⟩

theorem proper (A B D:Nat) (hA:0<A) (hB:0<B) (hD:0<D) :
    0<rho A B D ∧ rho A B D<1 := by
  have ha:=share_props A D hA;have hb:=share_props B D hB
  have pA:0<(A:Rat):=by have e:=Rat.natCast_lt_natCast.mpr hA;grind
  have pB:0<(B:Rat):=by have e:=Rat.natCast_lt_natCast.mpr hB;grind
  have hfa:0<share A D:=by
    apply Classical.byContradiction;intro he;have heq:share A D=0:=by grind
    rw [heq] at ha;grind
  have hfb:0<share B D:=by
    apply Classical.byContradiction;intro he;have heq:share B D=0:=by grind
    rw [heq] at hb;grind
  have hstrict:share A D<1:=by
    have h: (A:Rat)<((A+D:Nat):Rat):=Rat.natCast_lt_natCast.mpr (by omega)
    apply Classical.byContradiction;intro he;have heq:share A D=1:=by grind
    rw [heq] at ha;grind
  have hh:=OrderedRing.mul_le_mul_of_nonneg_left hb.2.2 ha.2.1
  exact ⟨OrderedRing.mul_pos hfa hfb,by unfold rho;grind⟩

theorem estimate_inside (A B D n t:Nat) (hA:0<A) (hB:0<B) (ht:t≤min (A*n) (B*n)+1) :
    0≤rho A B D^t-surv (A*n) (B*n) (D*n) t ∧
      (n:Rat)*(rho A B D^t-surv (A*n) (B*n) (D*n) t)≤2*(t:Rat)^2 := by
  induction t with
  | zero=>simp only [surv,Semiring.pow_zero,Semiring.natCast_zero];constructor <;> grind
  | succ t ih=>
    let x:=rho A B D
    let s:=surv (A*n) (B*n) (D*n) t
    let g:=ratio A D n t*ratio B D n t
    have hI:=ih (by omega);change 0≤x^t-s ∧ (n:Rat)*(x^t-s)≤_ at hI
    have hG:=rate_error A B D n t hA hB (by omega);change 0≤x-g ∧ (n:Rat)*(x-g)≤_ at hG
    have hX:=rho_unit A B D hA hB;change 0≤x ∧ x≤1 at hX
    have hS:s≤1:=subunit _ _ _ _;have ps:0≤s:=nonnegative _ _ _ _
    have zn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
    have e1:=OrderedRing.mul_nonneg hX.1 hI.1;have e2:=OrderedRing.mul_nonneg hG.1 ps
    have hi:=OrderedRing.mul_le_mul_of_nonneg_right hX.2 (OrderedRing.mul_nonneg zn hI.1)
    have hj:=OrderedRing.mul_le_mul_of_nonneg_left hS (OrderedRing.mul_nonneg zn hG.1)
    rw [survival_step,Semiring.pow_succ]
    change 0≤x^t*x-s*g ∧ (n:Rat)*(x^t*x-s*g)≤2*((t+1:Nat):Rat)^2
    simp only [Semiring.natCast_succ];constructor <;> grind

/-- T_t≤rho^t and its gap is ≤2t²/n. Both statements are uniform in
A,B,D≥0 with A,B≥1 and valid for all t, including outside finite
spectral support, and all n (cleared form). -/
theorem tail_error (A B D n t:Nat) (hA:0<A) (hB:0<B) :
    0≤rho A B D^t-surv (A*n) (B*n) (D*n) t ∧
      (n:Rat)*(rho A B D^t-surv (A*n) (B*n) (D*n) t)≤2*(t:Rat)^2 := by
  by_cases he:t≤min (A*n) (B*n)+1
  · exact estimate_inside A B D n t hA hB he
  · have ha:n≤A*n:=by have h:=Nat.mul_le_mul_right n (show 1≤A by omega);simpa using h
    have hb:n≤B*n:=by have h:=Nat.mul_le_mul_right n (show 1≤B by omega);simpa using h
    have ht:0<t:=by omega
    have hsq:t≤t*t:=by have h:=Nat.mul_le_mul_right t (show 1≤t by omega);simpa using h
    have hnt: n≤t*t:=by omega
    have hh:=Rat.natCast_le_natCast.mpr hnt
    simp only [Semiring.natCast_mul] at hh
    have zn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
    have hz:=rho_unit A B D hA hB;have hu:=pow_unit _ hz.1 hz.2 t
    have h1:=OrderedRing.mul_le_mul_of_nonneg_left hu.2 zn
    rw [zero_after _ _ _ _ (by omega)];constructor <;> grind

/-- At offset t from the smallest measured spin Dn/2, the point mass
approaches (1−rho)rho^t with an explicit signed error. -/
theorem atom_error (A B D n t:Nat) (hA:0<A) (hB:0<B) :
    let delta:= (n:Rat)*(mass (A*n) (B*n) (D*n) t-(1-rho A B D)*rho A B D^t);
    -(2*(t:Rat)^2)≤delta ∧ delta≤2*((t+1:Nat):Rat)^2 := by
  have h0:=tail_error A B D n t hA hB;have h1:=tail_error A B D n (t+1) hA hB
  have zn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
  have p0:=OrderedRing.mul_nonneg zn h0.1;have p1:=OrderedRing.mul_nonneg zn h1.1
  rw [Semiring.pow_succ] at h1 p1
  dsimp only;unfold mass;constructor <;> grind

theorem geometric_prefix (x:Rat) (k:Nat) :
    ((List.range k).map (fun t=>(1-x)*x^t)).sum=1-x^k := by
  induction k with
  | zero=>simp;grind
  | succ k ih=>simp [List.range_succ,ih,Semiring.pow_succ];grind

#print axioms proper
#print axioms tail_error
#print axioms atom_error
end LQG.Geometry.DipoleGeometricLimit
