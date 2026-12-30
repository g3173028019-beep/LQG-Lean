import LQG.Canonical.ChangingSpinConeRow
import LQG.Canonical.ChangingSpinExponentialUV
import LQG.Canonical.ChangingSpinTree
/-! The ordinary real/complex realization of the exact rational spin
recursion. This file, unlike its upstream algebraic leaves, requires
the project's pinned Mathlib cache. -/
namespace LQG.Canonical.ChangingSpinTree.HilbertCavity
noncomputable section
def J : ConeHP.RatLift ℝ where
  f q:=(q:ℝ)
  one:=by simp
  plus:=by intros;simp
  times:=by intros;simp
  nn:=by intro x h;exact_mod_cast h
def L : ConeHP.Lift ℝ ℂ where
  f:=Complex.ofReal
  zero:=Complex.ofReal_zero
  one:=Complex.ofReal_one
  add:=Complex.ofReal_add
  mul:=Complex.ofReal_mul
  sub:=Complex.ofReal_sub
  I:=Complex.I
  ii:=Complex.I_mul_I
def magn:ConeHP.Magnitude ℂ ℝ where
  norm:=norm
  nn:=norm_nonneg
  product:=norm_mul
  triangle:=norm_add_le
  neg:=norm_neg
theorem norm_value (p:ConeHP.Point ℝ):magn.norm (ConeHP.value L p)^2=ConeHP.size p:=by
  change ‖(p.re:ℂ)-Complex.I*(p.loss:ℂ)‖^2=p.re^2+p.loss^2
  simp [Complex.sq_norm,Complex.normSq_apply];ring
abbrev rates:=ConeHP.physicalRates J
theorem rates_pos (s:ℕ) (b:Bool):0<rates s b:=by
  change 0<(ShellRates.rate s b:ℝ)
  exact_mod_cast ShellRates.all_positive s b
theorem magnitude_rates (s:ℕ) (b:Bool):magn.norm (L.f (rates s b))=rates s b:=by
  change ‖(rates s b:ℂ)‖=rates s b
  simp [Real.norm_eq_abs,abs_of_pos (rates_pos s b)]
def spinS (s:ℕ):ℝ:=(s:ℝ)/2
def diagS (g:ℝ) (s:ℕ):ℝ:=g*Real.sqrt (spinS s*(spinS s+1))
def shift (g c:ℝ) (s:ℕ):ℝ:=c-diagS g s
def hopS (s:ℕ) (b:Bool):ℝ:=
  let e:ℝ:=(ShellRates.eta s:ℝ)
  let w:ℝ:=(ShellRates.omega s:ℝ)
  Real.sqrt (e*(e+1))/(2*Real.sqrt (2*e+1))*
    (if b then w*Real.sqrt e else -w*Real.sqrt (e+1))
abbrev complexHop (s:ℕ) (b:Bool):ℂ:=(hopS s b:ℂ)
theorem eta_cast (s:ℕ):((ShellRates.eta s:Rat):ℝ)=max 1 (spinS s):=by
  by_cases h:s<2
  · have v:(s:ℝ)<2:=by exact_mod_cast h
    simp [ShellRates.eta,h,spinS,max_eq_left (by linarith:(s:ℝ)/2≤1)]
  · have v:2≤(s:ℝ):=by exact_mod_cast Nat.le_of_not_gt h
    simp [ShellRates.eta,h,spinS,max_eq_right (by linarith:1≤(s:ℝ)/2)]
theorem omega_cast (s:ℕ):((ShellRates.omega s:Rat):ℝ)=if spinS s<1 then -1/2 else -2 := by
  by_cases h:s<2
  · have v:(s:ℝ)<2:=by exact_mod_cast h
    simp [ShellRates.omega,h,spinS,show (s:ℝ)/2<1 by linarith]
  · have v:2≤(s:ℝ):=by exact_mod_cast Nat.le_of_not_gt h
    simp [ShellRates.omega,h,spinS,show ¬(s:ℝ)/2<1 by linarith]
theorem label_edge (p:Word) (b:Bool):hopS (twice p) b=hop p b:=by
  simp only [hopS,eta_cast,omega_cast,hop,zeta,eta,omega,spinS,spin]
theorem label_diag (g:ℝ) (p:Word):diagS g (twice p)=diag g p:=rfl
theorem square_real (s:ℕ) (b:Bool):(hopS s b)^2=rates s b:=by
  let e:ℝ:=(ShellRates.eta s:ℝ)
  have ep:1≤e:=by rw [show e=max 1 (spinS s) from eta_cast s];exact le_max_left _ _
  have e0:0≤e:=by linarith
  have e1:0≤e+1:=by linarith
  have h0:0≤e*(e+1):=mul_nonneg e0 e1
  have d0:0≤2*e+1:=by linarith
  have E:=congrArg (fun r:Rat=>(r:ℝ)) (ShellRates.factor_check s b)
  change _ = (ShellRates.rate s b:ℝ)
  rw [←E]
  unfold ShellRates.factorSquares ShellRates.zetaSq
  cases b <;>
    simp only [hopS,Bool.false_eq_true,ite_false,Bool.true_eq,ite_true,
      Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_pow,Rat.cast_natCast,
      Rat.cast_ofNat,mul_pow,div_pow,even_two.neg_pow] <;>
    change _ = _ <;>
    simp only [←show e=(ShellRates.eta s:ℝ) from rfl,Real.sq_sqrt h0,Real.sq_sqrt e0,
      Real.sq_sqrt e1,Real.sq_sqrt d0] <;>ring
theorem square_complex (s:ℕ) (b:Bool):
    complexHop s b*complexHop s b=L.f (rates s b):=by
  change (hopS s b:ℂ)*(hopS s b:ℂ)=((rates s b:ℝ):ℂ)
  rw [←Complex.ofReal_mul,←sq,square_real]
theorem label_next (p:Word) (b:Bool):twice (b::p)=ShellRates.next (twice p) b:=by cases b <;>rfl
def bareValue (g c r:ℝ) (m:ℕ):ℂ:=ConeHP.scalar L ShellRates.next (shift g c) rates r m 1
theorem seven (g c r:ℝ) (hr:0<r) (n:ℕ) (hn:2<n):
    ‖bareValue g c r 2-bareValue g c r n‖≤(323:ℝ)/576*r⁻¹^7:=by
  simpa [bareValue,magn,J] using ConeHP.seven_kets J L magn (shift g c) r hr norm_value magnitude_rates n hn
#print axioms square_complex
#print axioms seven
end
end LQG.Canonical.ChangingSpinTree.HilbertCavity
