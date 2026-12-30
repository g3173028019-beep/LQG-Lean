import LQG.Continuum.FirstCapCenter
import LQG.Continuum.MatrixDistribution
/-! A genuine 2⁴ periodic box with two neighboring compact link pulses.
The common plaquette carries angle 2π/3 and exactly ten others ±π/3;
there is no background twist. The first physical finite-cutoff amplitude is
strictly negative even on an even-sided lattice. -/
noncomputable section
open Complex Matrix Finset
namespace LQG.Continuum.HanPolar
open CubeStar MatrixClass LQG.Kinematics.Graph
variable {V:Type*}[AddCommGroup V]
def squareHol (δ:Axis→V)(v:V)(d:Plane)(U:Links V):SU2:=
 brot δ v d 0 U*(brot δ v d 1 U*(brot δ v d 2 U*brot δ v d 3 U))
theorem pure_compact_read (δ:Axis→V)(v:V)(d:Plane)(n:ℕ)(g:ℝ)(U:Links V):
 readSpin δ v d n g (1:Fld V) U=Spin.character n (squareHol δ v d U)/((n:ℂ)+1):=by
  have E(k:Fin 4):spinFactor δ g n v d 1 U k=Spin.D n (brot δ v d k U):=by simp [spinFactor,rel,phi_one]
  simp only [readSpin,ringWord,E,←Spin.Dmul];rfl
def current (e:NBox 1×Axis):ℤ:=if e=(0,0) ∨ e=(step 2 0,1) then 1 else 0
def twoPulses (w:SU2):Links (NBox 1):=fun e=>w^(current e)
def curlNumber (p:NBox 1×Plane):ℤ:=
 let a:=edgeOf (step 2) p.1 p.2;current (a 0)+current (a 1)-current (a 2)-current (a 3)
theorem actual_curl (v:NBox 1)(d:Plane)(w:SU2):squareHol (step 2) v d (twoPulses w)=w^curlNumber (v,d):=by
  simp [squareHol,brot,edgeOf,twoPulses,curlNumber,←_root_.zpow_neg,←_root_.zpow_add];congr 1;ring
theorem pulse_incidence :
 (∀p:NBox 1×Plane,curlNumber p= -1 ∨ curlNumber p=0 ∨ curlNumber p=1 ∨ curlNumber p=2) ∧
 (#(univ.filter (fun p:NBox 1×Plane=>curlNumber p=2))=1 ∧
   #(univ.filter (fun p:NBox 1×Plane=>curlNumber p= -1 ∨ curlNumber p=1))=10):=by decide
theorem add_torus (s t:ℝ):torusExp (s+t)=torusExp s*torusExp t:=by
  apply Subtype.ext
  change diagonal ![exp ((↑(s+t):ℂ)*I),star (exp ((↑(s+t):ℂ)*I))]=
    diagonal ![exp ((s:ℂ)*I),star (exp ((s:ℂ)*I))]*diagonal ![exp ((t:ℂ)*I),star (exp ((t:ℂ)*I))]
  rw [diagonal_mul_diagonal];congr 1;funext i
  fin_cases i <;>simp [add_mul,exp_add]
theorem neg_torus (s:ℝ):torusExp (-s)=(torusExp s)⁻¹:=by
  apply eq_inv_of_mul_eq_one_left
  rw [←add_torus,neg_add_cancel,torus_zero]
theorem half_angle (x:ℝ):Spin.character 1 (torusExp x)/((1:ℂ)+1)=↑(Real.cos x):=by
  rw [su2Spin_character_torusExp_eq_U];norm_num [Polynomial.Chebyshev.U_one]
def twistFactor (q:ℤ):ℂ:=(if q=2 then -(1/2:ℂ) else 1)*(if q= -1 ∨ q=1 then (1/2:ℂ) else 1)
theorem pulse_face {l:ℝ}(hl:0<l)(g:ℝ)(v:NBox 1)(d:Plane):
 microFace (step 2) 4 l g v d (1:Fld (NBox 1)) (twoPulses (torusExp (Real.pi/3)))=twistFactor (curlNumber (v,d)):=by
  rw [first_cap (step 2) hl,pure_compact_read,actual_curl]
  rcases pulse_incidence.1 (v,d) with h|h|h|h
  · rw [h,_root_.zpow_neg_one,←neg_torus];simpa [twistFactor,Real.cos_pi_div_three] using half_angle (-(Real.pi/3))
  · rw [h,zpow_zero,←torus_zero];simpa [twistFactor] using half_angle 0
  · rw [h,zpow_one];simpa [twistFactor,Real.cos_pi_div_three] using half_angle (Real.pi/3)
  · rw [h,show (torusExp (Real.pi/3))^(2:ℤ)=torusExp (2*(Real.pi/3)) by
        simp [two_mul,add_torus,pow_two]]
    simp only [Nat.cast_one];rw [half_angle,Real.cos_two_mul,Real.cos_pi_div_three];norm_num [twistFactor]
theorem negative_compact_pulse {l:ℝ}(hl:0<l)(g:ℝ):
 microModel (step 2) 4 l g (1:Fld (NBox 1)) (twoPulses (torusExp (Real.pi/3)))= -(1/2048:ℂ):=by
  unfold microModel;rw [←Fintype.prod_prod_type (fun p:NBox 1×Plane=>microFace (step 2) 4 l g p.1 p.2 1 (twoPulses (torusExp (Real.pi/3))))]
  simp_rw [pulse_face hl,twistFactor]
  rw [Finset.prod_mul_distrib,←Finset.prod_filter,←Finset.prod_filter,Finset.prod_const,Finset.prod_const,pulse_incidence.2.1,pulse_incidence.2.2]
  norm_num
#print axioms actual_curl
#print axioms negative_compact_pulse
end LQG.Continuum.HanPolar

