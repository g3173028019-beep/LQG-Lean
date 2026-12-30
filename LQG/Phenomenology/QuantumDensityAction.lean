import LQG.Phenomenology.QuantumDensityOperator

/-! # Matrix entries of the completed density observable
Compute the adjoint on the actual unit basis; rows are not assigned by
analogy with a flat constant-coefficient difference operator. An interior
site of the positive lattice couples exactly to its two neighbours.
The residual approach to translation invariance is quadratic in 1/n.
-/
namespace LQG.Phenomenology.QuantumDensity
open LQG.Phenomenology.FlatFLRW Real Finset Filter
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
noncomputable section

def eye (j:ℕ):Hilb:=lp.single (E:=fun _:ℕ=>ℂ) 2 j 1
def lower (j:ℕ):ℝ:=sqrt (edge j)/(2*sqrt ((j+1:ℕ):ℝ))
def upper (j:ℕ):ℝ:=sqrt (edge (j+1))/(2*sqrt ((j+1:ℕ):ℝ))
def hopping (j:ℕ):ℝ:=edge (j+1)/(4*sqrt ((j+1:ℕ):ℝ)*sqrt ((j+2:ℕ):ℝ))

theorem eye_sample (j n:ℕ):amp (eye j) n=if n=j+1 then 1 else 0:=by
  cases n with
  | zero=>simp [amp]
  | succ n=>
    change lp.single (E:=fun _:ℕ=>ℂ) 2 j (1:ℂ) n=_
    by_cases h:n=j
    · simp [h]
    · simp [lp.single_apply_ne _ _ _ h,h]

theorem eye_preimage (j n:ℕ):fromScaled (amp (eye j)) n=
    if n=j+1 then 1/(sqrt ((j+1:ℕ):ℝ):ℂ) else 0:=by
  unfold fromScaled;rw [eye_sample];split <;> simp_all

theorem eye_differentiated (j:ℕ):diffusionOp (eye j)=lp.single (E:=fun _:ℕ=>ℂ) 2 j (lower j:ℂ)-lp.single (E:=fun _:ℕ=>ℂ) 2 (j+1) (upper j:ℂ):=by
  apply lp.ext;funext n
  change derivativeAmp (eye j) n=lp.single (E:=fun _:ℕ=>ℂ) 2 j (lower j:ℂ) n-lp.single (E:=fun _:ℕ=>ℂ) 2 (j+1) (upper j:ℂ) n
  unfold derivativeAmp;rw [eye_preimage,eye_preimage]
  by_cases h:n=j
  · subst n;simp [lower,lp.single_apply_ne _ _ _ (show j≠j+1 by omega)];push_cast;ring
  · by_cases H:n=j+1
    · subst n;simp [upper,lp.single_apply_ne _ _ _ h];push_cast;ring
    · simp [lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ H,h,H]

theorem adjoint_row (f:Hilb) (j:ℕ):dimensionlessDensity f j=
    (lower j:ℂ)*diffusionOp f j-(upper j:ℂ)*diffusionOp f (j+1):=by
  calc
    _=inner ℂ (eye j) (dimensionlessDensity f):=by rw [eye,lp.inner_single_left,RCLike.inner_apply];simp
    _=inner ℂ (diffusionOp (eye j)) (diffusionOp f):=diffusionOp.adjoint_inner_right _ _
    _=_:=by rw [eye_differentiated,inner_sub_left,lp.inner_single_left,lp.inner_single_left,
      RCLike.inner_apply',RCLike.inner_apply'];simp

theorem derivative_succ (f:Hilb) (j:ℕ):diffusionOp f (j+1)=
    (lower (j+1):ℂ)*f (j+1)-(upper j:ℂ)*f j:=by
  change derivativeAmp f (j+1)=_
  unfold derivativeAmp fromScaled lower upper
  simp only [amp,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem row_coeff (j:ℕ):
    lower j^2+upper j^2=1/2 ∧ upper j*lower (j+1)=hopping j:=by
  have h:0<((j+1:ℕ):ℝ):=by positivity
  constructor
  · unfold lower upper;rw [div_pow,div_pow,sq_sqrt (edge_pos _).le,sq_sqrt (edge_pos _).le]
    rw [mul_pow,sq_sqrt h.le]
    unfold edge;push_cast;field_simp [show (j:ℝ)+1≠0 by positivity];ring
  · unfold lower upper hopping
    rw [div_mul_div_comm,←sq,sq_sqrt (edge_pos _).le]
    ring

theorem interior_row (f:Hilb) (j:ℕ):
    dimensionlessDensity f (j+1)= (1/2:ℂ)*f (j+1)-
      (hopping j:ℂ)*f j-(hopping (j+1):ℂ)*f (j+2):=by
  rw [adjoint_row,derivative_succ,derivative_succ]
  have h₀ : (lower (j+1):ℂ)^2+(upper (j+1):ℂ)^2=1/2:=by
    simpa only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using congrArg Complex.ofReal (row_coeff (j+1)).1
  have h₁ : (upper j:ℂ)*(lower (j+1):ℂ)= (hopping j:ℂ):=by exact_mod_cast (row_coeff j).2
  have h₂ : (upper (j+1):ℂ)*(lower (j+2):ℂ)=(hopping (j+1):ℂ):=by exact_mod_cast (row_coeff (j+1)).2
  linear_combination (f (j+1))*h₀-(f j)*h₁-(f (j+2))*h₂

theorem hopping_tail :
    Tendsto hopping atTop (𝓝 (1/4:ℝ)):=by
  have hsq (j:ℕ):hopping j^2=1/16+1/(64*((j:ℝ)+1)*((j:ℝ)+2)):=by
    unfold hopping edge;rw [div_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    push_cast;field_simp [show (j:ℝ)+1≠0 by positivity,show (j:ℝ)+2≠0 by positivity];ring
  have hJ:Tendsto (fun j:ℕ=>(j:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hden: Tendsto (fun j:ℕ=>64*((j:ℝ)+1)*((j:ℝ)+2)) atTop atTop:=
    ((hJ.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)).atTop_mul_atTop₀ (hJ.atTop_add tendsto_const_nhds)
  have H:= (hden.const_div_atTop (1:ℝ)).const_add (1/16:ℝ)
  rw [add_zero] at H
  have hh:Tendsto (fun j=>hopping j^2) atTop (𝓝 (1/16:ℝ)):=H.congr (fun j=>(hsq j).symm)
  have hpos (j):0≤hopping j:=by unfold hopping;positivity [edge_pos (j+1)]
  simpa only [sqrt_sq (hpos _),show sqrt (1/16:ℝ)=1/4 by norm_num] using hh.sqrt

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.interior_row
#print axioms LQG.Phenomenology.QuantumDensity.hopping_tail
