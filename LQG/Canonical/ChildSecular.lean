import LQG.Canonical.ChildCurvatureSigns
/-! Actual parent-accessible energy equation on the compressed graph:
not just abstract eigenvalues of an arbitrary arrowhead. For a root
off the child poles we construct a nonzero magnetic eigenvector with
the original no-loop parent as its first component. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite LQG.Canonical.WedgeDynamics
open LQG.Geometry.HalfSpinActual (B)
structure InputData where
  β:ℝ
  κ₁:ℝ
  κ₄:ℝ
  κ₆:ℝ
  c₄:ℝ
  c₆:ℝ
namespace InputData
def old(p:InputData):ℝ:=l0 p.β p.κ₄ p.c₄
def pole(p:InputData)(k:Fin 3):ℝ:=scale p.β p.κ₆*realLevel p.c₆ k
def weight(p:InputData)(k:Fin 3):ℝ:=mass k*p.κ₁^2
def matrix(p:InputData):Mat (B⊕Rows):=constraint p.β p.κ₁ p.κ₄ p.κ₆ p.c₄ p.c₆
def secular(p:InputData)(x:ℝ):ℝ:=x-p.old-∑k:Fin 3,p.weight k/(x-p.pole k)
def amplitudes(p:InputData)(x:ℝ):Amp:=(1,fun k=>((x-p.pole k:ℝ):ℂ)⁻¹)
def eigenstate(p:InputData)(x:ℝ)(w:B→ℂ):B⊕Rows→ℂ:=packet p.κ₁ w (p.amplitudes x)
theorem state_nonzero (p:InputData) (x:ℝ) (w:B→ℂ) (hw:w≠0):p.eigenstate x w≠0:=by
  intro h;apply hw;funext q;have hh:=congrFun h (Sum.inl q)
  simpa [eigenstate,packet,amplitudes] using hh
theorem secular_state (p:InputData) (x:ℝ) (hx:∀k,x≠p.pole k) (hs:p.secular x=0)
    (w:B→ℂ) (hw:gauss HalfArray.leg w):p.matrix*ᵥp.eigenstate x w=(x:ℂ) •p.eigenstate x w:=by
  have ha:
      arrow p.β p.κ₁ p.κ₄ p.κ₆ p.c₄ p.c₆ (p.amplitudes x)=
      ((x:ℂ),fun k=>(x:ℂ)*((x-p.pole k:ℝ):ℂ)⁻¹):=by
    apply Prod.ext
    · have e:x=p.old+∑k:Fin 3,p.weight k/(x-p.pole k):=by unfold secular at hs;linarith
      have h:((x:ℝ):ℂ)=(p.old:ℂ)+∑k:Fin 3,(p.weight k:ℂ)/((x-p.pole k:ℝ):ℂ):=by exact_mod_cast e
      simpa [arrow,amplitudes,weight,b2,old,div_eq_mul_inv,mul_comm] using h.symm
    · funext k;change 1+((x-p.pole k:ℝ):ℂ)⁻¹*dval p.β p.κ₆ p.c₆ k=(x:ℂ)*((x-p.pole k:ℝ):ℂ)⁻¹
      have dh:dval p.β p.κ₆ p.c₆ k=(p.pole k:ℂ):=by simp [dval,pole,level_real]
      rw [dh];push_cast;have hn:(x:ℂ)-(p.pole k:ℂ)≠0:=by exact_mod_cast sub_ne_zero.mpr (hx k)
      field_simp;ring
  rw [matrix,eigenstate,intertwine _ _ _ _ _ _ _ hw,ha]
  funext s;cases s with
  | inl q=>simp [packet,amplitudes]
  | inr q=>simp [packet,amplitudes,Finset.mul_sum];apply sum_congr rfl;intro k _;ring
theorem pole_order (p:InputData) (hc:0<p.c₆) (hκ:0<p.κ₆):
    p.pole 2<p.pole 1 ∧ p.pole 1<p.pole 0:=by
  have sr:1<Real.sqrt 3:=by nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num:0≤(3:ℝ))]
  have t:0<(Real.sqrt 3-1)*(Real.pi/p.c₆):=mul_pos (by linarith) (div_pos Real.pi_pos hc)
  have op:0<opening:=by linarith [opening_bounds.1,Real.pi_pos]
  have ed:antisym p.c₆-symmVal p.c₆=(Real.sqrt 3-1)*(Real.pi/p.c₆)+opening/2:=by unfold antisym symmVal opening;ring
  have gt:symmVal p.c₆<antisym p.c₆:=by linarith only [ed,t,op]
  have hh:0<scale p.β p.κ₆:=by unfold scale SpecialLoop.rweight;positivity
  constructor <;>apply mul_lt_mul_of_pos_left _ hh <;>norm_num [realLevel,aa,bb] <;>linarith
end InputData
#print axioms InputData.secular_state
#print axioms InputData.pole_order
end
end LQG.Canonical.ChildOpen
