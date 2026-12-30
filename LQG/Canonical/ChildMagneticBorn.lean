import LQG.Canonical.ChildProductionWeights
/-! Exact unitary conversion from positive Haar probabilities to
magnetic coefficients on all six resolved (unaveraged) spin networks.
Each new loop has Schur norm squared 1/2. In the normalized basis the
creation amplitude is sqrt(2) κ₁ times the open six-leg intertwiner.
Three-band conditional expectation is independent of the incoming
normalized Gauss tensor, whereas the curvature incidence parameter
and valence-dependent AALM regularization constant are not. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.SpecialLoop LQG.Canonical.HalfArray
open LQG.Geometry.HalfSpinActual (B)
open LQG.Geometry.ALFinite (gauss)
open LQG.Canonical.WedgeDynamics (antisym symmVal)
open LQG.Canonical.SixChild (level)
def sixCoords:Pair×Four≃Index 6 where
  toFun z:=six z.1 z.2
  invFun p:=(pass p,active p)
  left_inv _:=rfl
  right_inv:=assemble
theorem magnetic (k:Fin 3) (v w:B→ℂ):
    readout k v w=(star (lift v) ⬝ᵥbands k (lift w))/2:=by
  unfold readout;simp_rw [from_grow,haar_open]
  unfold dotProduct;rw [←sixCoords.sum_comp]
  have e(z:Pair×Four):sixCoords z=six z.1 z.2:=rfl
  simp only [Fintype.sum_prod_type,e,Pi.star_apply,Finset.sum_div]
  rfl
abbrev Rows:=Fin 6×Index 6
def bornVec (κ:ℝ) (w:B→ℂ) (r:Rows):ℂ:=(Real.sqrt 2*κ:ℝ)*lift (perm (route r.1) w) r.2
def resolved (k:Fin 3) (t:Rows→ℂ) (r:Rows):ℂ:=bands k (fun q=>t (r.1,q)) r.2
def next (c:ℝ) (t:Rows→ℂ) (r:Rows):ℂ:=(SixChild.H c*ᵥ(fun q=>t (r.1,q))) r.2
theorem bands_smul (k:Fin 3) (a:ℂ) (w:Index 6→ℂ):bands k (a •w)=a •bands k w:=by
  funext p;fin_cases k <;>simp [bands,perm] <;>ring
theorem resolved_born (κ:ℝ) (k:Fin 3) (w:B→ℂ) (r:Rows):
    resolved k (bornVec κ w) r=(Real.sqrt 2*κ:ℝ)*bands k (lift (perm (route r.1) w)) r.2:=by
  exact congrFun (bands_smul k ((Real.sqrt 2*κ:ℝ):ℂ) _) _
theorem magnetic_weight (κ:ℝ) (k:Fin 3) (x y:B→ℂ) (hy:gauss leg y):
    star (bornVec κ x) ⬝ᵥresolved k (bornVec κ y)=((mass k*κ^2:ℝ):ℂ)*(star x ⬝ᵥy):=by
  rw [←weights _ _ _ _ hy];unfold bornReadout
  simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply,resolved_born,bornVec,magnetic]
  have c:((Real.sqrt 2*κ:ℝ):ℂ)*((Real.sqrt 2*κ:ℝ):ℂ)=2*(κ:ℂ)^2:=by
    have hs:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(2:ℝ))
    push_cast;linear_combination (κ:ℂ)^2*hs
  rw [Finset.mul_sum];apply sum_congr rfl;intro i _
  have reduce(z:ℂ):4*(κ:ℂ)^2*(z/2)=2*(κ:ℂ)^2*z:=by ring
  rw [reduce,Finset.mul_sum]
  apply sum_congr rfl;intro j _
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Pi.star_apply]
  linear_combination (norm:=ring) ((starRingEnd ℂ) (lift (perm (route i) x) j)*bands k (lift (perm (route i) y)) j)*c
theorem resolved_sum (v:Rows→ℂ):resolved 0 v+resolved 1 v+resolved 2 v=v:=by
  funext r;exact congrFun (resolve (fun p=>v (r.1,p))) r.2
theorem decompose_parent (κ:ℝ) (c:ℝ) (w:B→ℂ) (hw:gauss leg w):
    next c (bornVec κ w)=∑k:Fin 3,level c k.val •resolved k (bornVec κ w):=by
  funext r;let v:=lift (perm (route r.1) w)
  have hg:gauss leg v:=lift_gauss _ (perm_gauss _ _ hw)
  have hs:SixChild.H c*ᵥv=∑k:Fin 3,level c k.val •bands k v:=by
    conv_lhs=>rw [←resolve v]
    simp only [mulVec_add,curvature_band _ _ _ hg,Fin.sum_univ_three] <;>abel
  change (SixChild.H c*ᵥ(((Real.sqrt 2*κ:ℝ):ℂ) •v)) r.2=_
  rw [mulVec_smul,hs]
  simp [Fin.sum_univ_three,resolved_born,v];ring
def average (c:ℝ):ℝ:=(19*antisym c+33*symmVal c)/2
theorem weighted_levels (c:ℝ):
    (∑k:Fin 3,(mass k:ℂ)*level c k.val)=12*(average c:ℂ):=by
  simp [Fin.sum_univ_three,mass,level,average];ring
theorem curvature_mean (κ c:ℝ) (x y:B→ℂ) (hy:gauss leg y):
    star (bornVec κ x) ⬝ᵥnext c (bornVec κ y)=((12*κ^2*average c:ℝ):ℂ)*(star x ⬝ᵥy):=by
  rw [decompose_parent _ _ _ hy,dotProduct_sum]
  simp only [dotProduct_smul,smul_eq_mul,magnetic_weight _ _ _ _ hy]
  have h:=weighted_levels c
  simp only [Fin.sum_univ_three] at h ⊢
  push_cast
  linear_combination (norm:=ring) ((κ:ℂ)^2*(star x ⬝ᵥy))*h
#print axioms magnetic
#print axioms magnetic_weight
#print axioms decompose_parent
#print axioms curvature_mean
end
end LQG.Canonical.ChildOpen
