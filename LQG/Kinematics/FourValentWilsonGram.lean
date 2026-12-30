import LQG.Kinematics.CoupledWilsonKernel
/-! Measured normalized Gram matrix of two different recouplings of
four links, in every equal spin j/2. They are neither orthogonal nor
merely two names for the same state when j>0. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Coupled
open MeasureTheory MeasureTheory.Measure
set_option backward.isDefEq.respectTransparency false
abbrev Pair:=SU2×SU2
abbrev Four:=Pair×Pair
abbrev μ:=H.prod H
abbrev ν:=μ.prod μ
def a (j:ℕ) (z:Four):ℂ:=K j z.2.1 z.1.1*K j z.2.2 z.1.2
def b (j:ℕ) (z:Four):ℂ:=K j z.2.1 z.1.2*K j z.2.2 z.1.1
private theorem mapsK {X:Type*} [TopologicalSpace X] (j:ℕ) {x y:X→SU2} (cx:Continuous x) (cy:Continuous y):Continuous (fun t=>K j (x t) (y t)):=by
  change Continuous ((fun z:SU2×SU2=>K j z.1 z.2) ∘ (fun w:X=>(x w,y w)));exact (contK j).comp (cx.prodMk cy)
theorem a_cont (j:ℕ):Continuous (a j):=by unfold a;apply Continuous.mul <;> apply mapsK <;> fun_prop
theorem b_cont (j:ℕ):Continuous (b j):=by unfold b;apply Continuous.mul <;> apply mapsK <;> fun_prop
theorem paired_square (j:ℕ):(∫x:Pair,K j x.1 x.2*K j x.1 x.2 ∂μ)=1:=by
  rw [integral_prod (μ:=H) (ν:=H) (fun z:Pair=>K j z.1 z.2*K j z.1 z.2) (((contK j).mul (contK j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have each (x:SU2):(∫y:SU2,K j x y*K j x y ∂H)=1:=by
    simp only [symmK j x];exact square j x
  change (∫x:SU2,∫y:SU2,K j x y*K j x y ∂H ∂H)=_;simp only [each,integral_const,probReal_univ,one_smul]
theorem fixed_diag (j:ℕ) (p r:SU2):(∫u:Pair,(K j u.1 p*K j u.2 r)*(K j u.1 p*K j u.2 r) ∂μ)=1:=by
  have eq (u:Pair):(K j u.1 p*K j u.2 r)*(K j u.1 p*K j u.2 r)=(K j u.1 p*K j u.1 p)*(K j u.2 r*K j u.2 r):=by ring
  simp only [eq];rw [integral_prod_mul (μ:=H) (ν:=H) (fun x=>K j x p*K j x p) (fun y=>K j y r*K j y r),square,square,one_mul]
theorem diagonal (j:ℕ):(∫z,a j z*a j z ∂ν)=1 ∧ (∫z,b j z*b j z ∂ν)=1:=by
  constructor
  · rw [integral_prod (μ:=μ) (ν:=μ) (fun z:Four=>a j z*a j z) (((a_cont j).mul (a_cont j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    change (∫p:Pair,∫u:Pair,(K j u.1 p.1*K j u.2 p.2)*(K j u.1 p.1*K j u.2 p.2) ∂μ ∂μ)=_;simp only [fixed_diag,integral_const,probReal_univ,one_smul]
  · rw [integral_prod (μ:=μ) (ν:=μ) (fun z:Four=>b j z*b j z) (((b_cont j).mul (b_cont j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    change (∫p:Pair,∫u:Pair,(K j u.1 p.2*K j u.2 p.1)*(K j u.1 p.2*K j u.2 p.1) ∂μ ∂μ)=_;simp only [fixed_diag,integral_const,probReal_univ,one_smul]
theorem fixed_cross (j:ℕ) (p r:SU2):(∫u:Pair,(K j u.1 p*K j u.2 r)*(K j u.1 r*K j u.2 p) ∂μ)=K j p r*K j p r/(j+1:ℂ)^2:=by
  have eq (u:Pair):(K j u.1 p*K j u.2 r)*(K j u.1 r*K j u.2 p)=(K j u.1 p*K j u.1 r)*(K j u.2 r*K j u.2 p):=by ring
  simp only [eq];rw [integral_prod_mul (μ:=H) (ν:=H) (fun x=>K j x p*K j x r) (fun y=>K j y r*K j y p),reproduce,reproduce,symmK j r p,div_mul_div_comm,pow_two]
theorem offdiag (j:ℕ):(∫z,a j z*b j z ∂ν)=1/(j+1:ℂ)^2:=by
  rw [integral_prod (μ:=μ) (ν:=μ) (fun z:Four=>a j z*b j z) (((a_cont j).mul (b_cont j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  change (∫p:Pair,∫u:Pair,(K j u.1 p.1*K j u.2 p.2)*(K j u.1 p.2*K j u.2 p.1) ∂μ ∂μ)=_
  simp_rw [fixed_cross];rw [integral_div,paired_square]
#print axioms diagonal
#print axioms offdiag
end LQG.Kinematics.Graph.Curved.Atlas.Coupled

