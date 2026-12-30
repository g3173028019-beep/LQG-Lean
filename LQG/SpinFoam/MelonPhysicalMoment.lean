import LQG.SpinFoam.MelonDualPair
/-! The real two-simplex radiative term is a moment of six distinct
physical cycle multipliers. The fifth degree for each *internal* spin
is an equality of the normalized public vertex and sewing expressions;
the four external labels need not vanish or agree with each other. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
def extDims(b:External→ℕ):ℝ:=∏e,dim (b e)
lemma dims_split(n:Spins)(b:External→ℕ):spinDims n b=faceWeight n*extDims b:=by
  rw [spinDims,←Fintype.prod_subtype_mul_prod_subtype inside];simp only [degree_in,degree_out,faceWeight,extDims]
lemma scalar_weights(n:Spins)(b:External→ℕ):
    faceWeight n*sewWeight n b*spinDims n b^2=extDims b^3*∏e:Internal,dim (n e)^5:=by
  rw [weights,dims_split];simp only [faceWeight,extDims,prod_pow];ring
def pre(γ:ℝ)(b:External→ℕ)(ca cb:ℕ):ℂ:=conj (signPhase γ ca)*signPhase γ cb*(extDims b:ℂ)^3
lemma public_pair(γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins):
    pairTerm γ b A B ca cb n=(↑(faceWeight n*sewWeight n b*spinDims n b^2):ℂ)*
      (conj (signPhase γ ca)*signPhase γ cb)*(∫t,barePair γ n b A B t ∂μ):=by
  have per(u:Rays):conj (finiteVertex γ (boundary n b A u) ca)*finiteVertex γ (boundary n b B u) cb=
      (spinDims n b:ℂ)^2*(conj (signPhase γ ca)*signPhase γ cb)*
       ∫xy:Point×Point,barePair γ n b A B (u,xy) ∂baseMeasure.prod baseMeasure:=by
    rw [public_vertex,public_vertex]
    change _=_*(∫xy:Point×Point,conj (vec γ n b A u xy.1)*vec γ n b B u xy.2 ∂baseMeasure.prod baseMeasure)
    rw [integral_prod_mul (fun x:Point=>conj (vec γ n b A u x)) (vec γ n b B u),integral_conj];simp only [map_mul,conj_ofReal];ring
  rw [pairTerm];simp_rw [per];rw [integral_const_mul,integral_prod _ (pair_L1 γ n b A B)];push_cast;ring
def moment(γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins)(t:Sample):ℂ:=
   pre γ b ca cb*extFactor γ A B b t*∏i:Internal,((n i:ℂ)+1)^5*cycle γ A B t i ^n i
lemma true_moment(γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins):
    pairTerm γ b A B ca cb n=∫t,moment γ b A B ca cb n t ∂μ:=by
  have eq(t:Sample):moment γ b A B ca cb n t=pre γ b ca cb*(↑(∏i:Internal,dim (n i)^5):ℂ)*barePair γ n b A B t:=by
    simp only [moment,pair_factor,ofReal_prod,ofReal_pow,dim,ofReal_add,ofReal_natCast,ofReal_one,prod_mul_distrib];ring
  rw [public_pair,scalar_weights];simp_rw [eq];rw [integral_const_mul];unfold pre;push_cast;ring
#print axioms true_moment
end
end LQG.SpinFoam.Melon
