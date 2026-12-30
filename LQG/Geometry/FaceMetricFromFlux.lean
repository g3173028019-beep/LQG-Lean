import LQG.Geometry.FluxTetrahedron

namespace LQG.Geometry.FaceMetricFromFlux
noncomputable section
open Matrix
open LQG.Geometry.FluxTetrahedron

theorem cross_dot_cross (a b c d:V) :
    (a ⨯₃ b) ⬝ᵥ (c ⨯₃ d) = (a ⬝ᵥ c)*(b ⬝ᵥ d)-(a ⬝ᵥ d)*(b ⬝ᵥ c) := by
  simp [cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  ring

theorem cyclic_jac (u v w:V) : jac v w u=jac u v w := by
  simp [jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
  ring

def tau (p q r:V) : ℝ := p ⬝ᵥ (q ⨯₃ r)

/-- With p=v×w/2, q=w×u/2, r=u×v/2, reconstruct the induced
 two-dimensional Gram tensor of the face spanned by u,v directly from
 the oriented flux dot-products; this includes the length/angle information
 not contained in the face area alone. -/
def fluxGram (p q r:V) : ℝ×ℝ×ℝ :=
  (2/tau p q r*((q ⬝ᵥ q)*(r ⬝ᵥ r)-(q ⬝ᵥ r)^2),
   2/tau p q r*((r ⬝ᵥ r)*(p ⬝ᵥ p)-(r ⬝ᵥ p)^2),
   2/tau p q r*((q ⬝ᵥ r)*(r ⬝ᵥ p)-(q ⬝ᵥ p)*(r ⬝ᵥ r)))

def gram (u v:V) : ℝ×ℝ×ℝ := (u ⬝ᵥ u,v ⬝ᵥ v,u ⬝ᵥ v)
def edgeSquares (u v:V) : ℝ×ℝ×ℝ := (u ⬝ᵥ u,v ⬝ᵥ v,(u-v) ⬝ᵥ (u-v))

theorem actual_gram (u v w:V) (hj:jac u v w≠0) :
    fluxGram (face v w) (face w u) (face u v)=gram u v := by
  let p:=face v w
  let q:=face w u
  let r:=face u v
  let j:=jac u v w
  have hu : q ⨯₃ r=(j/4) • u := cofactor_reconstruction u v w
  have hv : r ⨯₃ p=(j/4) • v := by
    change face u v ⨯₃ face v w=(jac u v w/4) • v
    have h:=cofactor_reconstruction v w u
    rw [cyclic_jac u v w] at h
    exact h
  have hτ : tau p q r=j^2/8 := triple_flux u v w
  have hscale (a b:V) : (2/(j^2/8))*(((j/4) • a) ⬝ᵥ ((j/4) • b))=a ⬝ᵥ b := by
    rw [smul_dotProduct,dotProduct_smul]
    simp only [smul_eq_mul]
    have hj' : j≠0 := hj
    field_simp [hj']
    ring
  have hx : 2/tau p q r*((q ⬝ᵥ q)*(r ⬝ᵥ r)-(q ⬝ᵥ r)^2)=u ⬝ᵥ u := by
    have hc := cross_dot_cross q r q r
    rw [dotProduct_comm r q,←pow_two] at hc
    rw [←hc,hτ,hu,hscale]
  have hy : 2/tau p q r*((r ⬝ᵥ r)*(p ⬝ᵥ p)-(r ⬝ᵥ p)^2)=v ⬝ᵥ v := by
    have hc := cross_dot_cross r p r p
    rw [dotProduct_comm p r,←pow_two] at hc
    rw [←hc,hτ,hv,hscale]
  have hz : 2/tau p q r*((q ⬝ᵥ r)*(r ⬝ᵥ p)-(q ⬝ᵥ p)*(r ⬝ᵥ r))=u ⬝ᵥ v := by
    rw [←cross_dot_cross,hτ,hu,hv,hscale]
  change fluxGram p q r=gram u v
  simp [fluxGram,gram,hx,hy,hz]

theorem edge_square_expand (u v:V) : (u-v) ⬝ᵥ (u-v) = u ⬝ᵥ u+v ⬝ᵥ v-2*(u ⬝ᵥ v) := by
  simp [vec3_dotProduct,Pi.sub_apply]
  ring

theorem gram_iff_edges (u v a b:V) : gram u v=gram a b ↔ edgeSquares u v=edgeSquares a b := by
  simp only [gram,edgeSquares,Prod.mk.injEq,edge_square_expand]
  constructor
  · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,by rw [h1,h2,h3]⟩
  · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,by linarith⟩

theorem flux_match_iff_edges (u v w a b c:V) (hj:jac u v w≠0) (hk:jac a b c≠0) :
    fluxGram (face v w) (face w u) (face u v)=fluxGram (face b c) (face c a) (face a b) ↔
      edgeSquares u v=edgeSquares a b := by
  rw [actual_gram u v w hj,actual_gram a b c hk,gram_iff_edges]

#print axioms cross_dot_cross
#print axioms actual_gram
#print axioms flux_match_iff_edges
end
end LQG.Geometry.FaceMetricFromFlux
