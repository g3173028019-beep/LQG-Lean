import LQG.Kinematics.PhysicalVertexTangentTransport
/-! An explicit high-valence tangent modulus. Four ordered projective
directions form a projective frame, and the fifth has a real parameter
which no genuine regular ambient spatial diffeomorphism can alter. The
argument is first-order at the vertex, not knot or graph enumeration. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Tangents
open PL Set
set_option backward.isDefEq.respectTransparency false
def vector (a b:ℝ):Point:=![1,a,b]
def dirs (s:ℝ):Fin 5→Point:=![vector 0 0,vector 1 0,vector 0 1,vector 1 1,vector s 2]
theorem mark_rigid (L:Point→L[ℝ]Point) (inj:Function.Injective L) {s t:ℝ}
    (m:∀i:Fin 5,∃r:ℝ,L (dirs s i)=r • dirs t i):s=t:=by
  obtain ⟨a,ha⟩:=m 0;obtain ⟨b,hb⟩:=m 1;obtain ⟨c,hc⟩:=m 2;obtain ⟨d,hd⟩:=m 3;obtain ⟨e,he⟩:=m 4
  change L (vector 0 0)=a • vector 0 0 at ha;change L (vector 1 0)=b • vector 1 0 at hb
  change L (vector 0 1)=c • vector 0 1 at hc;change L (vector 1 1)=d • vector 1 1 at hd
  change L (vector s 2)=e • vector t 2 at he
  have eq:vector 0 0+vector 1 1=vector 1 0+vector 0 1:=by funext i;fin_cases i <;> norm_num [vector]
  have q:=congrArg L eq;rw [map_add,map_add,ha,hb,hc,hd] at q
  have q₀:=congrFun q 0;have q₁:=congrFun q 1;have q₂:=congrFun q 2
  norm_num [vector] at q₀ q₁ q₂
  have hba:b=a:=by linarith
  have hca:c=a:=by linarith
  have anz:a≠0:=by
    intro z;rw [z,zero_smul,←L.map_zero] at ha
    have v:=congrFun (inj ha) 0;norm_num [vector] at v
  have decomp (x:ℝ):vector x 2=(-1-x) • vector 0 0+x • vector 1 0+(2:ℝ) • vector 0 1:=by
    funext i;fin_cases i <;> norm_num [vector] <;> ring
  have qq:L (vector s 2)=a • vector s 2:=by
    rw [decomp s,map_add,map_add,map_smul,map_smul,map_smul,ha,hb,hc,hba,hca]
    funext i;fin_cases i <;> norm_num [vector] <;> ring
  have res:=qq.symm.trans he
  have e₀:=congrFun res 0;have e₁:=congrFun res 1
  norm_num [vector] at e₀ e₁;rw [←e₀] at e₁;exact mul_left_cancel₀ anz e₁
theorem actual_modulus {s t:ℝ} (F:Diff) (j k:Fin 5→Chart) (p q:Point) (atp:∀i,(j i).path 0=p)
    (atq:∀i,(k i).path 0=q) (hp:F.val p=q) (hj:∀i,deriv (j i).path 0=dirs s i)
    (hk:∀i,deriv (k i).path 0=dirs t i) (place:∀i,image F (j i).line=(k i).line):s=t:=by
  apply mark_rigid (derivative F p) (derivative_injective F p)
  intro i;obtain ⟨r,hr⟩:=transported F (j i) (k i) (place i) 0
  have ck:(k i).clock q=0:=(atq i) ▸ (k i).read 0
  rw [atp i,hp,ck,hj i,hk i] at hr;exact ⟨r,hr⟩
#print axioms mark_rigid
#print axioms actual_modulus
end LQG.Kinematics.Graph.AnalyticLines.Tangents
