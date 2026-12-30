import LQG.Canonical.ADMCurvedMetricDet
/-! Obtain all three compatibility relations of the arbitrary-curved
Palatini calculation from the metric and its coordinate Levi-Civita
formula. Neither inverse compatibility nor density parallelism is a
primitive geometric input. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def firstKind (D:Derivs R)(q:Mat R)(i j a:Ix):R:=
  D.d i (q a j)+D.d j (q a i)-D.d a (q i j)
def leviCivita (D:Derivs R)(q u:Mat R)(half:R)(k i j:Ix):R:=
  half*three (fun a=>u k a*firstKind D q i j a)

theorem levi_torsion (D:Derivs R)(q u:Mat R)(half:R)(qs:∀i j,q i j=q j i)(k i j:Ix):
    leviCivita D q u half k i j=leviCivita D q u half k j i := by
  simp only [leviCivita,firstKind,three,qs];grind

theorem levi_lower_compatible (D:Derivs R)(q u:Mat R)(qu:prod q u=Id)
    (qs:∀i j,q i j=q j i)(half:R)(hh:half+half=1):lowerCompatible D (leviCivita D q u half) q := by
  intro k i j
  symm
  calc
    _ = half*(three (fun a=>firstKind D q k i a*prod q u j a)+
              three (fun a=>firstKind D q k j a*prod q u i a)) := by
      simp only [leviCivita,prod,three,qs];grind
    _ = D.d k (q i j) :=by
      rw [qu,sum_mul_delta,sum_mul_delta]
      have h:=congrArg (fun x:R=>x*D.d k (q i j)) hh
      simp only [firstKind,qs] at h ⊢;grind

def transpose (u:Mat R)(i j:Ix):R:=u j i
def conMat (g:Gamma R)(k:Ix):Mat R:=fun i j=>g i k j
theorem lower_matrix (D:Derivs R)(q:Mat R)(g:Gamma R)(compat:lowerCompatible D g q)(k:Ix):
    entryD (spatialDer D k) q=
      matPlus (prod (transpose (conMat g k)) q) (prod q (conMat g k)) := by
  funext i j;change D.d k (q i j)=_
  rw [compat]
  simp only [matPlus,prod,conMat,transpose,three];grind

theorem right_distrib_matrix (u a b:Mat R):prod (matPlus a b) u=matPlus (prod a u) (prod b u):=by
  funext i j;simp only [matPlus,prod,Semiring.right_distrib,three_add]

theorem inverse_compatible_of_lower (D:Derivs R)(q u:Mat R)(g:Gamma R)
    (qu:prod q u=Id)(uq:prod u q=Id)(hq:lowerCompatible D g q):inverseCompatible D g u :=by
  intro k i j
  have eqn:=actual_inverse_derivative (spatialDer D k) q u qu uq
  rw [lower_matrix D q g hq k,left_distrib_matrix,right_distrib_matrix,
      assoc u (prod (transpose (conMat g k)) q) u,assoc (transpose (conMat g k)) q u,
      qu,right_id,←assoc u q,uq,left_id] at eqn
  have e:=congrArg (fun m:Mat R=>m i j) eqn
  simp only [entryD,spatialDer,sm,matPlus,prod,transpose,conMat,three] at e ⊢;grind

theorem trace_plus (m n:Mat R):tr (matPlus m n)=tr m+tr n:=by simp only [tr,matPlus,three_add]

theorem volume_compatible_of_lower (D:Derivs R)(q u:Mat R)(g:Gamma R)
    (qu:prod q u=Id)(uq:prod u q=Id)(hq:lowerCompatible D g q)
    (ρ inv half:R)(volume:ρ*ρ=detMetric q)(unit:inv*ρ=1)(hh:half+half=1)(k:Ix):
    D.d k ρ=ρ*three (fun i=>g i k i) := by
  have e:=actual_volume_derivative (spatialDer D k) q u qu ρ inv half volume unit hh
  rw [lower_matrix D q g hq k,left_distrib_matrix,trace_plus,
    ←assoc u q,uq,left_id,cyclic u,assoc (transpose (conMat g k)) q u,
    qu,right_id] at e
  have h:=congrArg (fun v:R=>v*ρ*tr (conMat g k)) hh
  simp only [spatialDer,tr,transpose,conMat] at e h;grind

theorem density_compatible_of_lower (D:Derivs R)(q u:Mat R)(g:Gamma R)
    (qu:prod q u=Id)(uq:prod u q=Id)(hq:lowerCompatible D g q)
    (ρ inv half:R)(volume:ρ*ρ=detMetric q)(unit:inv*ρ=1)(hh:half+half=1):
    densityCompatible D g (sm ρ u) := by
  have v:=volume_compatible_of_lower D q u g qu uq hq ρ inv half volume unit hh
  have u':=inverse_compatible_of_lower D q u g qu uq hq
  unfold inverseCompatible at u'
  intro k i j
  simp only [sm,D.mul,v,u',three];grind

#print axioms levi_lower_compatible
#print axioms density_compatible_of_lower
end LQG.Canonical.CurvedADM
