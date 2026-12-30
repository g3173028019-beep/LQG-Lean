import LQG.Kinematics.GaussSpinBlocks

/-! Every individual Gauss-invariant magnetic ket gives a genuine,
faithful graph-Haar L² state of the same fixed spin sector. The complex
conjugation is essential in passing from ket covariants to coefficients
of actual matrix elements, because the Haar block here acts by transpose. -/
namespace LQG.Canonical.MagneticHaar
noncomputable section
open Matrix Finset LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.Block
open scoped InnerProductSpace
variable {V E:Type} [Fintype V] [Fintype E]
attribute [local instance] Classical.decEq
variable (Γ:LQG.Kinematics.Graph V E) (n:E→ℕ)
theorem entry (i j:Indices n):
    inner ℂ (mode n i) (Γ.gaussSpace.starProjection (mode n j))=magneticProjector Γ n j i:=by
  change inner ℂ _ ((projected Γ n j:Γ.gaussSpace):Space E)=_
  rw [projected_expansion,inner_sum]
  simp [inner_smul_right,orthonormal_iff_ite.mp (orthonormal n)]
theorem conjugate_entries (i j:Indices n):
    star (magneticProjector Γ n i j)=magneticProjector Γ n j i:=by
  rw [←entry Γ n j i,←entry Γ n i j]
  change (starRingEnd ℂ) (inner ℂ _ _)=_
  rw [inner_conj_symm]
  exact Γ.gaussSpace.inner_starProjection_left_eq_right _ _
def dual (c:Indices n→ℂ):Indices n→ℂ:=fun i=>star (c i)
theorem dual_action (c:Indices n→ℂ):
    (magneticProjector Γ n)ᵀ*ᵥdual n c=dual n (magneticProjector Γ n*ᵥc):=by
  funext i
  change (∑j,magneticProjector Γ n j i*star (c j))=star (∑j,magneticProjector Γ n i j*c j)
  simp only [star_sum,star_mul,conjugate_entries]
  exact sum_congr rfl (fun j _=>mul_comm _ _)
def wave (c:Indices n→ℂ):Γ.gaussSpace:=projectedMap Γ n (dual n c)
theorem embedding {c:Indices n→ℂ} (hc:c∈magneticFixed Γ n):
    (wave Γ n c:Space E)=synthesis n (dual n c):=by
  have h:=congrArg (fun l: (Indices n→ℂ)→ₗ[ℂ] Space E=>l (dual n c)) (transpose_action Γ n)
  change (wave Γ n c:Space E)=synthesis n ((magneticProjector Γ n)ᵀ*ᵥdual n c) at h
  have hp:magneticProjector Γ n*ᵥc=c:=(magnetic_isProj Γ n).map_id _ hc
  rwa [dual_action,hp] at h
theorem injective_fixed {c d:Indices n→ℂ} (hc:c∈magneticFixed Γ n) (hd:d∈magneticFixed Γ n)
    (he:wave Γ n c=wave Γ n d):c=d:=by
  have he':(wave Γ n c:Space E)=(wave Γ n d:Space E):=congrArg Subtype.val he
  rw [embedding Γ n hc,embedding Γ n hd] at he'
  have H:dual n c=dual n d:=faithful n he'
  funext i;exact star_injective (congrFun H i)
theorem physical_nonzero {c:Indices n→ℂ} (hc:c∈magneticFixed Γ n) (hn:c≠0):wave Γ n c≠0:=by
  intro h;apply hn
  apply injective_fixed Γ n hc (Submodule.zero_mem _)
  have hz:dual n 0=0:=by funext i;simp [dual]
  simpa only [wave,hz,map_zero] using h
#print axioms conjugate_entries
#print axioms embedding
#print axioms injective_fixed
#print axioms physical_nonzero
end
end LQG.Canonical.MagneticHaar
