import LQG.Canonical.SphereTotalBracket

/-! Scope-specific no-go WITHOUT a quadratic, separable or parity ansatz:
an arbitrary local matter density h(a,b,Kφ,φ,Π,φ′) (no Kₓ or triad
derivatives) cannot supply the prescribed nonconstant hypersurface
deformation β(Kφ) while keeping the radial diffeomorphism generator.
The matter jets arise from a single function, not independent adjustable
coefficients. Counterterms depending on a′, p, additional canonical
pairs, nonlocality or generator changes are outside this result. -/
namespace LQG.Canonical.Sphere.Matter.NoGo
noncomputable section
/-- hₓ etc denote *partial derivatives* of the unsmeared density; hu is
the derivative with respect to φ′, dhu its total spatial derivative. -/
structure HJet where
  ha:ℝ
  hb:ℝ
  hk:ℝ
  hφ:ℝ
  hπ:ℝ
  hu:ℝ
  dhu:ℝ
def total (j:HJet) (n dn ddn a b p u du db f df g dg:ℝ):Gradient:=
  ⟨-1/2*eulerA n dn ddn a b u du db f+n*j.ha,
   -1/2*jacB n dn a b u f+n*j.hb,-1/2*jacP n g,-1/2*jacK n a b p df dg+n*j.hk,
    n*j.hφ-dn*j.hu-n*j.dhu,n*j.hπ⟩
/-- Form the three canonical pairs first. Antisymmetrization eliminates
all radial total derivatives of h_φ′; the extra term arises precisely
from the lapse-gradient piece of δH_g/δb paired with δh/δKφ. -/
theorem unrestricted_bracket (j:HJet) (n dn ddn m dm ddm a b p u du db f df g dg:ℝ):
    pairing (total j n dn ddn a b p u du db f df g dg)
      (total j m dm ddm a b p u du db f df g dg)=
    poissonJet n dn ddn m dm ddm a b p u du db f df g dg+
       (n*dm-m*dn)*(j.hπ*j.hu+a^2/b^2*u*j.hk):=by
  unfold pairing total poissonJet jacP jacK jacB;ring

/-- Freeze the metric at a=b=1 and the undifferentiated scalar at a
point. Its metric derivative a′ remains free and its scalar momentum
π and radial gradient u are independent. -/
abbrev Density:=ℝ→ℝ→ℝ→ℝ
def Kp (h:Density) (k p u:ℝ):ℝ:=deriv (fun z=>h z p u) k
def Pp (h:Density) (k p u:ℝ):ℝ:=deriv (fun z=>h k z u) p
def Up (h:Density) (k p u:ℝ):ℝ:=deriv (h k p) u
def fits (h:Density) (β:ℝ→ℝ):Prop:=∀k p u a':ℝ,
     Pp h k p u*Up h k p u+a'*Kp h k p u=β k*p*u
theorem no_K (h:Density) (β:ℝ→ℝ) (hc:fits h β) (k p u:ℝ):Kp h k p u=0:=by
  have h0:=hc k p u 0
  have h1:=hc k p u 1
  linarith
theorem unique_beta (h:Density) (β:ℝ→ℝ) (reg:∀p u,Differentiable ℝ (fun k=>h k p u))
    (hc:fits h β) (k l:ℝ):β k=β l:=by
  have eq:h k=h l:=by
    funext p u
    exact is_const_of_deriv_eq_zero (reg p u) (fun z=>no_K h β hc z p u) k l
  have hp:Pp h k 1 1=Pp h l 1 1:=by unfold Pp;rw [eq]
  have hu:Up h k 1 1=Up h l 1 1:=by unfold Up;rw [eq]
  have a:=hc k 1 1 0;have b:=hc l 1 1 0
  rw [hp,hu] at a
  linarith
theorem no_local_scalar {δ:ℝ} (hd:δ≠0):
    ¬∃h:Density,(∀p u,Differentiable ℝ (fun k=>h k p u)) ∧
       fits h (fun k=>(polyG δ).dx k):=by
  rintro ⟨h,r,m⟩
  have e:=unique_beta h (fun k=>(polyG δ).dx k) r m 0 (Real.pi/(2*δ))
  simp only [polyG_deriv hd,mul_zero,Real.cos_zero] at e
  rw [show 2*δ*(Real.pi/(2*δ))=Real.pi by field_simp [hd],Real.cos_pi] at e
  norm_num at e
#print axioms unrestricted_bracket
#print axioms unique_beta
#print axioms no_local_scalar
end
end LQG.Canonical.Sphere.Matter.NoGo
