import LQG.Geometry.TwoBundleFluxMoments
/-! Semiclassical boundary case at arbitrary spin: a balanced cut of the
unique two-bundle singlet does NOT become relatively sharp in its quantum
flux square. The result comes from the exact first two magnetic Newton
moments, not independently assigned classical fluctuations. -/
namespace LQG.Geometry.TwoBundleFluxNoise
open Lean.Grind
open LQG.Geometry.TwoBundleMatchingCounts LQG.Geometry.TwoBundleFluxMoments
open LQG.Geometry.LabeledMagneticFunctional LQG.Geometry.CutSingletPolynomial
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.MarkedMagneticRead
open LQG.Geometry.SubsetFluxCasimir
variable {A R:Type} [DecidableEq A] [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast

def moment (N k:Nat) (tag:A→Bool) (v e:List A) (u z:Bool→Spinor R) :=
  fullRead N (v++e) (u∘tag) (M k v (waveOn (v++e) (z∘tag)))
def normNum (N:Nat) (tag:A→Bool) (v e:List A) (u z:Bool→Spinor R) :=
  raw N (polars (u∘tag) (z∘tag) (v++e))
theorem total_cnt (tag:A→Bool) (v:List A) : cnt tag v true+cnt tag v false=v.length := by
  induction v with
  | nil => rfl
  | cons p t ih => cases h:tag p <;> simp [cnt,h] at * <;> omega

theorem fall_one (r:Nat) : fall r 1=(r:Int) := by simp [fall]
theorem fall_two (r:Nat) : fall r 2=(r:Int)*((r:Int)-1) := by
  cases r <;> simp [fall,fall_one] <;> grind

theorem first_two (n:Nat) (tag:A→Bool) (v e:List A) (hd:(v++e).Nodup)
    (hl:(v++e).length=(n+2)+(n+2)) (hc:cnt tag (v++e) true=n+2) (u z:Bool→Spinor R) :
    let N:=(n:R)+2;let r:=(cnt tag v true:R);let s:=(cnt tag v false:R)
    let H:=normNum (n+2) tag v e u z
    N*moment (n+2) 1 tag v e u z=(N+1)*r*s*H ∧
    (N-1)*moment (n+2) 2 tag v e u z=(N+1)*r*(r-1)*s*(s-1)*H := by
  dsimp only
  have h1:=cut_hypergeom (n+1) 1 tag v e hd hl hc u z
  have h2:=cut_hypergeom n 2 tag v e hd hl hc u z
  simp only [fall_one,fall_two] at h1 h2
  unfold normNum moment;grind

/-- Raw (unnormalized) squared-flux variance numerator H² Var(J_S²).
4J_S²=m(m+2)I-4L, while M_2=L²-mL. Thus the constant term drops out of
the central second moment and L² is represented by M_2+mM_1. -/
def varNum (N:Nat) (tag:A→Bool) (v e:List A) (u z:Bool→Spinor R) :=
  normNum N tag v e u z*(moment N 2 tag v e u z+(v.length:R)*moment N 1 tag v e u z)-
  (moment N 1 tag v e u z)^2
def meanFour (N:Nat) (tag:A→Bool) (v e:List A) (u z:Bool→Spinor R) :=
  (v.length:R)*((v.length:R)+2)*normNum N tag v e u z-4*moment N 1 tag v e u z

theorem polynomial_variance (N r s H U V:R)
    (h1:N*U=(N+1)*r*s*H) (h2:(N-1)*V=(N+1)*r*(r-1)*s*(s-1)*H) :
    N^2*(N-1)*(H*(V+(r+s)*U)-U^2)=(N+1)*r*s*(N-r)*(N-s)*H^2 := by
  calc
    _ =N^2*H*((N-1)*V)+N*(N-1)*H*(r+s)*(N*U)-(N-1)*(N*U)^2 := by grind
    _ = _ := by rw [h1,h2];grind

/-- For N≥2 and nonzero norm:
Var(J_S²)=(N+1) r s (N−r)(N−s)/(N²(N−1)).
The chosen cut takes r of one ray and s of the other, not necessarily
a whole higher-spin leg. -/
theorem decorated_variance (n:Nat) (tag:A→Bool) (v e:List A) (hd:(v++e).Nodup)
    (hl:(v++e).length=(n+2)+(n+2)) (hc:cnt tag (v++e) true=n+2) (u z:Bool→Spinor R) :
    let N:=(n:R)+2;let r:=(cnt tag v true:R);let s:=(cnt tag v false:R)
    N^2*(N-1)*varNum (n+2) tag v e u z=
    (N+1)*r*s*(N-r)*(N-s)*(normNum (n+2) tag v e u z)^2 := by
  have h:=first_two n tag v e hd hl hc u z
  have hh:=polynomial_variance _ _ _ _ _ _ h.1 h.2
  have m:=congrArg (fun (x:Nat)=>(x:R)) (total_cnt tag v)
  simp only [Semiring.natCast_add] at m
  unfold varNum;dsimp only;rw [←m];exact hh

private theorem balanced_mean_algebra (N r H U:R) (hu:N*U=(N+1)*r*r*H) :
    N*((r+r)*(r+r+2)*H-4*U)=4*r*(N-r)*H := by
  calc
    _=N*((r+r)*(r+r+2)*H)-4*(N*U) := by grind
    _=_ := by rw [hu];grind

private theorem balanced_var_algebra (N r H V W:R)
    (hv:N^2*(N-1)*V=(N+1)*r*r*(N-r)*(N-r)*H^2)
    (hw:N*W=4*r*(N-r)*H) : 16*N^2*(N-1)*V=(N+1)*(N*W)^2 := by
  calc
    _=16*(N^2*(N-1)*V) := by grind
    _=_ := by rw [hv,hw];grind

/-- Balanced cut r=s, exact E[J_S²]=r(N-r)/N. In particular the
relative variance is (N+1)/(N−1), not a decaying 1/N, when 0<r<N.
The fourth-power convention for the mean is explicit in the identity. -/
theorem balanced_boundary (n:Nat) (tag:A→Bool) (v e:List A) (hd:(v++e).Nodup)
    (hl:(v++e).length=(n+2)+(n+2)) (hc:cnt tag (v++e) true=n+2) (hr:cnt tag v true=cnt tag v false)
    (u z:Bool→Spinor R) :
    let N:=(n:R)+2;let r:=(cnt tag v true:R);let H:=normNum (n+2) tag v e u z
    N*meanFour (n+2) tag v e u z=4*r*(N-r)*H ∧
    16*N^2*(N-1)*varNum (n+2) tag v e u z=(N+1)*(N*meanFour (n+2) tag v e u z)^2 := by
  have h:=first_two n tag v e hd hl hc u z
  have v2:=decorated_variance n tag v e hd hl hc u z
  have m:=congrArg (fun (x:Nat)=>(x:R)) (total_cnt tag v)
  simp only [Semiring.natCast_add,←hr] at m
  dsimp only at *
  rw [←hr] at h v2
  have hm:((n:R)+2)*meanFour (n+2) tag v e u z=
      4*(cnt tag v true:R)*((n:R)+2-(cnt tag v true:R))*normNum (n+2) tag v e u z := by
    unfold meanFour;rw [←m];exact balanced_mean_algebra _ _ _ _ h.1
  exact ⟨hm,balanced_var_algebra _ _ _ _ _ v2 hm⟩
#print axioms decorated_variance
#print axioms balanced_boundary
end LQG.Geometry.TwoBundleFluxNoise
