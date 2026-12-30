import LQG.Kinematics.PolymerGaussianAngularLaw
import LQG.Kinematics.PolymerTwoMarkedGradient
/-! Genuine joint scaling of separation s and the fixed Fock smearing
radius r for the *same bounded point-holonomy response* as the polymer
graph experiment. Let η=r², c=s/r², H=(8π²)⁻¹. The covariance gap
D=C_r(0)−C_r(s) approaches Hc²/6 with an explicit remainder, while a
uniform lower bound handles paths with unbounded c. -/
namespace LQG.Kinematics.Polymer.Spatial.Heat
open Lean.Grind
variable {R:Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {E:R→R} (A:Angular E)(B:ExponentialBounds E)
theorem cancel_pos {j x:R}(pj:0<j)(p:0≤j*x):0≤x:=by
 apply Classical.byContradiction;intro h
 have neg:0< -x:=by grind
 have q:=OrderedRing.mul_pos pj neg;grind
include B in
theorem crossover (H c η ρ D:R) (hH:0≤H)(pη:0<η)(pρ:0≤ρ)
 (shape:4*ρ=c*c*η)(fourier:η*D=H*A.avg (loss ρ)):
 0≤D ∧ 0≤10*H*c*c-60*D ∧
 10*H*c*c-60*D≤H*c*c*c*c*η ∧ 2*H*c*c≤3*(4+c*c*η)*D:=by
 obtain ⟨d0,up,lo,global⟩:=covariance_bounds A B ρ pρ
 let U:=A.avg (loss ρ)
 have f:η*D=H*U:=fourier
 have g0:0≤H*U:=OrderedRing.mul_nonneg hH d0
 have g1:=OrderedRing.mul_nonneg hH (show 0≤2*ρ-3*U by dsimp [U];grind)
 have g2:=OrderedRing.mul_nonneg hH (show 0≤15*U-10*ρ+4*ρ*ρ by dsimp [U];grind)
 have g3:=OrderedRing.mul_nonneg hH (show 0≤3*(1+ρ)*U-2*ρ by dsimp [U];grind)
 have E1:η*(10*H*c*c-60*D)=20*H*(2*ρ-3*U):=by
   calc η*(10*H*c*c-60*D)=10*H*(c*c*η)-60*(η*D):=by grind
        _=20*H*(2*ρ-3*U):=by rw [←shape,f];grind
 have E2:η*(H*c*c*c*c*η-(10*H*c*c-60*D))=4*H*(15*U-10*ρ+4*ρ*ρ):=by
   calc η*(H*c*c*c*c*η-(10*H*c*c-60*D))=H*(c*c*η)*(c*c*η)-10*H*(c*c*η)+60*(η*D):=by grind
        _=4*H*(15*U-10*ρ+4*ρ*ρ):=by rw [←shape,f];grind
 have E3:η*(3*(4+c*c*η)*D-2*H*c*c)=4*H*(3*(1+ρ)*U-2*ρ):=by
   calc η*(3*(4+c*c*η)*D-2*H*c*c)=3*(4+c*c*η)*(η*D)-2*H*(c*c*η):=by grind
        _=4*H*(3*(1+ρ)*U-2*ρ):=by rw [←shape,f];grind
 have a:=cancel_pos pη (show 0≤η*D by rw [f];exact g0)
 have b:=cancel_pos pη (show 0≤η*(10*H*c*c-60*D) by rw [E1];grind)
 have d:=cancel_pos pη (show 0≤η*(H*c*c*c*c*η-(10*H*c*c-60*D)) by rw [E2];grind)
 have e:=cancel_pos pη (show 0≤η*(3*(4+c*c*η)*D-2*H*c*c) by rw [E3];grind)
 exact ⟨a,b,by grind,by grind⟩
/-- The Gaussian characteristic gives the real squared norm of the
two point-holonomy difference as 2(1−e^{−λ²D}). Quantifies the
whole nontrivial crossover, not just its quadratic expansion. -/
def response (E:R→R)(lSq D:R):R:=2*(1-E (lSq*D))
include B in
theorem gaussian_response (H c η ρ D Dstar lSq:R) (hH:0≤H)(pη:0<η)(pρ:0≤ρ)(hl:0≤lSq)
 (shape:4*ρ=c*c*η)(fourier:η*D=H*A.avg (loss ρ))(center:6*Dstar=H*c*c)
 (dec:∀x y:R,0≤x→x≤y→E y≤E x)
 (contract:∀x y:R,0≤x→x≤y→E x-E y≤y-x):
 0≤response E lSq Dstar-response E lSq D ∧
 30*(response E lSq Dstar-response E lSq D)≤lSq*H*c*c*c*c*η:=by
 obtain ⟨d0,u,l,_⟩:=crossover A B H c η ρ D hH pη pρ shape fourier
 have lo:=OrderedRing.mul_nonneg hl d0
 have c0:0≤Dstar-D:=by grind
 have le:=OrderedRing.mul_nonneg hl c0
 have hxy:lSq*D≤lSq*Dstar:=by grind
 have t:=dec _ _ lo hxy;have m:=contract _ _ lo hxy
 have s:=OrderedRing.mul_nonneg hl (show 0≤H*c*c*c*c*η-60*(Dstar-D) by grind)
 dsimp [response];grind
#print axioms crossover
#print axioms gaussian_response
end LQG.Kinematics.Polymer.Spatial.Heat
