import LQG.Canonical.LorentzianRegulator
/-! Upper half-space x⁰=u>0 on the spatial hyperboloid. Physical
coframe e=ℓ (du,dy,dz)/u, extrinsic K=e/ℓ. The torsion-free SO(3)
connection and both terms in the real Barbero curvature are calculated
from actual chart derivatives. Coordinates are *spatial* here. -/
namespace LQG.Canonical.Milne
noncomputable section
open Matrix
def basis: FiberForm:=![![1,0,0],![0,1,0],![0,0,1]]
def turn: FiberForm:=![![0,0,0],![0,0,-1],![0,1,0]]
def wave (v:V3) (p:V3):V3:=(p 0)⁻¹ •v
def K:Form1:=fun a=>wave (basis a)
def Γ:Form1:=fun a=>wave (turn a)
def e (ℓ:ℝ):Form1:=fun a x=>ℓ •K a x
def d (a:Coord):ℝ:=(Pi.single a (1:ℝ):V3) 0
theorem jet (x:V3) (hx:x 0≠0) (a:Coord) (v:V3) (i:Coord):
    HasDerivAt (fun t=>wave v (coordLine x a t) i) (-(d a)*(x 0)⁻¹^2*v i) 0:=by
  have h:HasDerivAt (fun t:ℝ=>x 0+t*d a) (d a) 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (d a)).const_add (x 0)
  have h0:x 0+(0:ℝ)*d a≠0:=by simpa using hx
  convert ((h.inv h0).mul_const (v i)) using 1 <;>
    simp [wave,coordLine,d,div_eq_mul_inv,inv_pow,mul_assoc,mul_comm,mul_left_comm] <;> ring
theorem dw (x:V3) (hx:x 0≠0) (a:Coord) (v:V3):
    dCoord (wave v) x a=(-(d a)*(x 0)⁻¹^2) • v:=funext fun i=>(jet x hx a v i).deriv
theorem regularK (x:V3) (hx:x 0≠0):ChartRegular K x:=fun a b i=>(jet x hx a (basis b) i).differentiableAt
theorem regularΓ (x:V3) (hx:x 0≠0):ChartRegular Γ x:=fun a b i=>(jet x hx a (turn b) i).differentiableAt
theorem crossScale (s:ℝ) (v w:V3):(s •v) ⨯₃ (s •w)=s^2 • (v ⨯₃ w):=by
  simp [LinearMap.smul_apply,smul_smul,pow_two]
private theorem torsion_coeff (a b:Coord):
    ((-d a) •basis b+turn a ⨯₃ basis b)-((-d b) •basis a+turn b ⨯₃ basis a)=0:=by
  funext i;fin_cases a <;> fin_cases b <;> fin_cases i <;> norm_num [d,Pi.single_apply,basis,turn,cross_apply]
private theorem curvature_coeff (a b:Coord):
    (-d a) •turn b-(-d b) •turn a+turn a ⨯₃ turn b=basis a ⨯₃ basis b:=by
  funext i;fin_cases a <;> fin_cases b <;> fin_cases i <;> norm_num [d,Pi.single_apply,basis,turn,cross_apply]
theorem covK (x:V3) (hx:x 0≠0) (a b:Coord):covCurl Γ K x a b=0:=by
  have h:=congrArg (fun z:V3=>(x 0)⁻¹^2 •z) (torsion_coeff a b)
  simp only [smul_sub,smul_add,smul_smul,smul_zero] at h
  simpa only [covCurl,covDerivative,K,Γ,dw x hx,wave,crossScale,mul_comm (-d _)] using h
theorem intrinsic (x:V3) (hx:x 0≠0) (a b:Coord):
    curvature Γ x a b=K a x ⨯₃ K b x:=by
  have h:=congrArg (fun z:V3=>(x 0)⁻¹^2 •z) (curvature_coeff a b)
  simp only [smul_sub,smul_add,smul_smul] at h
  simpa only [curvature,K,Γ,dw x hx,wave,crossScale,mul_comm (-d _)] using h
theorem physical_F (γ:ℝ) (x:V3) (hx:x 0≠0) (a b:Coord):
    curvature (connection Γ K γ) x a b=(1+γ^2) •(K a x ⨯₃ K b x):=by
  rw [barbero_curvature _ _ _ _ (regularΓ x hx) (regularK x hx),covK x hx,intrinsic x hx,smul_zero,add_zero,add_smul,one_smul]
theorem torsion_e (ℓ:ℝ) (x:V3) (hx:x 0≠0) (a b:Coord):covCurl Γ (e ℓ) x a b=0:=by
  have de (i j:Coord):dCoord (e ℓ j) x i=ℓ • dCoord (K j) x i:=by
    funext k;exact ((jet x hx i (basis j) k).const_mul ℓ).deriv.trans (congrArg (ℓ * ·) (jet x hx i (basis j) k).deriv.symm)
  have h:=congrArg (fun z:V3=>ℓ • z) (covK x hx a b)
  simpa only [covCurl,covDerivative,de,e,map_smul,smul_sub,smul_add,smul_zero] using h
#print axioms physical_F
#print axioms torsion_e
end
end LQG.Canonical.Milne
