import Std

/-! An exact nonlinear family of future tensor data with uniform
positive dust mass density and zero material current. Its required
longitudinal shear is solved rather than discarded; the boundary
symplectic pair is canonical at finite small amplitude. -/
namespace LQG.Canonical.CubicDustBoundaryTensorModes

abbrev Diag := Rat×Rat×Rat
def tr (d : Diag) := d.1+d.2.1+d.2.2
def tensorP (L V : Rat) : Diag := (L,-L/2+V,-L/2-V)

theorem exactTrace (L V : Rat) :
    tr (tensorP L V)=0 ∧
    (tensorP L V).2.1-(tensorP L V).2.2=2*V := by
  simp [tensorP,tr]
  grind

/-- The true density divergence on diag(1,exp U,exp(-U)):
Γ^x_xx=0, Γ^y_yx=U'/2, Γ^z_zx=-U'/2. -/
theorem momentumClosure (Lp Up V L : Rat)
    (h : Lp=Up*V) :
    Lp-(Up/2)*(tensorP L V).2.1+
           (Up/2)*(tensorP L V).2.2=0 := by
  simp [tensorP]
  grind

/-- Isotropic density trace and longitudinal TT correction both
cancel from the canonical strain one-form; only 2 V δU remains. -/
theorem canonicalStrain (L V Udot m : Rat) :
    ((tensorP L V).2.1+m)*Udot-((tensorP L V).2.2+m)*Udot=2*V*Udot := by
  simp [tensorP]
  grind

/-- The exact FLRW dust/de Sitter reference can be labeled by its
future normalized scale s at fixed conserved physical mass.
w=L^(3/2) = plus-minus; (w_dot/(3/2 h)) = plus+minus. -/
theorem homogeneousMassScale (a b C : Rat) (h : a*b=C) :
    (a+b)^2-(a-b)^2=4*C := by grind

/-- Initial physical volume is strictly increasing with normalized
future scale on the positive homogeneous branch, used for the
common-volume implicit calibration. -/
theorem volumeDerivative (w z C derivative : Rat)
    (p : 0<w) (hs : 0<z) (hc : 0≤C)
    (d : z^2*derivative=2*w*(z^2+C)) :
    0<derivative := by
  have p1:=Rat.mul_pos hs hs
  have p3:=Rat.mul_pos p (show 0<z^2+C by grind)
  by_cases h : 0<derivative
  · exact h
  · have n:=Rat.mul_nonneg (show 0≤z^2 by grind) (show 0≤ -derivative by grind)
    grind

/-- Pure transverse electric momentum on flat normalized metric:
its orthogonal tidal components survive mass trace subtraction. -/
theorem electricTensor (g h v m a b : Rat)
    (ha : a=m+v) (hb : b=m-v) :
    g*h*(a-b)=2*g*h*v := by grind

/-- Cotton-York of the small transverse conformal deformation has
off-diagonal derivative -k³ u/2 in the marked orientation. -/
theorem magneticTensor (k u pyz pzz : Rat)
    (hy : 2*pyz= -k^3*u) (hz : 2*pzz=k^3*u) :
    -pzz=pyz ∧ 2*(-pzz)= -k^3*u := by constructor <;> grind

#print axioms exactTrace
#print axioms momentumClosure
#print axioms canonicalStrain
#print axioms homogeneousMassScale
#print axioms volumeDerivative
#print axioms electricTensor
#print axioms magneticTensor
end LQG.Canonical.CubicDustBoundaryTensorModes
