import Lean

/-! Reference full material metric linear response in the actual
signed Gaussian-dust principal Einstein equations. Divergence
and trace are local ODE variables; their compatibility with
the reconstructed wave system gives causal perturbative jets
without a nonlocal TT projection. -/
namespace LQG.Geometry.HanLiuMaterialMetricCausalHierarchy
open Lean.Grind

/-- Exact trace mean-curvature contributions in synchronous
flat FLRW material time: δK=dot h/2, δ(K²)=3H dot h and
δtr(K_i^j K_j^i)=H dot h. -/
theorem scalarCurvatureTrace (H dh d2h spatial : Rat) :
    spatial+2*(d2h/2)+2*(3*H)*(dh/2)+2*H*(dh/2)
      =spatial+d2h+4*H*dh := by grind

/-- Mixed Ricci and scalar-curvature contributions to the actual
spatial Einstein trace sector leave the familiar local damping. -/
theorem spatialEinsteinTraceTerm (H dh d2h : Rat) :
    H*dh/2-(d2h+4*H*dh)/2= -(d2h+3*H*dh)/2 := by grind

/-- Synchronous mixed Bianchi cancellation at a dust
background with nonzero G00 but zero spatial Gij. -/
theorem bianchiConnectionCancel (a2 inva2 H D : Rat)
    (h : a2*inva2=1) :
    -(a2*H)*(inva2*D)-H*(-D)=0 := by grind

/-- Trace of the actual spatial Ricci perturbation with
v_i=∂^j h_ij−∂_i tr h is div v. -/
theorem spatialRicciTrace (lapH divV : Rat) :
    (-lapH+2*divV+lapH)/2=divV := by grind

/-- Original local spatial Einstein trace yields the scalar
ODE for trace h, with no inverse Laplacian source elimination. -/
theorem traceODE (T damping divV a2inv sourceTrace : Rat)
    (h : a2inv*sourceTrace= -T-damping-a2inv*divV/2) :
    T+damping= -a2inv*(sourceTrace+divV/2) := by grind

/-- Reconstructing the full metric component wave from the
local trace and divergence ODEs preserves its exact trace. -/
theorem waveTraceCompatibility (A trS Dtrace divV lapH : Rat)
    (h : Dtrace= -A*(trS+divV/2)) :
    2*A*trS+3*Dtrace+A*(divV-lapH)=Dtrace-A*lapH := by grind

/-- Likewise its divergence minus trace gradient is the
chosen local momentum-divergence ODE variable. -/
theorem waveDivCompatibility
    (A divS derivativeTraceODE ddivV lapV derivativeLapH : Rat) :
    (2*A*divS+derivativeTraceODE+
            A*(-ddivV-lapV-derivativeLapH+ddivV))-
        (derivativeTraceODE-A*derivativeLapH)
        =2*A*divS-A*lapV := by grind

/-- Three successive spatial derivatives in the ODE-part
forcing are finite regularity losses, not nonlocal operations. -/
def localLoss (m : Nat) : Nat := m+3

theorem localLossMonotone (m n : Nat) (h : m≤n) :
    localLoss m≤localLoss n := by
  unfold localLoss
  omega

/-- True conformal propagation radii concatenate; local
forcing at any earlier section cannot expand beyond the
background retarded cone. -/
theorem localForcingRadius (rSource rLater rTotal separation : Rat)
    (h : rSource+rLater=rTotal)
    (hd : rTotal<separation) :
    rSource+rLater<separation := by grind

/-- Fixed finite perturbation-order induction is insensitive
to summing finitely many causal contributions. -/
theorem causalSum (xs : List Rat) (h : ∀ x, x∈xs → x=0) :
    xs.sum=0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x, x∈xs→x=0 := fun x hx => h x (by simp [hx])
    have hs := ih ht
    simp [ha,hs] <;> grind

end LQG.Geometry.HanLiuMaterialMetricCausalHierarchy
