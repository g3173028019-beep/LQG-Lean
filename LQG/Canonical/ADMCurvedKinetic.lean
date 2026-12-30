import LQG.Canonical.ADMCurvedLeviCivita
/-! Actual canonical DeWitt kinetic density: its momentum derivative
is the metric velocity, whereas its metric derivative and that of √q
are ultralocal in the lapse. Nothing is discarded prior to taking the
antisymmetric canonical bracket. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def zeroMat :Mat R:=fun _ _=>0
theorem prod_zero (a:Mat R):prod a zeroMat=zeroMat :=by funext i j;unfold prod zeroMat three;grind
theorem zero_prod (a:Mat R):prod zeroMat a=zeroMat :=by funext i j;unfold prod zeroMat three;grind
theorem add_zero_mat (a:Mat R):matPlus a zeroMat=a :=by funext i j;unfold matPlus zeroMat;grind
theorem zero_add_mat (a:Mat R):matPlus zeroMat a=a :=by funext i j;unfold matPlus zeroMat;grind
theorem derivative_trace (A:AlgDer R)(q:Mat R):A.d (tr q)=tr (entryD A q) :=by simp only [tr,entryD,d_three]

theorem derivative_square_trace (A:AlgDer R)(x:Mat R):
    A.d (tr (prod x x))=2*tr (prod x (entryD A x)):=by
  rw [derivative_trace,matrix_derivative_product,trace_plus,cyclic (entryD A x) x];grind

theorem d_half (A:AlgDer R)(half:R)(hh:half+half=1):A.d half=0 :=by
  have e:=congrArg A.d hh;rw [A.add,d_one] at e
  have h:=congrArg (fun a:R=>half*a) e
  have s:=congrArg (fun a:R=>a*A.d half) hh;grind

def kinetic (inv half:R)(q p:Mat R):R:=
  let x:=prod p q
  inv*(tr (prod x x)-half*(tr x * tr x))

/-- Canonical momentum derivative of the explicit quadratic kinetic
term for a test δπ. The matrix trace pairing agrees with componentwise
contraction on symmetric tensors. No inverse metric identity is needed. -/
theorem kinetic_p_velocity (A:AlgDer R)(q p:Mat R)(inv half:R)(hh:half+half=1)
    (qfixed:entryD A q=zeroMat)(ifixed:A.d inv=0):
    A.d (kinetic inv half q p)=tr (prod (entryD A p) (metricChange inv q p)) := by
  have e:entryD A (prod p q)=prod (entryD A p) q :=by
    rw [matrix_derivative_product,qfixed,prod_zero,add_zero_mat]
  simp only [kinetic,A.mul,A.sub,ifixed,d_half A half hh,derivative_square_trace]
  simp only [derivative_trace,e]
  simp only [metricChange,deWitt,sm_right,sub_right,tr_sm,tr_sub]
  rw [cyclic (prod p q) (prod (entryD A p) q),assoc (entryD A p) q (prod p q)]
  have h:=congrArg (fun a:R=>a*(inv*tr (prod p q)*tr (prod (entryD A p) q))) hh
  grind

def volumeResponse (ρ half:R)(u t:Mat R):R:=half*ρ*tr (prod u t)
def recipResponse (ρ inv half:R)(u t:Mat R):R:= -(inv*inv*volumeResponse ρ half u t)
def invResponse (u t:Mat R):Mat R:=sm (-1) (prod (prod u t) u)
def densityResponse (ρ half:R)(u t:Mat R):Mat R:=
  matPlus (sm (volumeResponse ρ half u t) u) (sm ρ (invResponse u t))

theorem volume_response (A:AlgDer R)(q u t:Mat R)(qu:prod q u=Id)
    (ρ inv half m:R)(vol:ρ*ρ=detMetric q)(un:inv*ρ=1)(hh:half+half=1)
    (vary:entryD A q=sm m t):A.d ρ=m*volumeResponse ρ half u t :=by
  rw [actual_volume_derivative A q u qu ρ inv half vol un hh,vary,sm_right,tr_sm]
  unfold volumeResponse;grind

theorem reciprocal_response (A:AlgDer R)(q u t:Mat R)(qu:prod q u=Id)
    (ρ inv half m:R)(vol:ρ*ρ=detMetric q)(un:inv*ρ=1)(hh:half+half=1)
    (vary:entryD A q=sm m t):A.d inv=m*recipResponse ρ inv half u t :=by
  rw [actual_inverse_volume_derivative A ρ inv un,volume_response A q u t qu ρ inv half m vol un hh vary]
  unfold recipResponse;grind

theorem density_response (A:AlgDer R)(q u t:Mat R)(qu:prod q u=Id)(uq:prod u q=Id)
    (ρ inv half m:R)(vol:ρ*ρ=detMetric q)(un:inv*ρ=1)(hh:half+half=1)
    (vary:entryD A q=sm m t):entryD A (sm ρ u)=sm m (densityResponse ρ half u t) :=by
  have er:=volume_response A q u t qu ρ inv half m vol un hh vary
  have ei:=actual_inverse_derivative A q u qu uq
  rw [vary,sm_right,sm_left] at ei
  funext i j
  have e:=congrArg (fun a:Mat R=>a i j) ei
  simp only [entryD,sm] at e
  simp only [entryD,sm,A.mul,er,densityResponse,matPlus,invResponse];grind

def kineticQResponse (ρ inv half:R)(q u p t:Mat R):R:=
  let x:=prod p q
  let dx:=prod p t
  recipResponse ρ inv half u t*(tr (prod x x)-half*(tr x * tr x))+
    inv*(2*tr (prod x dx)-half*(tr dx*tr x+tr x*tr dx))

theorem kinetic_response (A:AlgDer R)(q u p t:Mat R)(qu:prod q u=Id)
    (ρ inv half m:R)(vol:ρ*ρ=detMetric q)(un:inv*ρ=1)(hh:half+half=1)
    (vary:entryD A q=sm m t)(fixed:entryD A p=zeroMat):
    A.d (kinetic inv half q p)=m*kineticQResponse ρ inv half q u p t :=by
  have ep:entryD A (prod p q)=sm m (prod p t) :=by
    rw [matrix_derivative_product,vary,fixed,zero_prod,zero_add_mat,sm_right]
  have er:=reciprocal_response A q u t qu ρ inv half m vol un hh vary
  simp only [kinetic,kineticQResponse,A.mul,A.sub,er,d_half A half hh,
    derivative_square_trace]
  simp only [derivative_trace,ep,sm_right,tr_sm];grind

#print axioms kinetic_p_velocity
#print axioms kinetic_response
#print axioms density_response
end LQG.Canonical.CurvedADM
