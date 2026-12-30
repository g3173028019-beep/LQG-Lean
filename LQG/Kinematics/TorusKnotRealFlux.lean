import LQG.Kinematics.TrefoilAnalyticAL
import LQG.Kinematics.KnotInteriorLocalControl
import LQG.Kinematics.SmoothFluxSampling
import LQG.Kinematics.FluxSelectedPrivateHaar
/-! Real topology and normalized SU(2): finite puncture control now uses an
ordinary C-infinity compact bump, including against whole competing closed
supports rather than only finitely many sampled vertices. No compactness
or smoothness is inferred from arc-rationality alone. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.ImplicitKnot.TorusFlux
open Trefoil Trefoil.TorusKnot TrefoilAL RationalContacts Set MeasureTheory
open PL.Surface SpinAxis
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
theorem smooth_val (p:List ℝ):ContDiff ℝ (⊤:ℕ∞) (val p):=by
  induction p with
  | nil=>exact contDiff_const
  | cons a p ih=>exact contDiff_const.add (contDiff_id.mul ih)
theorem smooth_rat {f:ℝ→ℝ} (r:Rational f):ContDiff ℝ (⊤:ℕ∞) f:=by
  obtain ⟨a,b,ident⟩:=r
  have e:f=fun x=>val a x/val b x:=funext fun x=>(eq_div_iff (ident x).1).mpr (by rw [mul_comm];exact (ident x).2)
  rw [e];exact (smooth_val a).div (smooth_val b) (fun x=>(ident x).1)
theorem actual_deriv {f:ℝ→ℝ} {a b:ℝ} (jet:Jet f a b):HasDerivAt f b 0:=by
  obtain ⟨rem,J,e⟩:=jet
  have D: DifferentiableAt ℝ rem 0:=(smooth_rat J).differentiable (by norm_num) 0
  rw [show f=(fun x=>a+b*x+x*x*rem x) from funext e]
  simpa using ((hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_const (0:ℝ) b).mul (hasDerivAt_id 0))).add
    (((hasDerivAt_id 0).mul (hasDerivAt_id 0)).mul D.hasDerivAt)
theorem continuous_power (n:ℤ):
    Continuous (fun x:ℝ=>(rawInt (trig x).val n).re) ∧ Continuous (fun x:ℝ=>(rawInt (trig x).val n).im):=by
  have nat (m:ℕ):Continuous (fun x:ℝ=>(rawNat (trig x).val m).re) ∧
      Continuous (fun x:ℝ=>(rawNat (trig x).val m).im):=by
    induction m with
    | zero=>exact ⟨continuous_const,continuous_const⟩
    | succ m ih=>exact ⟨(Real.continuous_cos.mul ih.1).sub (Real.continuous_sin.mul ih.2),
        (Real.continuous_cos.mul ih.2).add (Real.continuous_sin.mul ih.1)⟩
  cases n with
  | ofNat n=>exact nat n
  | negSucc n=>exact ⟨(nat (n+1)).1,(nat (n+1)).2.neg⟩
def carrier (s:Slope) (l r:ℝ):Set PL.Point:={p|equation s l r (triple p)=0}
theorem geo_closed {l r:ℝ} (h:Radii l r) (s:Slope):IsClosed (carrier s l r):=by
  let run:=fun x:ℝ=>vec (spacePoint s l r (trig x))
  have C:Continuous run:=by
    let A:=fun x:ℝ=>rawInt (trig x).val s.first
    let B:=fun x:ℝ=>rawInt (trig x).val s.second
    have ia:∀x,(ClosedCarrier.deckPower (trig x) s.first).val=A x:=fun x=>value_int .. 
    have ib:∀x,(ClosedCarrier.deckPower (trig x) s.second).val=B x:=fun x=>value_int .. 
    have e:∀x,1-r*(B x).im≠0:=fun x=>by
      have p:=torus_avoids_north h (winding s (trig x));change 0<1-r*(ClosedCarrier.deckPower (trig x) s.second).val.im at p
      rw [ib] at p;exact p.ne'
    have a:=continuous_power s.first;have b:=continuous_power s.second
    have inv:Continuous (fun x:ℝ=>(1-r*(B x).im)⁻¹):=(continuous_const.sub (continuous_const.mul b.2)).inv₀ e
    apply continuous_pi;intro i
    fin_cases i
    · simpa only [run,vec,spacePoint,project,pairL,winding,Z.scale,ia,ib] using inv.mul (continuous_const.mul a.1)
    · simpa only [run,vec,spacePoint,project,pairL,winding,Z.scale,ia,ib] using inv.mul (continuous_const.mul a.2)
    · simpa only [run,vec,spacePoint,project,pairL,winding,Z.scale,ia,ib] using inv.mul (continuous_const.mul b.1)
  have same:run '' Icc (-Real.pi) Real.pi=carrier s l r:=by
    ext p;constructor
    · rintro ⟨x,_,rfl⟩
      exact (zero_eq ..).mpr ((true_image h s _).mpr ⟨trig x,rfl⟩)
    · intro hz
      obtain ⟨t,tEq⟩:=(true_image h s (triple p)).mp ((zero_eq ..).mp hz)
      obtain ⟨x,hx,xt⟩:=full_phase t
      exact ⟨x,hx,by dsimp only [run];rw [xt,tEq,right_vec]⟩
  rw [←same];exact (isCompact_Icc.image C).isClosed

theorem isolate {l r:ℝ} (h:Radii l r) (s:Slope) (t:Phase ℝ)
    (bad:Set PL.Point) (closed:IsClosed bad) (privateSite:vec (spacePoint s l r t)∉bad) (k:SU2):
    let b:=nzTurn s; let n:=screen b l r (coord b (winding s t))
    ∃L:SmoothSmear,
      L.field (vec (spacePoint s l r t))=k ∧ (∀q∈bad,L.field q=1) ∧
      (∀q∈carrier s l r,n (triple q)=0→q≠vec (spacePoint s l r t)→L.field q=1) ∧
      HasDerivAt (fun x:ℝ=>n (spacePoint s l r (t*base x))) (rate (slopeOf s b)) 0 ∧
      rate (R:=ℝ) (slopeOf s b)≠0:=by
  let b:=nzTurn s;let p:=vec (spacePoint s l r t);let n:=screen b l r (coord b (winding s t))
  obtain ⟨xs,cover⟩:=finite_hits h s t b (chosen_nonzero s)
  let A:Finset PL.Point:=(xs.map vec).toFinset.erase p
  let E:=bad ∪ (↑A:Set PL.Point)
  have openE:IsOpen Eᶜ:=(closed.union A.finite_toSet.isClosed).isOpen_compl
  have away:p∉E:=by simp [E,A,p,privateSite]
  obtain ⟨f,inE,compact,D,_,one⟩:=exists_contDiff_tsupport_subset (n:=⊤) (openE.mem_nhds away)
  obtain ⟨axis,a,rotate⟩:=LQG.Geometry.AxisSurjective.exists_axis_curve k
  let L:SmoothSmear:=⟨axis,fun x=>a*f x,contDiff_const.mul D,compact.mul_left (f:=fun _=>a)⟩
  have zero (x:PL.Point) (g:x∈E):L.field x=1:=by
    have no:x∉tsupport f:=fun hx=>(inE hx) g
    simp [L,SmoothSmear.field,image_eq_zero_of_notMem_tsupport no,curve_zero]
  refine ⟨L,by simp [L,SmoothSmear.field,p,one,rotate],fun q hq=>zero q (.inl hq),?_,?_,rate_nonzero (chosen_nonzero s)⟩
  · intro q own hit ne
    have mem:triple q∈xs:=(cover _).mpr ⟨own,hit⟩
    apply zero q;right
    exact Finset.mem_erase.mpr ⟨ne,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,mem,right_vec q⟩)⟩
  · apply actual_deriv
    rw [funext (screen_trace h s b t)];exact signed_jet _
#print axioms geo_closed
#print axioms isolate
end LQG.Kinematics.Graph.AnalyticLines.ImplicitKnot.TorusFlux
