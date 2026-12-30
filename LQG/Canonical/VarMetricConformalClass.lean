import LQG.Canonical.VarMetricTomography
/-! Exactly which *external metric label at one vertex* is visible to
both sides of the selected constraint bracket? The finite experiment
below identifies the conformal ray, not a choice of RNC scale. -/
namespace LQG.Canonical.VarReadout
open Lean.Grind Std
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem rescale (a b:R)(h:Sym R):scale a (scale b h)=scale (a*b) h:=by
   cases h;simp only [scale,Sym.mk.injEq];grind
theorem one_scale(h:Sym R):scale 1 h=h:=by cases h;simp only [scale,Sym.mk.injEq];grind
theorem positive_scale(h:Sym R)(p:positiveMetric h)(a:R)(ap:0<a):positiveMetric (scale a h):=by
  intro v vp;rw [q_scale];exact OrderedRing.mul_pos ap (p v vp)
def sameMeasurements (m k:Sym R):Prop:=
   (∀i,response m starA (probeA i).1 (probeA i).2=response k starA (probeA i).1 (probeA i).2) ∧
   (∀i,response m starB (probeB i).1 (probeB i).2=response k starB (probeB i).1 (probeB i).2)
theorem eq_iff_same (m k:Sym R)(pm:positiveMetric m)(pk:positiveMetric k):m=k ↔ sameMeasurements m k:=by
   constructor
   · intro e;rw [e];exact ⟨fun _=>rfl,fun _=>rfl⟩
   · intro h;exact same_six_amplitudes m k pm pk h.1 h.2

/-- d,e are squared lapse density-normalizing factors: d³=det h,
e³=det k. t,u are their reciprocals. For conformal k=c h one gets
e=c d from the determinant and positivity; explicitly not an input. -/
theorem measurements_iff_conformal (h k:Sym R)(ph:positiveMetric h)(pk:positiveMetric k)
   (d e t u:R)(pd:0<d)(pe:0<e)(pt:0<t)(pu:0<u)
   (ht:d*t=1)(ku:e*u=1)(hd:d^3=det h)(kd:e^3=det k) :
   sameMeasurements (scale t h) (scale u k) ↔ ∃c:R,0<c ∧ k=scale c h:=by
   rw [←eq_iff_same _ _ (positive_scale h ph t pt) (positive_scale k pk u pu)]
   constructor
   · intro z;refine ⟨e*t,OrderedRing.mul_pos pe pt,?_⟩
     have a:=congrArg (scale e) z;rw [rescale,rescale,ku,one_scale] at a;exact a.symm
   · rintro ⟨c,pc,hc⟩
     have cb:e^3=(c*d)^3:=by rw [kd,hc,det_scale,←hd];grind
     have cp:=OrderedRing.mul_pos pc pd
     have eq1:0<e^2+e*(c*d)+(c*d)^2:=by
        have x:=OrderedRing.mul_pos pe pe
        have y:=OrderedRing.mul_pos pe cp
        have z:=OrderedRing.mul_pos cp cp;grind
     have eq2:(e-c*d)*(e^2+e*(c*d)+(c*d)^2)=0:=by grind
     have ce:e=c*d:=by
        have x:=Field.mul_inv_cancel (Preorder.ne_of_gt eq1)
        have y:=congrArg (fun z:R=>z*(e^2+e*(c*d)+(c*d)^2)⁻¹) eq2
        have v:=congrArg (fun z:R=>(e-c*d)*z) x;grind
     have s:=congrArg (fun x:R=>x*t) ku
     have a:=congrArg (fun x:R=>x*(u*c)) ht
     have id:u*c=t:=by rw [ce] at s;grind
     rw [hc,rescale,id]

#print axioms measurements_iff_conformal
end LQG.Canonical.VarReadout
