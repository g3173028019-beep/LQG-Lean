import LQG.Kinematics.CurvedFluxGroup
/-! To act on old straight lines by a genuinely curved analytic surface,
use one global real chart on each actual nondegenerate affine line. This
lets different segments on the same line use the *same* flux parameter,
including at repeated contacts such as entry and exit from a sphere.
The auxiliary parabola below stores a one-dimensional contact algorithm
only; its defining level is pulled back from the real spatial line. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface
open PL AffineSubspace
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def Genuine (L:Line):Prop:=∃x y:Point,x≠y ∧ carrier x y=L
structure Param (L:Line) where
  origin:Point
  tip:Point
  support:carrier origin tip=L
  embed:ℝ→ᵃ[ℝ]Point
  time:Point→ℝ
  mem_line (r:ℝ):embed r∈L
  time_embed (r:ℝ):time (embed r)=r
  embed_time (p:Point):p∈L→embed (time p)=p
theorem charts_exist {L:Line} (g:Genuine L):Nonempty (Param L):=by
  obtain ⟨x,y,ne,eq⟩:=g
  obtain ⟨i,diff⟩:=Function.ne_iff.mp ne
  let γ:=AffineMap.lineMap x y (k:=ℝ)
  let t (p:Point):ℝ:=(p i-x i)/(y i-x i)
  have left (r:ℝ):t (γ r)=r:=by
    simp [t,γ,AffineMap.lineMap_apply_module',Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    field_simp [sub_ne_zero.mpr diff.symm]
  exact ⟨{origin:=x,tip:=y,support:=eq,embed:=γ,time:=t,
          mem_line:=fun r=>eq ▸ mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨r,rfl⟩,
          time_embed:=left,
          embed_time:=fun p hp=>by
            obtain ⟨r,hr⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp (eq.symm ▸ hp)
            change γ r=p at hr;rw [←hr,left]}⟩
def chart (L:Line) (h:Genuine L):Param L:=Classical.choice (charts_exist h)
abbrev template:=parabola.analytic
def virtualLevel {L:Line} (D:Param L) (S:Level):Level where
  F p:=S.F (D.embed (p 0))
  analytic:=by
    intro p _
    have ev:AnalyticAt ℝ (fun p:Point=>p 0) p:=
      ((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 0).toContinuousLinearMap).analyticAt p
    have emb:AnalyticAt ℝ D.embed (p 0):=by
      rw [D.embed.decomp]
      exact (D.embed.linear.toContinuousLinearMap.analyticAt _).add analyticAt_const
    have path:AnalyticAt ℝ (fun x:Point=>D.embed (x 0)) p:=AnalyticAt.comp (f:=fun x:Point=>x 0) emb ev
    exact AnalyticAt.comp (f:=fun x:Point=>D.embed (x 0)) (S.analytic _ (Set.mem_univ _)) path
theorem match_height {L:Line} (D:Param L) (S:Level) (t:ℝ):height (virtualLevel D S) template t=S.F (D.embed t):=rfl
def profile {L:Line} (D:Param L) (h:Point→SU2) (p:Point):SU2:=h (D.embed (p 0))
def request {L:Line} (D:Param L) (e:Segment):Request:=(template,D.time e.1,D.time e.2)
def virtual {L:Line} (D:Param L) (a:Segment→SU2):Edge→SU2
  | .inl _=>1
  | .inr (_,s,t)=>a (D.embed s,D.embed t)
theorem virtual_meas {L:Line} (D:Param L):Measurable (virtual D):=by
  apply measurable_pi_iff.mpr;rintro (_|⟨_,s,t⟩)
  · exact measurable_const
  · exact measurable_pi_apply _
def vSeed {L:Line} (D:Param L) (w:PL.Frames):Seed:=(fun _=>1,fun i=>w (L,D.embed i.2))
theorem virtual_agrees {L:Line} (D:Param L) (w:PL.Frames) (q:Request):
    Flux.Agree q (virtual D (PL.field w)) (connection (vSeed D w)):=by
  intro s _ t _
  exact Surface.ratio_on_line w D.support (D.mem_line s) (D.mem_line t)
#print axioms charts_exist
#print axioms match_height
#print axioms virtual_agrees
end LQG.Kinematics.Graph.Curved.GeneralSurface
