import LQG.Kinematics.MovingCutCylindricalAction
/-! An embedded cut rotates a whole half-carrier of pinned holonomy
frames together. This is different from bumping a single endpoint:
segments wholly on either side cancel the rotation, even if their
coordinate supports overlap a Wilson word. Haar invariance is exact
on the full uncountable product. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut
open PL Set Filter MeasureTheory MeasureTheory.Measure GermDiff
set_option backward.isDefEq.respectTransparency false
structure Mask where
  side:Track→ℝ→Bool
  base:∀c,side c 0=false
def shift (M:Mask) (h:SU2) (z:Pin.Seed) (i:Pin.Flag):SU2:=(if M.side i.1 i.2 then h else 1)*z i
theorem shift_joint (M:Mask):Measurable (fun z:Pin.Seed×SU2=>shift M z.2 z.1):=by
  apply measurable_pi_iff.mpr;intro i;unfold shift;split <;> fun_prop
theorem shift_law (M:Mask) (h:SU2):MeasurePreserving (shift M h) Pin.NZLaw Pin.NZLaw:=by
  let p (i:Pin.Flag):MeasurePreserving (fun v:SU2=>(if M.side i.1 i.2 then h else 1)*v) H H:=measurePreserving_mul_left H _
  refine ⟨measurable_pi_iff.mpr (fun i=>(p i).measurable.comp (measurable_pi_apply i)),?_⟩
  unfold shift Pin.NZLaw Infinite.edgeLaw;rw [infinitePi_map_pi (fun _:Pin.Flag=>H) (fun i=>(p i).measurable)];simp_rw [(p _).map_eq]
theorem randomized (M:Mask):MeasurePreserving (fun z:Pin.Seed×SU2=>shift M z.2 z.1) (Pin.NZLaw.prod H) Pin.NZLaw:=by
  have m:Measurable (Function.uncurry (shift M)):=by
    change Measurable ((fun z:Pin.Seed×SU2=>shift M z.2 z.1) ∘ (Prod.swap:SU2×Pin.Seed→Pin.Seed×SU2));exact (shift_joint M).comp measurable_swap
  have k:MeasurePreserving (fun z:SU2×Pin.Seed=>(z.1,shift M z.1 z.2)) (H.prod Pin.NZLaw) (H.prod Pin.NZLaw):=
    (MeasurePreserving.id H).skew_product (g:=shift M) m (Eventually.of_forall (fun h=>(shift_law M h).map_eq))
  exact measurePreserving_snd.comp (k.comp measurePreserving_swap)
theorem at_shift (M:Mask) (u:SU2) (z:Pin.Seed) (c:Track) (t:ℝ):
    Pin.atParam (shift M u z) c t=(if M.side c t then u else 1)*Pin.atParam z c t:=by
  by_cases eq:t=0
  · subst t;simp [M.base,Pin.at_zero]
  · simp only [Pin.atParam,dite_eq_right eq];rfl
theorem private_field {β:Type*} [MeasurableSpace β] (M:Mask) (B:Pin.Seed→β) (A:Pin.Seed→SU2)
    (mb:Measurable B) (ma:Measurable A) (quiet:∀z h,B (shift M h z)=B z)
    (rotates:∀z,MeasurePreserving (fun h=>A (shift M h z)) H H):
    MeasurePreserving (fun z=>(B z,A z)) Pin.NZLaw ((Pin.NZLaw.map B).prod H):=by
  have test:=mb.prodMk ma;refine ⟨test,?_⟩
  conv_lhs => rw [←(randomized M).map_eq,Measure.map_map test (shift_joint M)]
  have q:MeasurePreserving B Pin.NZLaw (Pin.NZLaw.map B):=⟨mb,rfl⟩
  have k:=q.skew_product (g:=fun z h=>A (shift M h z)) (ma.comp (shift_joint M)) (Eventually.of_forall (fun z=>(rotates z).map_eq))
  convert k.map_eq using 1
  exact congrArg (fun f:Pin.Seed×SU2→β×SU2=>Measure.map f (Pin.NZLaw.prod H)) (funext (fun z=>Prod.ext (quiet z.1 z.2) rfl))
structure Piece where
  c:Track
  s:ℝ
  t:ℝ
def hol (e:Piece) (z:Pin.Seed):SU2:=rel z e.c e.s e.t
def word (w:List Piece) (z:Pin.Seed):SU2:=(w.map (fun e=>hol e z)).prod
theorem hol_meas (e:Piece):Measurable (hol e):=(Pin.endpoint_meas _ _).inv.mul (Pin.endpoint_meas _ _)
theorem word_meas (w:List Piece):Measurable (word w):=by
  induction w with
  | nil=>exact measurable_const
  | cons a w ih=>exact (hol_meas a).mul ih
def Silent (M:Mask) (w:List Piece):Prop:=∀e∈w,M.side e.c e.s=M.side e.c e.t
theorem kept (M:Mask) (w:List Piece) (hw:Silent M w) (z:Pin.Seed) (h:SU2):word w (shift M h z)=word w z:=by
  induction w with
  | nil=>rfl
  | cons e w ih=>
    have m:=hw e (List.mem_cons_self ..)
    have q:hol e (shift M h z)=hol e z:=by simp only [hol,rel,at_shift,m];group
    change hol e _*word w _=hol e _*word w _;rw [q,ih (fun d hd=>hw d (List.mem_cons_of_mem _ hd))]
#print axioms randomized
#print axioms private_field
#print axioms kept
end LQG.Kinematics.Graph.Curved.Atlas.Cut
