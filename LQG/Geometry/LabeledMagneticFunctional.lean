import LQG.Geometry.CutSingletPolynomial
/-! Construct the actual bra-times-singlet-projector functional on arbitrary
labeled ket waves. It is not an assumed linear functional specified only
on a handpicked coherent packet. Filling every bra/ket magnetic word,
with its explicit integer projector entry, implements its definition. -/
namespace LQG.Geometry.LabeledMagneticFunctional
open Lean.Grind
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.CollectivePairShift
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.ProjectedLocalReadout
open LQG.Geometry.SubsetFluxCasimir LQG.Geometry.GeneralSpinorGaussNorm
variable {A R:Type} [DecidableEq A] [CommRing R]

def waveOn : List A→(A→Spinor R)→Wf A R
  | [],_,_ => 1
  | p::t,z,s=>z p (s p)*waveOn t z s
def fill : List A→List Bool→Config A
  | [],_ => fun _=>false
  | _::_,[] => fun _=>false
  | p::t,b::v=>fun x=>if x=p then b else fill t v x
def restrictWave (g:List A) (f:Wf A R) (l:List Bool) : R :=
  if l.length=g.length then f (fill g l) else 0
def fullRead (n:Nat) (g:List A) (u:A→Spinor R) (f:Wf A R) :=
  read n [] [] (g.map u) (restrictWave g f)

theorem wave_congr (v:List A) (z:A→Spinor R) (s t:Config A) (he:∀k∈v,s k=t k) :
    waveOn v z s=waveOn v z t := by
  induction v with
  | nil => rfl
  | cons h v ih => simp only [waveOn,he h (.head _),ih (fun k hk=>he k (.tail _ hk))]

theorem wave_fill (g:List A) (hn:g.Nodup) (l:List Bool) (h:g.length=l.length) (z:A→Spinor R) :
    waveOn g z (fill g l)=prodWave (g.map z) l := by
  induction g generalizing l with
  | nil => cases l <;> simp_all [waveOn,prodWave]
  | cons p t ih =>
    cases l with
    | nil => simp at h
    | cons a b =>
      have hd:=List.nodup_cons.mp hn
      have hc:waveOn t z (fill (p::t) (a::b))=waveOn t z (fill t b) :=
        wave_congr _ _ _ _ (fun k hk=>by simp [fill,show k≠p from fun e=>hd.1 (e ▸ hk)])
      simp only [waveOn,List.map_cons,prodWave,hc]
      simp [fill,ih hd.2 b (by simpa using h)]

theorem prod_mismatch (z:List (Spinor R)) (v:List Bool) (h:z.length≠v.length) : prodWave z v=0 := by
  induction z generalizing v with
  | nil => cases v <;> simp_all [prodWave]
  | cons p t ih =>
    cases v with
    | nil => rfl
    | cons a b => simp only [prodWave,ih _ (by simpa using h)];grind

theorem read_pure (n:Nat) (g:List A) (hn:g.Nodup) (u v:A→Spinor R) :
    fullRead n g u (waveOn g v)=raw n (g.map (fun p=>(u p,v p))) := by
  have he:restrictWave g (waveOn g v)=prodWave (g.map v) := by
    funext l
    by_cases hl:g.length=l.length
    · simp [restrictWave,hl.symm,wave_fill g hn l hl v]
    · rw [prod_mismatch _ _ (by simpa using hl)];simp [restrictWave,Ne.symm hl]
  unfold fullRead;rw [he]
  have h:=read_product n ([]:List (Site R)) [] (g.map (fun p=>(u p,v p)))
  simpa only [raw,sites,List.map_map,Function.comp_def,List.append_nil] using h

theorem full_linear (n:Nat) (g:List A) (u:A→Spinor R) (a b:R) (f h:Wf A R) :
    fullRead n g u (fun s=>a*f s+b*h s)=a*fullRead n g u f+b*fullRead n g u h := by
  have he:restrictWave g (fun s=>a*f s+b*h s)=fun l=>a*restrictWave g f l+b*restrictWave g h l := by
    funext l;unfold restrictWave;split <;> grind
  unfold fullRead;rw [he,read_linear]

theorem wave_perm {a b:List A} (hp:a.Perm b) (v:A→Spinor R) (s:Config A) :
    waveOn a v s=waveOn b v s := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [waveOn,ih]
  | swap _ _ _ => simp [waveOn];grind
  | trans _ _ i1 i2 => exact i1.trans i2

#print axioms read_pure
#print axioms full_linear
end LQG.Geometry.LabeledMagneticFunctional
