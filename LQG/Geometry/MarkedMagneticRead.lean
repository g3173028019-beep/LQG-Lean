import LQG.Geometry.LabeledMagneticFunctional
/-! Bridge from named-site permutation operators on every magnetic ket to
mixed bra/ket contractions of arbitrary many marked pairs. The globally
fixed singlet functional and the original magnetic environment are the
same on both sides. -/
namespace LQG.Geometry.MarkedMagneticRead
open Lean.Grind
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.CollectivePairShift
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.LabeledMagneticFunctional
open LQG.Geometry.MarkedBondHierarchy LQG.Geometry.SubsetFluxCasimir LQG.Geometry.PacketRelabeling
variable {A R:Type} [DecidableEq A] [CommRing R]

def labels : List (A×A)→List A
  | [] => []
  | p::t=>p.1::p.2::labels t
def polars (u z:A→Spinor R) (v:List A) := v.map (fun k=>(u k,z k))
def markData (u z:A→Spinor R) (M:List (A×A)) :=
  M.map (fun p=>((u p.1,z p.1),(u p.2,z p.2)))
def markedOp : List (A×A)→Wf A R→Wf A R
  | [],f=>f
  | p::t,f=>markedOp t (anti p.1 p.2 f)
def exchangeK (a b:A) (z:A→Spinor R) (k:A) : Spinor R :=
  if k=a then z b else if k=b then z a else z k

theorem member_labels (v:List (A×A)) (p:A×A) (hp:p∈v) : p.1∈labels v ∧ p.2∈labels v := by
  induction v with
  | nil => simp at hp
  | cons h t ih =>
    rcases List.mem_cons.mp hp with rfl|hm
    · simp [labels]
    · have h:=ih hm;simp [labels,h.1,h.2]

theorem wave_agrees (v:List A) (f g:A→Spinor R) (s t:Config A) (h:∀k∈v,f k (s k)=g k (t k)) :
    waveOn v f s=waveOn v g t := by
  induction v with
  | nil => rfl
  | cons p v ih => simp only [waveOn,h p (.head _),ih (fun k hk=>h k (.tail _ hk))]

theorem flipped_wave (v:List A) (a b:A) (rest:List A) (hp:v.Perm (a::b::rest))
    (hd:v.Nodup) (z:A→Spinor R) (s:Config A) :
    waveOn v z (flip a b s)=waveOn v (exchangeK a b z) s := by
  have hn:=hp.nodup_iff.mp hd
  simp only [List.nodup_cons,List.mem_cons,_root_.not_or] at hn
  have he:waveOn rest z (flip a b s)=waveOn rest (exchangeK a b z) s := by
    apply wave_agrees;intro k hk
    have ha:k≠a:=fun e=>hn.1.2 (e ▸ hk)
    have hb:k≠b:=fun e=>hn.2.1 (e ▸ hk)
    simp [LabeledPauliEdges.flip,exchangeK,ha,hb]
  rw [wave_perm hp,wave_perm hp]
  simp only [waveOn,he];simp [LabeledPauliEdges.flip,exchangeK,hn.1.1,Ne.symm hn.1.1];grind

theorem marked_sub (v:List (A×A)) (f h:Wf A R) :
    markedOp v (fun s=>f s-h s)=fun s=>markedOp v f s-markedOp v h s := by
  induction v generalizing f h with
  | nil => rfl
  | cons p t ih =>
    have he:anti p.1 p.2 (fun s=>f s-h s)=fun s=>anti p.1 p.2 f s-anti p.1 p.2 h s := by
      funext s;unfold anti;grind
    simp only [markedOp,he,ih]

theorem full_sub (n:Nat) (g:List A) (u:A→Spinor R) (f h:Wf A R) :
    fullRead n g u (fun s=>f s-h s)=fullRead n g u f-fullRead n g u h := by
  have e:(fun s=>f s-h s)=(fun s=>1*f s+(-1)*h s) := by funext s;grind
  rw [e,full_linear];grind

/-- Fixed named slots occur exactly once, including all unmarked exterior
sites. The equality holds for every magnetic projector index n, not only
when the total number of slots is 2n. -/
theorem full_marked (n:Nat) (g:List A) (hd:g.Nodup) (M:List (A×A)) (r:List A)
    (hp:g.Perm (labels M++r)) (u z:A→Spinor R) :
    fullRead n g u (markedOp M (waveOn g z))=rawAntis n (markData u z M) (sites (polars u z r)) := by
  induction M generalizing r z with
  | nil =>
    have h:g.Perm r:=by simpa [labels] using hp
    simp only [markedOp,markData,List.map_nil,rawAntis,read_pure n g hd]
    exact perm_sites _ [] ((h.map _).map _)
  | cons p M ih =>
    rcases p with ⟨a,b⟩
    have hbase:g.Perm (a::b::(labels M++r)):=hp
    have hn:=hbase.nodup_iff.mp hd
    simp only [List.nodup_cons,List.mem_cons,_root_.not_or] at hn
    have er:g.Perm (labels M++(a::b::r)) :=
      hbase.trans (by simpa [List.append_assoc] using
        (List.perm_append_comm (l₁:=[a,b]) (l₂:=labels M)).append_right r)
    let y:=exchangeK a b z
    have ye:∀j∈labels M++r,y j=z j := by
      intro j hj
      have ha:j≠a:=fun e=>hn.1.2 (e ▸ hj)
      have hb:j≠b:=fun e=>hn.2.1 (e ▸ hj)
      simp [y,exchangeK,ha,hb]
    have r0:polars u y r=polars u z r := by
      unfold polars;apply List.map_congr_left;intro j hj;rw [ye j (List.mem_append_right _ hj)]
    have m0:markData u y M=markData u z M := by
      unfold markData;apply List.map_congr_left;intro j hj
      have hh:=member_labels M j hj
      rw [ye _ (List.mem_append_left _ hh.1),ye _ (List.mem_append_left _ hh.2)]
    have hw:anti a b (waveOn g z)=fun s=>waveOn g z s-waveOn g y s := by
      funext s;unfold anti;rw [flipped_wave g a b _ hbase hd z s]
    have h1:=ih (a::b::r) er z
    have h2:=ih (a::b::r) er y
    have ha:y a=z b:=by simp [y,exchangeK]
    have hb:y b=z a:=by simp [y,exchangeK,Ne.symm hn.1.1]
    simp only [markedOp,hw,marked_sub,full_sub,h1,h2,markData,List.map_cons,rawAntis,
      polars,sites,ha,hb,List.map_map,Function.comp_def] at *
    have r1:r.map (fun k=>tensor (u k) (y k))=r.map (fun k=>tensor (u k) (z k)) := by
      apply List.map_congr_left;intro k hk;rw [ye k (List.mem_append_right _ hk)]
    rw [m0,r1]

#print axioms full_marked
end LQG.Geometry.MarkedMagneticRead
