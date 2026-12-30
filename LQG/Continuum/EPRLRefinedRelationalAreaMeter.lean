import Init.Grind

namespace LQG.Continuum.EPRLRefinedRelationalAreaMeter

/-! Four invariant, signed squared-distance differences extracted from actual
interior spin area squares at the fixed d=1/4 flat cut. Exact rational check
of the full polynomial identity, not just evaluation at the centroid. -/

def points : List (List Rat) :=
 [[0,0,0,0],[0,0,1,0],[0,0,0,1/4],[1/256,1,1/4,1/12],
  [1/256,-1,1/3,1/20],[-1/256,-1,2/3,1/8],[-1/256,1,3/4,1/14]]
def edges : List (Nat × Nat) :=
 [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4)]
def quad : List (Nat × Nat) :=
 [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]
def ix := List.range 4
def pt (i j : Nat) : Rat := (points.getD i []).getD j 0
def sg (i : Nat) : Rat := if i=0 then -1 else 1

def features (ed : Nat × Nat) : List Rat := Id.run do
 let e := fun j => pt ed.2 j-pt ed.1 j
 let v := (ix.map (fun j => sg j*(e j)^2)).sum
 let G := fun i j => (if i=j then v*sg i else 0)-sg i*e i*sg j*e j
 let GP := fun i => (ix.map (fun j=> G i j*pt ed.1 j)).sum
 return quad.map (fun p => G p.1 p.2*(if p.1=p.2 then 1 else 2)) ++
   ix.map (fun i=> -2*GP i) ++ [(ix.map (fun i=>pt ed.1 i*GP i)).sum]

def desired (i : Nat) : List Rat :=
  List.replicate 10 0 ++ ix.map (fun j => -2*sg j*pt (i+1) j) ++
    [(ix.map (fun j => sg j*(pt (i+1) j)^2)).sum]

def weights : List (Rat × List Int) := [
 (1263183670999469803,[361942687861358592,121742874047938560,831369539851517952,-1677016402196889600,620004402601132032,-1085873672591769600,103480211203031040,-690459448351260672,971564304988569600,-1465464951602675712,2457586083830169600,704550457501286400,-666260314030080000]),
 (44211428484981443105,[10602652611712417792,-23713291901016391680,109176598471485652992,-138491308169573990400,81419836148226588672,-89673580548843110400,36589426529108705280,-90672090255979610112,80233688467486310400,-192446885441262845952,202952285525124710400,92522541077530214400,-55021085274193920000]),
 (26526857090988865863,[16880416056951457562,22631828822032961550,-54522596865670051572,46948729400640559800,-56846798599408160004,30399457722063124800,-33515621163518213790,56072064688162123860,-27199322314603399800,47549991664455726276,-68801082611579824800,7747339112460361440,18652217803479540000]),
 (221057142424907215525,[113006307200639960492,60031235061827732420,-164639981653210241808,158876837513019299100,-122782359199004248128,-84139307729709117900,-177638134592560239220,136734900017072912688,131131380014214612900,290212849015828222848,-479765559684356822100,-139525408180686645600,273896649886832028000])]
def offsets : List Rat := [-4283711240448000/1263183670999469803,97368426461600256/8842285696996288621,3994821561975108403885099/5215392318945138939592704,13973692602661230163936117/18626401139089781927116800]

def verifyMeter (i : Nat) : Bool := Id.run do
 let fs := edges.map features
 let (den,ns) := weights.getD i (1,[])
 let target := desired i
 let off := offsets.getD i 0
 return (List.range 15).all (fun j =>
  let corr := (ns.zip fs).map (fun x =>
    ((x.1:Rat)/den)*x.2.getD j 0)
  decide (corr.sum+(if j=14 then off else 0)=target.getD j 0))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem allFourPolynomialMeters :
    verifyMeter 0 ∧ verifyMeter 1 ∧ verifyMeter 2 ∧ verifyMeter 3 := by decide +kernel

/-- At the checked centroid the meter readings are physical signed squared
distance differences relative to A, computed without a timelike restriction
on some fictitious fourteenth area. -/
def atCentroid (i : Nat) : Rat := Id.run do
 let c : List Rat := [0,0,1/3,1/12]
 let p := desired i
 return p.getD 14 0 + (ix.map (fun j => p.getD (10+j) 0 * c.getD j 0)).sum

theorem actualReadings :
    (List.range 4).map atCentroid=[1/3,1/48,524279/589824,13020959/14745600] := by
  decide +kernel

end LQG.Continuum.EPRLRefinedRelationalAreaMeter
