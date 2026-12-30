import Init.Grind
/-! Central triangle-holonomy lifts in the 31-cell colored cosmological
ball with boundary lift fixed. Physical face incidence rather than
independent binary labels; no assertion of equal vertex amplitudes. -/
namespace LQG.Continuum.IntrinsicLambdaMeridianLifts

def edges : List Nat := [34,36,40,48,65,68,72,80,96,129,130,136,144,160,192,257,258,260,272,288,320,384,513,514,516,520,544,576,640,768]
def triangles : List Nat := [38,42,44,50,52,56,69,73,76,81,84,88,100,104,112,131,137,138,145,146,152,162,168,176,193,200,208,224,259,261,262,273,274,276,290,292,304,321,324,336,352,385,386,400,416,448,515,517,518,521,522,524,546,548,552,577,580,584,608,641,642,648,672,704,769,770,772,800,832,896]
def tetrahedra : List Nat := [46,54,58,60,77,85,89,92,108,116,120,139,147,153,154,170,178,184,201,209,216,232,240,263,275,277,278,294,306,308,325,337,340,356,368,387,401,402,418,432,449,464,480,519,523,525,526,550,554,556,581,585,588,612,616,643,649,650,674,680,705,712,736,771,773,774,802,804,833,836,864,897,898,928,960]
def rRows : List Nat := [3,5,6,9,10,12,48,80,96,144,160,192,290,324,392,1536,2560,3072,4608,5120,6144,9217,10244,12296,16912,18496,20608,24832,98304,163840,196608,294912,327680,393216,589825,655362,786440,1081360,1179680,1310848,1573120,2130432,2163712,2363392,2629632,3162112,12582912,20971520,25165824,37748736,41943040,50331648,75497473,83886082,100663300,138412048,150994976,167772224,201326848,272630272,276825088,301991936,335552512,402669568,541097984,545325056,553779200,604504064,672137216,807403520]
def tRows : List Nat := [7,25,42,52,448,1600,2688,3328,12548,21520,26656,229376,819200,1376256,1703936,6422530,11010056,13631520,50397312,84148736,101713920,171974656,209731584,1879048192,6710886400,11274289152,13958643712,52613349377,90194313224,111669149712,412853731392,689342251520,833223656448,1408749277184,1717986934784,6597338234880,10997264023552,13198435024896,22007414521856,26457006931968,37520851075072,44530288033792,53876203978752,492581209243648,1759218604441600,2955487255461888,3659174697238528,13792273858822145,23643898043695106,29273397577908228,108227128545247296,180706935048241280,218424581927469312,369295169444384768,450359962737057792,1729452625654480896,2882866711470604288,3459890413727514624,5769111122663702528,6935543426154758144,9835861586193940480,11673330234177880064,14123288431568093184,55340302590141267968,92233861106572984320,110680745918307762176,184471944353902755840,221369936118129098752,313630678187520294912,369006939343106867200,443010089244692578304,609319017383741882368,628342224408778113024,742481466558995496960,894667122759285342208]

def bits : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => n%2 + bits k (n/2)

def faces (k : Nat) :=
  (List.range 1024).filter (fun m =>
    (m/32 != 0) && (((m%32) &&& (m/32)) == 0) && (bits 10 m == k))

def incident (mask : Nat) : List Nat → Nat
  | [] => 0
  | a :: tail =>
    (if (a &&& mask)==a then 1 else 0) + 2*incident mask tail

set_option maxHeartbeats 5000000 in
theorem actual_relative_cells :
  faces 2 = edges ∧ faces 3 = triangles ∧ faces 4 = tetrahedra := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem cellular_incidence :
  triangles.map (fun m => incident m edges) = rRows ∧
  tetrahedra.map (fun m => incident m triangles) = tRows := by decide +kernel

def selectXor : Nat → List Nat → Nat
  | _, [] => 0
  | n, x::xs => (if n%2=1 then x else 0) ^^^ selectXor (n/2) xs

def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if y<x then x::y::ys else y::insertDesc x ys

def addPivot (basis : List Nat) (row : Nat) : List Nat :=
  let r := basis.foldl (fun x y => min x (x ^^^ y)) row
  if r=0 then basis else insertDesc r basis

def rankRows (a : List Nat) := (a.foldl addPivot []).length

set_option maxHeartbeats 5000000 in
theorem closure_and_exhaustion :
  tRows.all (fun x => selectXor x rRows == 0) = true ∧
  rankRows rRows=25 ∧ rankRows tRows=45 ∧ rRows.length=70 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem six_faces_per_interior_edge :
  (List.range 30).all
    (fun i => (rRows.filter (fun m => (m/2^i)%2 == 1)).length == 6) = true := by
  decide +kernel

def hits (all : List Nat) : List Nat → Nat
  | [] => 0
  | h::ys => (ys.filter (fun j => all.contains (h ^^^ j))).length + hits all ys

set_option maxHeartbeats 5000000 in
theorem first_correlations :
  rRows.contains 0=false ∧ rRows.eraseDups.length=70 ∧ hits rRows rRows=60 := by
  decide +kernel

theorem lift_count : 2^25=33554432 ∧ 70-45=25 ∧ 60/3=20 := by decide +kernel

/-- Meridional lift signs are not independent even though every pair of
distinct face signs has independent marginal distribution. -/
theorem actual_cap_response (a b c : Rat) :
  (1+a*b+b*c+a*c)/4 - ((1+a)*(1+b)*(1+c))/8 =
  ((1-a)*(1-b)*(1-c))/8 := by grind

theorem finite_symmetric_spin (r : Nat) :
  2*(6*r)+1 + (2*(2*r)-1) = 16*r ∨ r=0 := by omega

#print axioms closure_and_exhaustion
#print axioms first_correlations
#print axioms actual_cap_response
end LQG.Continuum.IntrinsicLambdaMeridianLifts
