import Collatz.Community.Ledger.Row314NearOwnNoPrefix
import Collatz.Community.Ledger.Row314SixBoundaryNumeric
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace CollatzConjecture.Row314NearOwnForward
open ThreeHeightSixGateCertificates (Form value)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

/-- A complete natural-parameter move ray, not merely its congruence hull. -/
private structure Move where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

private def Hits (r : Move) (source target : ℕ) : Prop :=
  ∃ t : ℕ, source = r.a + r.b*t ∧ target = r.c + r.d*t

private def leftPeriod (l r : Move) : ℕ := r.b / Nat.gcd r.b l.d
private def rightPeriod (l r : Move) : ℕ := l.d / Nat.gcd l.d r.b

private def join (l r : Move) (s : ℕ × ℕ) : Move :=
  ⟨l.a+l.b*s.1, l.b*leftPeriod l r,
    r.c+r.d*s.2, r.d*rightPeriod l r⟩

private def seedOK (l r : Move) (s : ℕ × ℕ) : Bool :=
  decide (0 < l.d ∧ 0 < r.b ∧
    l.c+l.d*s.1 = r.a+r.b*s.2 ∧
    l.d*leftPeriod l r = r.b*rightPeriod l r ∧
    (s.1 < leftPeriod l r ∨ s.2 < rightPeriod l r))

private theorem join_complete {l r : Move} {s : ℕ × ℕ}
    (ok : seedOK l r s = true) {x y z : ℕ}
    (first : Hits l x y) (second : Hits r y z) : Hits (join l r s) x z := by
  obtain ⟨pd, pb, seed, balance, minimal⟩ := of_decide_eq_true ok
  obtain ⟨u, hx, hy⟩ := first
  obtain ⟨v, hy', hz⟩ := second
  have meet : l.c+l.d*u = r.a+r.b*v := hy.symm.trans hy'
  have params : ∃ k, u = s.1+leftPeriod l r*k ∧
      v = s.2+rightPeriod l r*k := by
    rcases minimal with small | small
    · have same : Nat.ModEq r.b (l.c+l.d*u) (l.c+l.d*s.1) := by
        unfold Nat.ModEq
        rw [meet, seed]
        simp [Nat.add_mod, Nat.mul_mod]
      have cancel := (same.add_left_cancel' l.c).cancel_left_div_gcd pb
      have rem : u % leftPeriod l r = s.1 := by
        simpa only [Nat.mod_eq_of_lt small] using
          (show u % leftPeriod l r = s.1 % leftPeriod l r from cancel)
      let k := u / leftPeriod l r
      have hu : u = s.1+leftPeriod l r*k := by
        calc
          u = u % leftPeriod l r + leftPeriod l r*k := (Nat.mod_add_div _ _).symm
          _ = _ := by rw [rem]
      have scale := congrArg (fun n : ℕ => n*k) balance
      have hv : r.b*v = r.b*(s.2+rightPeriod l r*k) := by
        rw [hu] at meet
        nlinarith only [meet, seed, scale]
      exact ⟨k, hu, Nat.eq_of_mul_eq_mul_left pb hv⟩
    · have same : Nat.ModEq l.d (r.a+r.b*v) (r.a+r.b*s.2) := by
        unfold Nat.ModEq
        rw [← meet, ← seed]
        simp [Nat.add_mod, Nat.mul_mod]
      have cancel := (same.add_left_cancel' r.a).cancel_left_div_gcd pd
      have rem : v % rightPeriod l r = s.2 := by
        simpa only [Nat.mod_eq_of_lt small] using
          (show v % rightPeriod l r = s.2 % rightPeriod l r from cancel)
      let k := v / rightPeriod l r
      have hv : v = s.2+rightPeriod l r*k := by
        calc
          v = v % rightPeriod l r + rightPeriod l r*k := (Nat.mod_add_div _ _).symm
          _ = _ := by rw [rem]
      have scale := congrArg (fun n : ℕ => n*k) balance
      have hu : l.d*u = l.d*(s.1+leftPeriod l r*k) := by
        rw [hv] at meet
        nlinarith only [meet, seed, scale]
      exact ⟨k, Nat.eq_of_mul_eq_mul_left pd hu, hv⟩
  obtain ⟨k, hu, hv⟩ := params
  refine ⟨k, ?_, ?_⟩
  · rw [hx, hu]
    simp only [join]
    ring
  · rw [hz, hv]
    simp only [join]
    ring

private def apart (l r : Move) : Bool :=
  decide (l.c % Nat.gcd l.d r.b ≠ r.a % Nat.gcd l.d r.b)

private theorem apart_sound {l r : Move} (ok : apart l r = true)
    {x y z : ℕ} (first : Hits l x y) (second : Hits r y z) : False := by
  obtain ⟨u, _, hy⟩ := first
  obtain ⟨v, hy', _⟩ := second
  have eq := congrArg (fun n => n % Nat.gcd l.d r.b) (hy.symm.trans hy')
  have dl : l.d % Nat.gcd l.d r.b = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have dr : r.b % Nat.gcd l.d r.b = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have neq : l.c % Nat.gcd l.d r.b ≠ r.a % Nat.gcd l.d r.b :=
    of_decide_eq_true ok
  apply neq
  simpa only [Nat.add_mod, Nat.mul_mod, dl, dr, zero_mul,
    Nat.zero_mod, Nat.add_zero, Nat.mod_mod] using eq


/-- A strict product lower bound before imposing the shared middle endpoint. -/
private def large (l r : Move) : Bool := decide (
  21*l.a*r.a < 10*l.c*r.c ∧
  21*l.b*r.a < 10*l.d*r.c ∧
  21*l.a*r.b < 10*l.c*r.d ∧
  21*l.b*r.b < 10*l.d*r.d)

private theorem large_sound {l r : Move} (ok : large l r=true)
    {x y z : ℕ} (first : Hits l x y) (second : Hits r y z)
    (bound : 10*z≤21*x) : False := by
  obtain ⟨h0,h1,h2,h3⟩ := of_decide_eq_true ok
  obtain ⟨u,hx,hy⟩ := first
  obtain ⟨v,hy',hz⟩ := second
  rw [hx,hz] at bound
  have meet : l.c+l.d*u=r.a+r.b*v := hy.symm.trans hy'
  have s1 := Nat.add_lt_add_of_lt_of_le h0 (Nat.mul_le_mul_right u h1.le)
  have s2 := Nat.add_lt_add_of_lt_of_le s1 (Nat.mul_le_mul_right v h2.le)
  have s3 := Nat.add_lt_add_of_lt_of_le s2 (Nat.mul_le_mul_right (u*v) h3.le)
  have strict : 21*(l.a+l.b*u)*(r.a+r.b*v) < 10*(l.c+l.d*u)*(r.c+r.d*v) := by
    calc
      _ = 21*l.a*r.a+(21*l.b*r.a)*u+(21*l.a*r.b)*v+(21*l.b*r.b)*(u*v) := by ring
      _ < 10*l.c*r.c+(10*l.d*r.c)*u+(10*l.c*r.d)*v+(10*l.d*r.d)*(u*v) := s3
      _ = _ := by ring
  have weak : 10*(l.c+l.d*u)*(r.c+r.d*v) ≤ 21*(l.a+l.b*u)*(r.a+r.b*v) := by
    rw [meet]
    calc
      _ = (10*(r.c+r.d*v))*(r.a+r.b*v) := by ring
      _ ≤ (21*(l.a+l.b*u))*(r.a+r.b*v) := Nat.mul_le_mul_right _ bound
      _ = _ := by ring
  exact (Nat.not_lt_of_ge weak strict)


private def firstMoves : List Move := [
  ⟨3297682,1259712,296456626,113246208⟩,
  ⟨2457874,1259712,220959154,113246208⟩,
  ⟨716626,419904,16105906,9437184⟩,
  ⟨686098,419904,34694578,21233664⟩,
  ⟨236818,139968,31934386,18874368⟩,
  ⟨812242,419904,73019314,37748736⟩,
  ⟨2087506,1259712,62554546,37748736⟩,
  ⟨517330,419904,44145586,35831808⟩,
  ⟨3705490,1259712,124919218,42467328⟩,
  ⟨3705490,1259712,333117874,113246208⟩,
  ⟨315154,419904,1328050,1769472⟩,
  ⟨315154,419904,14165938,18874368⟩,
  ⟨440722,419904,59430322,56623104⟩,
  ⟨472402,419904,42468274,37748736⟩,
  ⟨472978,419904,4484530,3981312⟩,
  ⟨612946,419904,5811634,3981312⟩,
  ⟨208594,139968,1977778,1327104⟩,
  ⟨457426,419904,4337074,3981312⟩,
  ⟨504082,419904,4779442,3981312⟩,
  ⟨970642,419904,9203122,3981312⟩,
  ⟨830674,419904,7876018,3981312⟩,
  ⟨1733266,1259712,207757234,150994944⟩,
  ⟨1500562,1259712,202347442,169869312⟩,
  ⟨2340370,1259712,199711666,107495424⟩,
  ⟨2449234,1259712,293576626,150994944⟩,
  ⟨676306,419904,60798898,37748736⟩,
  ⟨271954,139968,18336178,9437184⟩,
  ⟨584722,419904,78848434,56623104⟩,
  ⟨460306,419904,41380786,37748736⟩,
  ⟨1488466,1259712,200716210,169869312⟩,
  ⟨275986,139968,18608050,9437184⟩,
  ⟨214354,139968,7226290,4718592⟩,
  ⟨1303570,1259712,39062962,37748736⟩,
  ⟨744274,419904,66909106,37748736⟩,
  ⟨60562,46656,6124978,4718592⟩,
  ⟨232786,139968,31390642,18874368⟩
]

private def middleMoves : List Move := [
  ⟨734811058,272097792,290295730,107495424⟩,
  ⟨734811058,272097792,129020338,47775744⟩
]

private def prefixes : List Move := [
  ⟨3297682,1259712,296456626,113246208⟩,
  ⟨2457874,1259712,220959154,113246208⟩,
  ⟨716626,419904,16105906,9437184⟩,
  ⟨686098,419904,34694578,21233664⟩,
  ⟨236818,139968,31934386,18874368⟩,
  ⟨812242,419904,73019314,37748736⟩,
  ⟨2087506,1259712,62554546,37748736⟩,
  ⟨517330,419904,44145586,35831808⟩,
  ⟨3705490,1259712,124919218,42467328⟩,
  ⟨3705490,1259712,333117874,113246208⟩,
  ⟨315154,419904,1328050,1769472⟩,
  ⟨315154,419904,14165938,18874368⟩,
  ⟨440722,419904,59430322,56623104⟩,
  ⟨472402,419904,42468274,37748736⟩,
  ⟨472978,419904,4484530,3981312⟩,
  ⟨612946,419904,5811634,3981312⟩,
  ⟨208594,139968,1977778,1327104⟩,
  ⟨457426,419904,4337074,3981312⟩,
  ⟨504082,419904,4779442,3981312⟩,
  ⟨970642,419904,9203122,3981312⟩,
  ⟨830674,419904,7876018,3981312⟩,
  ⟨1733266,1259712,207757234,150994944⟩,
  ⟨1500562,1259712,202347442,169869312⟩,
  ⟨2340370,1259712,199711666,107495424⟩,
  ⟨2449234,1259712,293576626,150994944⟩,
  ⟨676306,419904,60798898,37748736⟩,
  ⟨271954,139968,18336178,9437184⟩,
  ⟨584722,419904,78848434,56623104⟩,
  ⟨460306,419904,41380786,37748736⟩,
  ⟨1488466,1259712,200716210,169869312⟩,
  ⟨275986,139968,18608050,9437184⟩,
  ⟨214354,139968,7226290,4718592⟩,
  ⟨1303570,1259712,39062962,37748736⟩,
  ⟨744274,419904,66909106,37748736⟩,
  ⟨60562,46656,6124978,4718592⟩,
  ⟨232786,139968,31390642,18874368⟩,
  ⟨15937814674,24794911296,566038712242,880602513408⟩,
  ⟨15937814674,24794911296,251572761010,391378894848⟩,
  ⟨9802955602,24794911296,87039102898,220150628352⟩,
  ⟨9802955602,24794911296,38684045746,97844723712⟩,
  ⟨3673836946,8264970432,195716976562,440301256704⟩,
  ⟨3673836946,8264970432,86985322930,195689447424⟩,
  ⟨21552385042,24794911296,765442723762,880602513408⟩,
  ⟨21552385042,24794911296,340196766130,391378894848⟩,
  ⟨26820096274,74384733888,317509291954,880602513408⟩,
  ⟨26820096274,74384733888,141115240882,391378894848⟩,
  ⟨10149814738,24794911296,180237635506,440301256704⟩,
  ⟨10149814738,24794911296,80105615794,195689447424⟩,
  ⟨14996503954,24794911296,532607635378,880602513408⟩,
  ⟨14996503954,24794911296,236714504626,391378894848⟩,
  ⟨13531040146,74384733888,640748031922,3522410053632⟩,
  ⟨13531040146,74384733888,284776903090,1565515579392⟩,
  ⟨47672470738,74384733888,2257479208882,3522410053632⟩,
  ⟨47672470738,74384733888,1003324092850,1565515579392⟩,
  ⟨23889014866,24794911296,848429191090,880602513408⟩,
  ⟨23889014866,24794911296,377079640498,391378894848⟩,
  ⟨442710802,8264970432,11792306098,220150628352⟩,
  ⟨442710802,8264970432,5241024946,97844723712⟩,
  ⟨6638007250,8264970432,353627754418,440301256704⟩,
  ⟨6638007250,8264970432,157167890866,195689447424⟩,
  ⟨7986614482,24794911296,283648233394,880602513408⟩,
  ⟨7986614482,24794911296,126065881522,391378894848⟩,
  ⟨2779340626,8264970432,74032156594,220150628352⟩,
  ⟨2779340626,8264970432,32903180722,97844723712⟩,
  ⟨990347986,8264970432,13189746610,110075314176⟩,
  ⟨990347986,8264970432,5862109618,48922361856⟩,
  ⟨6244436242,74384733888,73924661170,880602513408⟩,
  ⟨6244436242,74384733888,32855404978,391378894848⟩,
  ⟨10323244306,24794911296,366634700722,880602513408⟩,
  ⟨10323244306,24794911296,162948755890,391378894848⟩,
  ⟨1817918290,2754990144,72634716082,110075314176⟩,
  ⟨1817918290,2754990144,32282096050,48922361856⟩,
  ⟨1337207122,8264970432,71237275570,440301256704⟩,
  ⟨1337207122,8264970432,31661011378,195689447424⟩
]

private def lastMoves : List Move := [
  ⟨37035442,30233088,13005586,10616832⟩,
  ⟨10161586,10077696,3568402,3538944⟩,
  ⟨10170802,10077696,5357458,5308416⟩,
  ⟨13520818,10077696,4748050,3538944⟩,
  ⟨47113138,30233088,16544530,10616832⟩,
  ⟨57190834,30233088,20083474,10616832⟩,
  ⟨12345778,10077696,6503122,5308416⟩,
  ⟨31445938,30233088,16564114,15925248⟩,
  ⟨47122354,30233088,24821650,15925248⟩,
  ⟨51601330,30233088,27180946,15925248⟩,
  ⟨124168114,90699264,29069074,21233664⟩,
  ⟨165815218,90699264,87342994,47775744⟩,
  ⟨703269298,272097792,82321426,31850496⟩,
  ⟨461404594,272097792,96017554,56623104⟩,
  ⟨495185842,272097792,43473106,23887872⟩,
  ⟨296825266,272097792,156352402,143327232⟩,
  ⟨339375538,272097792,178765714,143327232⟩,
  ⟨387524530,272097792,204128146,143327232⟩,
  ⟨430074802,272097792,226541458,143327232⟩,
  ⟨498379186,272097792,58337938,31850496⟩,
  ⟨520774066,272097792,274317202,143327232⟩,
  ⟨90829234,30233088,35883154,11943936⟩,
  ⟨90829234,30233088,20184274,6718464⟩,
  ⟨91202482,30233088,36030610,11943936⟩,
  ⟨91202482,30233088,20267218,6718464⟩,
  ⟨91575730,30233088,36178066,11943936⟩,
  ⟨91575730,30233088,20350162,6718464⟩,
  ⟨92322226,30233088,36472978,11943936⟩,
  ⟨92322226,30233088,20516050,6718464⟩,
  ⟨92695474,30233088,36620434,11943936⟩,
  ⟨92695474,30233088,20598994,6718464⟩,
  ⟨93068722,30233088,36767890,11943936⟩,
  ⟨93068722,30233088,20681938,6718464⟩,
  ⟨93441970,30233088,36915346,11943936⟩,
  ⟨93441970,30233088,20764882,6718464⟩,
  ⟨93815218,30233088,37062802,11943936⟩,
  ⟨93815218,30233088,20847826,6718464⟩,
  ⟨94188466,30233088,37210258,11943936⟩,
  ⟨94188466,30233088,20930770,6718464⟩,
  ⟨94561714,30233088,37357714,11943936⟩,
  ⟨94561714,30233088,21013714,6718464⟩,
  ⟨94934962,30233088,37505170,11943936⟩,
  ⟨94934962,30233088,21096658,6718464⟩,
  ⟨95308210,30233088,37652626,11943936⟩,
  ⟨95308210,30233088,21179602,6718464⟩,
  ⟨96054706,30233088,37947538,11943936⟩,
  ⟨96054706,30233088,21345490,6718464⟩,
  ⟨96427954,30233088,38094994,11943936⟩,
  ⟨96427954,30233088,21428434,6718464⟩,
  ⟨96801202,30233088,38242450,11943936⟩,
  ⟨96801202,30233088,21511378,6718464⟩,
  ⟨97174450,30233088,38389906,11943936⟩,
  ⟨97174450,30233088,21594322,6718464⟩,
  ⟨97547698,30233088,38537362,11943936⟩,
  ⟨97547698,30233088,21677266,6718464⟩,
  ⟨97920946,30233088,38684818,11943936⟩,
  ⟨97920946,30233088,21760210,6718464⟩,
  ⟨98294194,30233088,38832274,11943936⟩,
  ⟨98294194,30233088,21843154,6718464⟩,
  ⟨98667442,30233088,38979730,11943936⟩,
  ⟨98667442,30233088,21926098,6718464⟩,
  ⟨99040690,30233088,39127186,11943936⟩,
  ⟨99040690,30233088,22009042,6718464⟩,
  ⟨99413938,30233088,39274642,11943936⟩,
  ⟨99413938,30233088,22091986,6718464⟩,
  ⟨99787186,30233088,39422098,11943936⟩,
  ⟨99787186,30233088,22174930,6718464⟩,
  ⟨100906930,30233088,39864466,11943936⟩,
  ⟨100906930,30233088,22423762,6718464⟩,
  ⟨101280178,30233088,40011922,11943936⟩,
  ⟨101280178,30233088,22506706,6718464⟩,
  ⟨101653426,30233088,40159378,11943936⟩,
  ⟨101653426,30233088,22589650,6718464⟩,
  ⟨102026674,30233088,40306834,11943936⟩,
  ⟨102026674,30233088,22672594,6718464⟩,
  ⟨102773170,30233088,40601746,11943936⟩,
  ⟨102773170,30233088,22838482,6718464⟩,
  ⟨103146418,30233088,40749202,11943936⟩,
  ⟨103146418,30233088,22921426,6718464⟩,
  ⟨103519666,30233088,40896658,11943936⟩,
  ⟨103519666,30233088,23004370,6718464⟩,
  ⟨103892914,30233088,41044114,11943936⟩,
  ⟨103892914,30233088,23087314,6718464⟩,
  ⟨104266162,30233088,41191570,11943936⟩,
  ⟨104266162,30233088,23170258,6718464⟩,
  ⟨104639410,30233088,41339026,11943936⟩,
  ⟨104639410,30233088,23253202,6718464⟩,
  ⟨105012658,30233088,41486482,11943936⟩,
  ⟨105012658,30233088,23336146,6718464⟩,
  ⟨105385906,30233088,41633938,11943936⟩,
  ⟨105385906,30233088,23419090,6718464⟩,
  ⟨105759154,30233088,41781394,11943936⟩,
  ⟨105759154,30233088,23502034,6718464⟩,
  ⟨106132402,30233088,41928850,11943936⟩,
  ⟨106132402,30233088,23584978,6718464⟩,
  ⟨106505650,30233088,42076306,11943936⟩,
  ⟨106505650,30233088,23667922,6718464⟩,
  ⟨106878898,30233088,23750866,6718464⟩,
  ⟨107252146,30233088,42371218,11943936⟩,
  ⟨107252146,30233088,23833810,6718464⟩,
  ⟨107625394,30233088,42518674,11943936⟩,
  ⟨107625394,30233088,23916754,6718464⟩,
  ⟨107998642,30233088,42666130,11943936⟩,
  ⟨107998642,30233088,23999698,6718464⟩,
  ⟨108371890,30233088,42813586,11943936⟩,
  ⟨108371890,30233088,24082642,6718464⟩,
  ⟨108745138,30233088,42961042,11943936⟩,
  ⟨108745138,30233088,24165586,6718464⟩,
  ⟨109118386,30233088,43108498,11943936⟩,
  ⟨109118386,30233088,24248530,6718464⟩,
  ⟨109491634,30233088,43255954,11943936⟩,
  ⟨109491634,30233088,24331474,6718464⟩,
  ⟨109864882,30233088,43403410,11943936⟩,
  ⟨109864882,30233088,24414418,6718464⟩,
  ⟨110611378,30233088,43698322,11943936⟩,
  ⟨110611378,30233088,24580306,6718464⟩,
  ⟨110984626,30233088,43845778,11943936⟩,
  ⟨110984626,30233088,24663250,6718464⟩,
  ⟨111357874,30233088,43993234,11943936⟩,
  ⟨111731122,30233088,44140690,11943936⟩,
  ⟨111731122,30233088,24829138,6718464⟩,
  ⟨112104370,30233088,44288146,11943936⟩,
  ⟨112104370,30233088,24912082,6718464⟩,
  ⟨112477618,30233088,44435602,11943936⟩,
  ⟨112477618,30233088,24995026,6718464⟩,
  ⟨112850866,30233088,44583058,11943936⟩,
  ⟨112850866,30233088,25077970,6718464⟩,
  ⟨113224114,30233088,44730514,11943936⟩,
  ⟨113224114,30233088,25160914,6718464⟩,
  ⟨113597362,30233088,44877970,11943936⟩,
  ⟨113597362,30233088,25243858,6718464⟩,
  ⟨113970610,30233088,45025426,11943936⟩,
  ⟨113970610,30233088,25326802,6718464⟩,
  ⟨114343858,30233088,45172882,11943936⟩,
  ⟨114343858,30233088,25409746,6718464⟩,
  ⟨114717106,30233088,45320338,11943936⟩,
  ⟨114717106,30233088,25492690,6718464⟩,
  ⟨115090354,30233088,45467794,11943936⟩,
  ⟨115090354,30233088,25575634,6718464⟩,
  ⟨115463602,30233088,45615250,11943936⟩,
  ⟨115463602,30233088,25658578,6718464⟩,
  ⟨115836850,30233088,45762706,11943936⟩,
  ⟨115836850,30233088,25741522,6718464⟩,
  ⟨116210098,30233088,45910162,11943936⟩,
  ⟨116210098,30233088,25824466,6718464⟩,
  ⟨116583346,30233088,46057618,11943936⟩,
  ⟨116583346,30233088,25907410,6718464⟩,
  ⟨116956594,30233088,46205074,11943936⟩,
  ⟨116956594,30233088,25990354,6718464⟩,
  ⟨117329842,30233088,46352530,11943936⟩,
  ⟨117329842,30233088,26073298,6718464⟩,
  ⟨117703090,30233088,26156242,6718464⟩,
  ⟨118076338,30233088,46647442,11943936⟩,
  ⟨118076338,30233088,26239186,6718464⟩,
  ⟨118449586,30233088,46794898,11943936⟩,
  ⟨118449586,30233088,26322130,6718464⟩,
  ⟨118822834,30233088,46942354,11943936⟩,
  ⟨118822834,30233088,26405074,6718464⟩,
  ⟨119196082,30233088,47089810,11943936⟩,
  ⟨119196082,30233088,26488018,6718464⟩,
  ⟨119569330,30233088,47237266,11943936⟩,
  ⟨119569330,30233088,26570962,6718464⟩,
  ⟨119942578,30233088,47384722,11943936⟩,
  ⟨119942578,30233088,26653906,6718464⟩,
  ⟨120689074,30233088,47679634,11943936⟩,
  ⟨120689074,30233088,26819794,6718464⟩
]

private def rawNear : List Move := [
  ⟨13884422482,24794911296,27395086546,48922361856⟩,
  ⟨1844626391506,6025163444928,1704136773394,5566277615616⟩,
  ⟨324359031826,18075490334784,399540457234,22265110462464⟩,
  ⟨7205027986,8264970432,3554025490,4076863488⟩,
  ⟨3531707794,8264970432,3097042066,7247757312⟩,
  ⟨244699282,2754990144,241405714,2717908992⟩,
  ⟨253517266,306110016,375157522,452984832⟩,
  ⟨151480594,306110016,224162578,452984832⟩,
  ⟨661663954,918330048,979137298,1358954496⟩,
  ⟨355553938,918330048,526152466,1358954496⟩,
  ⟨49443922,918330048,73167634,1358954496⟩,
  ⟨853176798802,6025163444928,1576395050770,11132555231232⟩,
  ⟨590733586,918330048,655630354,1019215872⟩,
  ⟨794806930,918330048,1568218258,1811939328⟩,
  ⟨58845141010,2008387814976,81545105170,2783138807808⟩,
  ⟨3576711662866,18075490334784,4405738311442,22265110462464⟩
]

private def middleSeeds : List (ℕ × ℕ) := [(3161,107), (4956,685), (7074,120), (9552,660), (10740,5958), (12650,5263), (15807,3287), (19019,2636), (19855,686), (21289,2951), (23344,807), (24171,1674), (24583,3408), (26246,1818), (35713,4952), (37842,20998), (38963,673), (51325,7118), (56890,7890)]

private def finalSeeds : List (ℕ × ℕ) := [(4,18815), (7,3839), (34,74239), (48,207487), (74,80255), (117,5), (360,62), (582,10), (603,105), (846,48), (1575,91), (4219,18), (5677,26), (8410,53), (17158,109), (33064,1145)]

private def row (f g : Form) : Move := ⟨f.constant,f.slope,g.constant,g.slope⟩

private def rowOK (modulus residue numerator denominator : ℕ) (pool : List Move)
    (f g : Form) : Bool :=
  decide (g.slope%modulus=0 ∧ g.constant%modulus≠residue) ||
    (decide (numerator*f.constant < denominator*g.constant ∧
      numerator*f.slope ≤ denominator*g.slope) || decide (row f g∈pool))

private theorem row_sound {modulus residue numerator denominator : ℕ}
    {pool : List Move} {f g : Form}
    (ok : rowOK modulus residue numerator denominator pool f g=true)
    (t : ℕ) (phase : value g t%modulus=residue)
    (bound : denominator*value g t≤numerator*value f t) :
    ∃ r∈pool, Hits r (value f t) (value g t) := by
  rcases Bool.or_eq_true_iff.mp ok with wrong | rest
  · obtain ⟨flat,miss⟩ := of_decide_eq_true wrong
    apply False.elim
    apply miss
    change (g.constant+g.slope*t)%modulus=residue at phase
    simpa only [Nat.add_mod,Nat.mul_mod,flat,zero_mul,Nat.zero_mod,
      Nat.add_zero,Nat.mod_mod] using phase
  rcases Bool.or_eq_true_iff.mp rest with outside | member
  · obtain ⟨constant,slope⟩ := of_decide_eq_true outside
    have strict : numerator*value f t < denominator*value g t := by
      change numerator*(f.constant+f.slope*t) < denominator*(g.constant+g.slope*t)
      calc
        _ = numerator*f.constant+(numerator*f.slope)*t := by ring
        _ < denominator*g.constant+(denominator*g.slope)*t :=
          Nat.add_lt_add_of_lt_of_le constant (Nat.mul_le_mul_right t slope)
        _ = _ := by ring
    exact (Nat.not_lt_of_ge bound strict).elim
  · exact ⟨row f g,of_decide_eq_true member,t,rfl,rfl⟩

-- Each instance below uses the exact imported Tree and its actual finite-prefix
-- length, rather than a hull or a converse from row membership to requests.
namespace OwnRows
open private Tree Tree.leaf Tree.node atTree catalogue sub0 sub1 sub2 sub3 sub4 sub5 sub6 sub7 sub8 sub9 sub10 sub11 sub12 sub13 sub14 sub15 sub16 sub17 sub18 sub19 sub20 sub21 sub22 sub23 sub24 sub25 sub26 from Collatz.Community.Ledger.Row314OwnGradeReplay

private noncomputable def Good {a d : ℕ} (tr : Tree a d) : Bool := by
  induction tr with
  | @leaf a d rs cs clock level period cert decreases bases =>
    exact rs.all (fun r =>
      rowOK 4608 946 11160261 81920 firstMoves ⟨a+d*cs.length,d⟩ r.gate.form)
  | @node a d zero one two ih0 ih1 ih2 =>
    exact ih0 && (ih1 && ih2)

private theorem tree_cover {a d : ℕ} (tr : Tree a d) :
    Good tr=true → ∀ t g : ℕ, g∈atTree tr t → g%4608=946 →
    81920*g≤11160261*(a+d*t) → ∃ r∈firstMoves, Hits r (a+d*t) g := by
  induction tr with
  | @leaf a d rs cs clock level period cert decreases bases =>
    intro ok t g hit phase bound
    by_cases small : t<cs.length
    · simp only [atTree,if_pos small,List.not_mem_nil] at hit
    · simp only [atTree,if_neg small] at hit
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
      have checked := List.all_eq_true.mp ok r hr
      have same : value (⟨a+d*cs.length,d⟩ : Form) (t-cs.length)=a+d*t := by
        have sum : cs.length+(t-cs.length)=t := by omega
        change (a+d*cs.length)+d*(t-cs.length)=a+d*t
        calc
          _ = a+d*(cs.length+(t-cs.length)) := by ring
          _ = _ := by rw [sum]
      have actualBound : 81920*value r.gate.form (t-cs.length)≤
          11160261*value (⟨a+d*cs.length,d⟩ : Form) (t-cs.length) := by
        simpa only [same] using bound
      have found := row_sound checked (t-cs.length) phase actualBound
      simpa only [same] using found
  | @node a d zero one two ih0 ih1 ih2 =>
    intro ok t g hit phase bound
    obtain ⟨ok0,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok1,ok2⟩ := Bool.and_eq_true_iff.mp rest
    by_cases z : t%3=0
    · have req : g∈atTree zero (t/3) := by simpa only [atTree,if_pos z] using hit
      have same : a+d*t=a+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [←same] using ih0 ok0 (t/3) g req phase (by simpa only [←same] using bound)
    by_cases o : t%3=1
    · have req : g∈atTree one (t/3) := by simpa only [atTree,if_neg z,if_pos o] using hit
      have same : a+d*t=(a+d)+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)+1) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [←same] using ih1 ok1 (t/3) g req phase (by simpa only [←same] using bound)
    · have req : g∈atTree two (t/3) := by simpa only [atTree,if_neg z,if_neg o] using hit
      have same : a+d*t=(a+2*d)+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)+2) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [←same] using ih2 ok2 (t/3) g req phase (by simpa only [←same] using bound)

private theorem checked0 : Good sub0=true := by decide +kernel
private theorem checked1 : Good sub1=true := by decide +kernel
private theorem checked2 : Good sub2=true := by decide +kernel
private theorem checked3 : Good sub3=true := by decide +kernel
private theorem checked4 : Good sub4=true := by decide +kernel
private theorem checked5 : Good sub5=true := by decide +kernel
private theorem checked6 : Good sub6=true := by decide +kernel
private theorem checked7 : Good sub7=true := by decide +kernel
private theorem checked8 : Good sub8=true := by decide +kernel
private theorem checked9 : Good sub9=true := by decide +kernel
private theorem checked10 : Good sub10=true := by decide +kernel
private theorem checked11 : Good sub11=true := by decide +kernel
private theorem checked12 : Good sub12=true := by decide +kernel
private theorem checked13 : Good sub13=true := by decide +kernel
private theorem checked14 : Good sub14=true := by decide +kernel
private theorem checked15 : Good sub15=true := by decide +kernel
private theorem checked16 : Good sub16=true := by decide +kernel
private theorem checked17 : Good sub17=true := by decide +kernel
private theorem checked18 : Good sub18=true := by decide +kernel
private theorem checked19 : Good sub19=true := by decide +kernel
private theorem checked20 : Good sub20=true := by decide +kernel
private theorem checked21 : Good sub21=true := by decide +kernel
private theorem checked22 : Good sub22=true := by decide +kernel
private theorem checked23 : Good sub23=true := by decide +kernel
private theorem checked24 : Good sub24=true := by decide +kernel
private theorem checked25 : Good sub25=true := by decide +kernel
private theorem checked26 : Good sub26=true := by decide +kernel

private theorem catalogue_good : Good catalogue=true := by
  change (((Good sub0 && (Good sub9 && Good sub18)) && ((Good sub3 && (Good sub12 && Good sub21)) && (Good sub6 && (Good sub15 && Good sub24)))) && (((Good sub1 && (Good sub10 && Good sub19)) && ((Good sub4 && (Good sub13 && Good sub22)) && (Good sub7 && (Good sub16 && Good sub25)))) && ((Good sub2 && (Good sub11 && Good sub20)) && ((Good sub5 && (Good sub14 && Good sub23)) && (Good sub8 && (Good sub17 && Good sub26))))))=true
  simp only [checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,Bool.true_and]


private theorem request_cover {b g : ℕ} (phase : b%576=82)
    (hit : g∈Row314OwnGradeReplay.requests b) (target : g%4608=946)
    (bound : 81920*g≤11160261*b) : ∃ r∈firstMoves, Hits r b g := by
  have same : 82+576*(b/576)=b := by omega
  have found := tree_cover catalogue catalogue_good (b/576) g hit target
    (by simpa only [same] using bound)
  simpa only [same] using found

end OwnRows

namespace SixRows
open private Tree Tree.leaf Tree.node atTree catalogue sub0 sub1 sub2 sub3 sub4 sub5 sub6 sub7 sub8 sub9 sub10 sub11 sub12 sub13 sub14 sub15 sub16 sub17 sub18 sub19 sub20 sub21 sub22 sub23 sub24 sub25 sub26 from Collatz.Community.Ledger.Row314SixGradeReplay

private noncomputable def Good {a d : ℕ} (tr : Tree a d) : Bool := by
  induction tr with
  | @leaf a d gs cs clock reg seeds cert data bases =>
    exact gs.all (fun r =>
      rowOK 576 82 11160261 20971520 lastMoves ⟨a+d*cs.length,d⟩ r.form)
  | @node a d zero one two ih0 ih1 ih2 =>
    exact ih0 && (ih1 && ih2)

private theorem tree_cover {a d : ℕ} (tr : Tree a d) :
    Good tr=true → ∀ t g : ℕ, g∈atTree tr t → g%576=82 →
    20971520*g≤11160261*(a+d*t) → ∃ r∈lastMoves, Hits r (a+d*t) g := by
  induction tr with
  | @leaf a d gs cs clock reg seeds cert data bases =>
    intro ok t g hit phase bound
    by_cases small : t<cs.length
    · simp only [atTree,if_pos small,List.not_mem_nil] at hit
    · simp only [atTree,if_neg small] at hit
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
      have checked := List.all_eq_true.mp ok r hr
      have same : value (⟨a+d*cs.length,d⟩ : Form) (t-cs.length)=a+d*t := by
        have sum : cs.length+(t-cs.length)=t := by omega
        change (a+d*cs.length)+d*(t-cs.length)=a+d*t
        calc
          _ = a+d*(cs.length+(t-cs.length)) := by ring
          _ = _ := by rw [sum]
      have actualBound : 20971520*value r.form (t-cs.length)≤
          11160261*value (⟨a+d*cs.length,d⟩ : Form) (t-cs.length) := by
        simpa only [same] using bound
      have found := row_sound checked (t-cs.length) phase actualBound
      simpa only [same] using found
  | @node a d zero one two ih0 ih1 ih2 =>
    intro ok t g hit phase bound
    obtain ⟨ok0,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok1,ok2⟩ := Bool.and_eq_true_iff.mp rest
    by_cases z : t%3=0
    · have req : g∈atTree zero (t/3) := by simpa only [atTree,if_pos z] using hit
      have same : a+d*t=a+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [←same] using ih0 ok0 (t/3) g req phase (by simpa only [←same] using bound)
    by_cases o : t%3=1
    · have req : g∈atTree one (t/3) := by simpa only [atTree,if_neg z,if_pos o] using hit
      have same : a+d*t=(a+d)+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)+1) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [←same] using ih1 ok1 (t/3) g req phase (by simpa only [←same] using bound)
    · have req : g∈atTree two (t/3) := by simpa only [atTree,if_neg z,if_neg o] using hit
      have same : a+d*t=(a+2*d)+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)+2) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [←same] using ih2 ok2 (t/3) g req phase (by simpa only [←same] using bound)

private theorem checked0 : Good sub0=true := by decide +kernel
private theorem checked1 : Good sub1=true := by decide +kernel
private theorem checked2 : Good sub2=true := by decide +kernel
private theorem checked3 : Good sub3=true := by decide +kernel
private theorem checked4 : Good sub4=true := by decide +kernel
private theorem checked5 : Good sub5=true := by decide +kernel
private theorem checked6 : Good sub6=true := by decide +kernel
private theorem checked7 : Good sub7=true := by decide +kernel
private theorem checked8 : Good sub8=true := by decide +kernel
private theorem checked9 : Good sub9=true := by decide +kernel
private theorem checked10 : Good sub10=true := by decide +kernel
private theorem checked11 : Good sub11=true := by decide +kernel
private theorem checked12 : Good sub12=true := by decide +kernel
private theorem checked13 : Good sub13=true := by decide +kernel
private theorem checked14 : Good sub14=true := by decide +kernel
private theorem checked15 : Good sub15=true := by decide +kernel
private theorem checked16 : Good sub16=true := by decide +kernel
private theorem checked17 : Good sub17=true := by decide +kernel
private theorem checked18 : Good sub18=true := by decide +kernel
private theorem checked19 : Good sub19=true := by decide +kernel
private theorem checked20 : Good sub20=true := by decide +kernel
private theorem checked21 : Good sub21=true := by decide +kernel
private theorem checked22 : Good sub22=true := by decide +kernel
private theorem checked23 : Good sub23=true := by decide +kernel
private theorem checked24 : Good sub24=true := by decide +kernel
private theorem checked25 : Good sub25=true := by decide +kernel
private theorem checked26 : Good sub26=true := by decide +kernel

private theorem catalogue_good : Good catalogue=true := by
  change (((Good sub0 && (Good sub9 && Good sub18)) && ((Good sub3 && (Good sub12 && Good sub21)) && (Good sub6 && (Good sub15 && Good sub24)))) && (((Good sub1 && (Good sub10 && Good sub19)) && ((Good sub4 && (Good sub13 && Good sub22)) && (Good sub7 && (Good sub16 && Good sub25)))) && ((Good sub2 && (Good sub11 && Good sub20)) && ((Good sub5 && (Good sub14 && Good sub23)) && (Good sub8 && (Good sub17 && Good sub26))))))=true
  simp only [checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,Bool.true_and]


private theorem request_cover {b g : ℕ} (phase : b%4608=946)
    (hit : g∈Row314SixGradeReplay.requests b) (target : g%576=82)
    (bound : 20971520*g≤11160261*b) : ∃ r∈lastMoves, Hits r b g := by
  have same : 946+4608*(b/4608)=b := by omega
  have found := tree_cover catalogue catalogue_good (b/4608) g hit target
    (by simpa only [same] using bound)
  simpa only [same] using found

end SixRows


private def joinedOK (seeds : List (ℕ × ℕ)) (next : List Move) (l r : Move) : Bool :=
  apart l r || seeds.any (fun s => seedOK l r s && decide (join l r s∈next))

private theorem joined_sound {seeds : List (ℕ × ℕ)} {next : List Move}
    {l r : Move} (ok : joinedOK seeds next l r=true)
    {x y z : ℕ} (first : Hits l x y) (second : Hits r y z) :
    ∃ q∈next, Hits q x z := by
  rcases Bool.or_eq_true_iff.mp ok with miss | joined
  · exact (apart_sound miss first second).elim
  obtain ⟨s,_,checked⟩ := List.any_eq_true.mp joined
  obtain ⟨seed,member⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨join l r s,of_decide_eq_true member,join_complete seed first second⟩

private def finalOK (l r : Move) : Bool :=
  large l r || joinedOK finalSeeds rawNear l r

private theorem final_sound {l r : Move} (ok : finalOK l r=true)
    {x y z : ℕ} (first : Hits l x y) (second : Hits r y z)
    (bound : 10*z≤21*x) : ∃ q∈rawNear, Hits q x z := by
  rcases Bool.or_eq_true_iff.mp ok with outside | joined
  · exact (large_sound outside first second bound).elim
  · exact joined_sound joined first second

private theorem first_in_prefix : firstMoves.all (fun r => decide (r∈prefixes))=true := by
  decide +kernel
private theorem middle_checked :
    firstMoves.all (fun l => middleMoves.all (joinedOK middleSeeds prefixes l))=true := by
  decide +kernel
private theorem final_checked : prefixes.all (fun l => lastMoves.all (finalOK l))=true := by
  decide +kernel
private theorem prefix_lower_checked : prefixes.all (fun r => decide (
    2097152*r.a≤531441*r.c ∧ 2097152*r.b≤531441*r.d))=true := by
  decide +kernel
private theorem near_eq : rawNear.map (fun r => (r.a,r.b,r.c,r.d))=
    Row314NearOwnNoPrefix.nearOwn := by rfl

private theorem prefix_lower {r : Move} (mem : r∈prefixes)
    {b g : ℕ} (hit : Hits r b g) : 2097152*b≤531441*g := by
  obtain ⟨a,d⟩ := of_decide_eq_true (List.all_eq_true.mp prefix_lower_checked r mem)
  obtain ⟨t,rfl,rfl⟩ := hit
  calc
    _ = 2097152*r.a+(2097152*r.b)*t := by ring
    _ ≤ 531441*r.c+(531441*r.d)*t := Nat.add_le_add a (Nat.mul_le_mul_right t d)
    _ = _ := by ring

private theorem finish {b g d : ℕ} (prior : ∃ r∈prefixes, Hits r b g)
    (six : g%4608=946) (last : d∈Row314SixGradeReplay.requests g)
    (own : d%576=82) (bound : 10*d≤21*b) : ∃ r∈rawNear, Hits r b d := by
  obtain ⟨l,hl,first⟩ := prior
  have lower := prefix_lower hl first
  have a := Nat.mul_le_mul_left 2097152 bound
  have z := Nat.mul_le_mul_left 21 lower
  have cut : 20971520*d≤11160261*g := by omega
  obtain ⟨r,hr,second⟩ := SixRows.request_cover six last own cut
  exact final_sound (List.all_eq_true.mp (List.all_eq_true.mp final_checked l hl) r hr)
    first second bound

private theorem middle_cover {b g : ℕ} (six : b%4608=946)
    (hit : g∈Row314SixGradeReplay.requests b) (next : g%4608=946) :
    ∃ r∈middleMoves, Hits r b g := by
  rcases Row314SixBoundaryNumeric.internal_six six hit next with
    ⟨t,hb,hg⟩ | ⟨t,hb,hg⟩
  · exact ⟨⟨734811058,272097792,290295730,107495424⟩,
      by simp [middleMoves],t,hb,hg⟩
  · exact ⟨⟨734811058,272097792,129020338,47775744⟩,
      by simp [middleMoves],t,hb,hg⟩

/-- A genuine Own request entering Six, followed by its complete finite boundary,
has one of the existing sixteen natural-parameter near-Own forms at cutoff 21/10.
All candidate checks are closed; no numerical oracle or row-to-request converse is used. -/
theorem own_six_return_near {b g d : ℕ} (one : b%576=82)
    (first : g∈Row314OwnGradeReplay.requests b) (six : g%4608=946)
    (last : Row314SixGradeReplay.Boundary g d) (own : d%576=82)
    (bound : 10*d≤21*b) :
    ∃ p∈Row314NearOwnNoPrefix.nearOwn, ∃ t : ℕ,
      b=p.1+p.2.1*t ∧ d=p.2.2.1+p.2.2.2*t := by
  have sixLower := (Row314SixBoundaryNumeric.boundary_lower six last).1 own
  have a := Nat.mul_le_mul_left 10 sixLower
  have z := Nat.mul_le_mul_left 531441 bound
  have cut : 81920*g≤11160261*b := by omega
  obtain ⟨l,hl,firstHit⟩ := OwnRows.request_cover one first six cut
  have covered : ∃ r∈rawNear, Hits r b d := by
    cases last with
    | direct ending nonSix =>
      have member : l∈prefixes := of_decide_eq_true (List.all_eq_true.mp first_in_prefix l hl)
      exact finish ⟨l,member,firstHit⟩ six ending own bound
    | @viaSix g h d edge next rest =>
      obtain ⟨r,hr,secondHit⟩ := middle_cover six edge next
      have prior := joined_sound
        (List.all_eq_true.mp (List.all_eq_true.mp middle_checked l hl) r hr)
        firstHit secondHit
      cases rest with
      | direct ending nonSix => exact finish prior next ending own bound
      | @viaSix _ k _ ending more tail =>
        exact (Row314SixBoundaryNumeric.no_two_six six edge next ending more).elim
  obtain ⟨r,member,t,hb,hd⟩ := covered
  refine ⟨(r.a,r.b,r.c,r.d),?_,t,hb,hd⟩
  rw [←near_eq]
  exact List.mem_map.mpr ⟨r,member,rfl⟩

#print axioms own_six_return_near

end CollatzConjecture.Row314NearOwnForward
