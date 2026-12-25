import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Native proof of the Shield exclusion in periodic-anchors/pointwise/GUARD-SUPPORT.
The last-target proof and CheapSix source check follow the original B16 argument. -/
namespace CollatzConjecture.Row314B01OffShield3416
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314FootOne (Ticket)
open Row314TwoFamilyIndependentOne (Used)
open Row314CarrySix (Book Edge)
open Row314ConditionalInterior (Registered)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314FootInterior (Receipt)

def sourceClasses : List (ℕ × ℕ) := [
  (84934656,84262834),
  (14155776,3650482),
  (1358954496,1030064050),
  (56623104,54453682),
  (169869312,92202418)]

def SourceRegion (x : ℕ) : Prop := ∃ p ∈ sourceClasses, x % p.1 = p.2

private def misses (d r : ℕ) (g : Form) : Bool :=
  let m := Nat.gcd d g.slope
  decide (r % m ≠ g.constant % m)


private def clear (g : Form) : Bool := sourceClasses.all (fun p => misses p.1 p.2 g)

private theorem misses_value {d r x : ℕ} {g : Form} (ok : misses d r g = true)
    (addr : x % d = r) (j : ℕ) : x ≠ value g j := by
  intro eqn
  have h : Nat.ModEq d x r := by
    change x % d = r % d
    rw [←addr,Nat.mod_mod]
  rw [eqn] at h
  have zero : Nat.ModEq (Nat.gcd d g.slope) (g.slope*j) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have val : Nat.ModEq (Nat.gcd d g.slope) (value g j) g.constant := by
    change Nat.ModEq _ (g.constant + g.slope*j) g.constant
    simpa only [Nat.add_zero] using zero.add_left g.constant
  exact (of_decide_eq_true ok) ((h.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans val)


private theorem source_apart {x : ℕ} {g : Form} (ok : clear g = true)
    (addr : SourceRegion x) (t : ℕ) : x ≠ value g t := by
  obtain ⟨p,mem,hit⟩ := addr
  exact misses_value (List.all_eq_true.mp ok p mem) hit t

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem own_clear {rs : List Ticket} (book : Used rs) :
    rs.all (fun r => clear r.gate.form) = true := by
  cases book <;> decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem carry_clear {f : Form} {gs : List Gate} (book : Book f gs) :
    gs.all (fun g => clear g.form) = true := by
  cases book <;> decide +kernel


/-- The five sources miss all 19,483 original necessary CheapSix targets. -/
theorem source_excluded {x : ℕ} (addr : SourceRegion x) : ¬CheapSix x := by
  rintro (own | ⟨_,a,carry⟩ | image)
  · obtain ⟨_,rs,book,r,mem,t,eqn⟩ := own
    exact source_apart (List.all_eq_true.mp (own_clear book) r mem) addr t eqn
  · obtain ⟨f,gs,book,g,mem,t,_,eqn⟩ := carry
    exact source_apart (List.all_eq_true.mp (carry_clear book) g mem) addr t eqn
  · cases image with
    | ray0 t _ => exact source_apart (g:=⟨123919282,63700992⟩) (by decide +kernel) addr t rfl
    | ray1 t _ => exact source_apart (g:=⟨146867122,75497472⟩) (by decide +kernel) addr t rfl
    | ray2 t _ => exact source_apart (g:=⟨363106738,339738624⟩) (by decide +kernel) addr t rfl
    | ray3 t _ => exact source_apart (g:=⟨610846642,362797056⟩) (by decide +kernel) addr t rfl
    | ray4 t _ => exact source_apart (g:=⟨1601921458,1207959552⟩) (by decide +kernel) addr t rfl
    | ray5 t _ => exact source_apart (g:=⟨2316852658,1811939328⟩) (by decide +kernel) addr t rfl
    | ray6 t _ => exact source_apart (g:=⟨3604323250,2717908992⟩) (by decide +kernel) addr t rfl
    | ray7 t _ => exact source_apart (g:=⟨3672876466,2717908992⟩) (by decide +kernel) addr t rfl
    | ray8 t _ => exact source_apart (g:=⟨4593941938,3623878656⟩) (by decide +kernel) addr t rfl
    | ray9 t _ => exact source_apart (g:=⟨6107508658,3057647616⟩) (by decide +kernel) addr t rfl
    | ray10 t _ => exact source_apart (g:=⟨6436764082,4831838208⟩) (by decide +kernel) addr t rfl
    | ray11 t _ => exact source_apart (g:=⟨7422300082,5804752896⟩) (by decide +kernel) addr t rfl
    | ray12 t _ => exact source_apart (g:=⟨10042519474,6879707136⟩) (by decide +kernel) addr t rfl
    | ray13 t _ => exact source_apart (g:=⟨14119604146,9663676416⟩) (by decide +kernel) addr t rfl

private def target : Form := ⟨1967698,18874368⟩

private def apart (f : Form) : Bool :=
  let d := Nat.gcd target.slope f.slope
  decide (target.constant % d ≠ f.constant % d)

private theorem miss {f : Form} (ok : apart f = true) (j t : ℕ) :
    value target j ≠ value f t := by
  intro e
  have h := congrArg (fun n => n % Nat.gcd target.slope f.slope) e
  change (target.constant+target.slope*j) % _ = (f.constant+f.slope*t) % _ at h
  have hl := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left target.slope f.slope)
  have hr := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right target.slope f.slope)
  exact (of_decide_eq_true ok) (by simpa [Nat.add_mod,Nat.mul_mod,hl,hr] using h)

private theorem direct {x} (path : Row314RepriceLower.DirectImages x) (j : ℕ) :
    value target j ≠ x := by
  cases path with
    | ray0 t => exact miss (f:=⟨169400530,143327232⟩) (by decide +kernel) j t
    | ray1 t => exact miss (f:=⟨217176274,143327232⟩) (by decide +kernel) j t
    | ray2 t => exact miss (f:=⟨301156498,254803968⟩) (by decide +kernel) j t
    | ray3 t => exact miss (f:=⟨386091154,254803968⟩) (by decide +kernel) j t
    | ray4 t => exact miss (f:=⟨5086988434,4831838208⟩) (by decide +kernel) j t
    | ray5 t => exact miss (f:=⟨5144340754,2579890176⟩) (by decide +kernel) j t
    | ray6 t => exact miss (f:=⟨23149533394,11609505792⟩) (by decide +kernel) j t
    | ray7 t => exact miss (f:=⟨41154726034,20639121408⟩) (by decide +kernel) j t
    | ray8 t => exact miss (f:=⟨94931992018,77309411328⟩) (by decide +kernel) j t
    | ray9 t => exact miss (f:=⟨136744552594,77309411328⟩) (by decide +kernel) j t
    | ray10 t => exact miss (f:=⟨154156157074,77309411328⟩) (by decide +kernel) j t
    | ray11 t => exact miss (f:=⟨161728380370,154618822656⟩) (by decide +kernel) j t
    | ray12 t => exact miss (f:=⟨173067324562,97844723712⟩) (by decide +kernel) j t
    | ray13 t => exact miss (f:=⟨200822465746,173946175488⟩) (by decide +kernel) j t
    | ray14 t => exact miss (f:=⟨280554874066,173946175488⟩) (by decide +kernel) j t
    | ray15 t => exact miss (f:=⟨357017716882,309237645312⟩) (by decide +kernel) j t
    | ray16 t => exact miss (f:=⟨498764220562,309237645312⟩) (by decide +kernel) j t
    | ray17 t => exact miss (f:=⟨1112012375698,660451885056⟩) (by decide +kernel) j t
    | ray18 t => exact miss (f:=⟨1387729143442,1174136684544⟩) (by decide +kernel) j t
    | ray19 t => exact miss (f:=⟨1451960903314,1391569403904⟩) (by decide +kernel) j t
    | ray20 t => exact miss (f:=⟨1471344879250,1391569403904⟩) (by decide +kernel) j t
    | ray21 t => exact miss (f:=⟨1625963701906,1391569403904⟩) (by decide +kernel) j t
    | ray22 t => exact miss (f:=⟨1761198548626,1391569403904⟩) (by decide +kernel) j t
    | ray23 t => exact miss (f:=⟨1779108038290,1174136684544⟩) (by decide +kernel) j t
    | ray24 t => exact miss (f:=⟨1779342873490,1391569403904⟩) (by decide +kernel) j t
    | ray25 t => exact miss (f:=⟨2089820169874,1391569403904⟩) (by decide +kernel) j t
    | ray26 t => exact miss (f:=⟨2225055016594,1391569403904⟩) (by decide +kernel) j t
    | ray27 t => exact miss (f:=⟨2379673839250,1391569403904⟩) (by decide +kernel) j t
    | ray28 t => exact miss (f:=⟨2399057815186,1391569403904⟩) (by decide +kernel) j t
    | ray29 t => exact miss (f:=⟨5004055690642,2972033482752⟩) (by decide +kernel) j t
    | ray30 t => exact miss (f:=⟨6005282197906,4696546738176⟩) (by decide +kernel) j t
    | ray31 t => exact miss (f:=⟨6244781145490,5283615080448⟩) (by decide +kernel) j t
    | ray32 t => exact miss (f:=⟨6728384849554,4174708211712⟩) (by decide +kernel) j t
    | ray33 t => exact miss (f:=⟨7346860140178,4174708211712⟩) (by decide +kernel) j t
    | ray34 t => exact miss (f:=⟨7482094986898,4174708211712⟩) (by decide +kernel) j t
    | ray35 t => exact miss (f:=⟨8005986172306,5283615080448⟩) (by decide +kernel) j t
    | ray36 t => exact miss (f:=⟨8100570277522,4174708211712⟩) (by decide +kernel) j t
    | ray37 t => exact miss (f:=⟨8896099005586,5283615080448⟩) (by decide +kernel) j t
    | ray38 t => exact miss (f:=⟨11101833147538,9393093476352⟩) (by decide +kernel) j t
    | ray39 t => exact miss (f:=⟨14232864306322,9393093476352⟩) (by decide +kernel) j t
    | ray40 t => exact miss (f:=⟨27023769890578,21134460321792⟩) (by decide +kernel) j t
    | ray41 t => exact miss (f:=⟨189640977565330,95105071448064⟩) (by decide +kernel) j t
    | ray42 t => exact miss (f:=⟨853384399043986,427972821516288⟩) (by decide +kernel) j t
    | ray43 t => exact miss (f:=⟨1517127820522642,760840571584512⟩) (by decide +kernel) j t


set_option maxHeartbeats 50000000 in
private theorem inside {f : Form} {rs : List Receipt} (book : Registered f rs) :
    rs.all (fun r => apart r.gate.form) = true := by
  cases book <;> decide +kernel


private structure Transfer where
  src : Form
  dst : Form
  d : ℕ
  r : ℕ
  g : ℕ
  offset : ℕ
  slope : ℕ
  period : ℕ
  scale : ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ

private def entries : List Transfer := [
  ⟨⟨1526194,1119744⟩,⟨405541387090,297538935552⟩,84934656,84262834,2304,176015373,129140163,8192,14595863040,30247915260,22192497396,1407780⟩,
  ⟨⟨5682610,3359232⟩,⟨18641790802,11019960576⟩,14155776,3650482,2304,8090201,4782969,8192,53992935936,30857630433,18243191952,31245912⟩,
  ⟨⟨2056114,1119744⟩,⟨15176431954,8264970432⟩,1358954496,1030064050,576,26344556,14348907,32768,48806281728,946153699,515334987,1176849⟩,
  ⟨⟨113164210,90699264⟩,⟨41248353106,33059881728⟩,56623104,54453682,2304,17902077,14348907,8192,981275337216,310242028501,248665784112,141966918⟩,
  ⟨⟨143397298,90699264⟩,⟨52268313682,33059881728⟩,56623104,54453682,2304,22685046,14348907,8192,981275337216,393130623205,248665784112,141966918⟩,
  ⟨⟨31114162,30233088⟩,⟨11341110610,11019960576⟩,169869312,92202418,2304,4921503,4782969,8192,485936423424,14078691069,13682393964,23434434⟩,
  ⟨⟨180348850,90699264⟩,⟨65737154386,33059881728⟩,56623104,54453682,2304,28530897,14348907,8192,981275337216,494438905621,248665784112,141966918⟩]

private def valid (e : Transfer) : Bool := decide
  ((e.d,e.r) ∈ sourceClasses ∧ 0<e.g ∧ e.r<e.d ∧
  target.constant+e.g*e.offset=e.dst.constant ∧ e.g*e.slope=e.dst.slope ∧
  e.g*e.period=target.slope ∧ e.src.constant+e.d*e.c0=e.r+e.scale*e.offset ∧
  e.src.slope+e.d*e.c1=e.scale*e.slope ∧ e.scale*e.period=e.d*e.c2)

private theorem transfers : entries.all valid = true := by decide +kernel

private theorem source_at {e : Transfer} (mem : e ∈ entries) {j t : ℕ}
    (contact : value target j = value e.dst t) : SourceRegion (value e.src t) := by
  have h := List.all_eq_true.mp transfers e mem
  unfold valid at h
  obtain ⟨tag,pos,small,intercept,step,period,c0,c1,c2⟩ := of_decide_eq_true h
  have norm : e.offset+e.slope*t=e.period*j := by
    have identity : target.constant + e.g*(e.offset+e.slope*t) =
        target.constant + e.g*(e.period*j) := calc
      _ = (target.constant+e.g*e.offset) + (e.g*e.slope)*t := by ring
      _ = e.dst.constant+e.dst.slope*t := by rw [intercept,step]
      _ = target.constant+target.slope*j := contact.symm
      _ = _ := by rw [←period,Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel identity)
  have balance : e.src.constant+e.src.slope*t+e.d*(e.c1*t+e.c0) =
      e.r+e.d*(e.c2*j) := calc
    _ = (e.src.constant+e.d*e.c0)+(e.src.slope+e.d*e.c1)*t := by ring
    _ = (e.r+e.scale*e.offset)+(e.scale*e.slope)*t := by rw [c0,c1]
    _ = e.r+e.scale*(e.offset+e.slope*t) := by ring
    _ = e.r+e.scale*(e.period*j) := by rw [norm]
    _ = _ := by rw [←Nat.mul_assoc,c2,Nat.mul_assoc]
  have reduced := congrArg (fun k => k % e.d) balance
  refine ⟨(e.d,e.r),tag,?_⟩
  change (e.src.constant+e.src.slope*t)%e.d=e.r
  simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small] using reduced

private def possible (f : Form) (g : Gate) : Bool :=
  apart g.form || entries.any (fun e => decide (e.src=f ∧ e.dst=g.form))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem carry {f : Form} {gs : List Gate} (book : Book f gs) :
    gs.all (possible f) = true := by
  cases book <;> decide +kernel

private theorem no_incoming {b c : ℕ} (lease : CheapSix b) (path : Edge b c)
    (j : ℕ) : value target j ≠ c := by
  obtain ⟨f,gs,book,g,mem,t,rfl,rfl⟩ := path
  intro eq
  have ok := List.all_eq_true.mp (carry book) g mem
  rcases Bool.or_eq_true_iff.mp ok with away | candidates
  · exact miss away j t eq
  obtain ⟨e,member,pair⟩ := List.any_eq_true.mp candidates
  obtain ⟨src,dst⟩ := of_decide_eq_true pair
  have col : value target j = value e.dst t := by rw [dst]; exact eq
  have region := source_at member col
  rw [src] at region
  exact source_excluded region lease

private theorem no_shield (j : ℕ) : ¬Shield (value target j) := by
  intro path
  generalize eq : value target j = c at path
  cases path with
  | seed _ license =>
    rcases license with start | ⟨b,price,edge⟩
    · exact direct start j eq
    · exact no_incoming price edge j eq
  | next _ step =>
    obtain ⟨_,f,rs,book,r,mem,t,_,dest⟩ := step
    exact miss (List.all_eq_true.mp (inside book) r mem) j t (eq.trans dest)

/-- No original Shield on the full B01 binary cylinder, with every natural trit lift. -/
theorem outside (j : ℕ) : ¬Shield (82+576*(3416+32768*j)) := by
  rw [show 82+576*(3416+32768*j)=value target j by
    change 82+576*(3416+32768*j)=1967698+18874368*j
    omega]
  exact no_shield j

#print axioms source_excluded
#print axioms outside
end CollatzConjecture.Row314B01OffShield3416
