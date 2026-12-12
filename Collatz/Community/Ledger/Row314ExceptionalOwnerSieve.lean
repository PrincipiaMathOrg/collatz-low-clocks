import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314GraphModularAvoid

/-! A larger owner exclusion table. The lookup by residue is an
optimization certified against the explicit list. The 127-image is
not automatically disjoint, so two extra Foot tests are needed. -/
namespace CollatzConjecture.Row314ExceptionalOwnerSieve
open ThreeHeightSixGateCertificates (Gate)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound)
open Row314TwoFamilyIndependentPointed (Keep)
set_option maxHeartbeats 46000000
set_option maxRecDepth 60000

def phases : List Ray := [(3038770,7077888),(98866,75497472),(9148978,9437184),(1025058610,1528823808),(1847602,10616832),(10982962,21233664),(22394674,28311552),(99829810,113246208),(5879602,7077888),(667954,3538944),(1545778,7077888),(3027250,3538944),(2133298,3538944),(875314,10616832),(28087858,28311552),(38962,4718592),(13710898,113246208),(875063602,1528823808),(45655858,382205952),(8483122,21233664),(3614770,4718592),(3764530,7077888),(6123826,7077888),(1144882,1179648),(55627570,113246208),(21738034,37748736),(49160242,169869312),(30285874,56623104),(275652658,509607936),(11411506,56623104),(162406450,169869312),(4504114,4718592),(642852658,764411904),(2930482,3538944),(103368754,150994944),(571186,3538944),(340102450,1811939328),(42243634,56623104),(3577906,4718592),(439858,7077888),(301754674,382205952),(42384178,42467328),(18791218,42467328),(193379122,382205952),(4635442,42467328),(28228402,42467328),(14072626,42467328),(9354034,42467328),(37665586,42467328),(227890,9437184),(1920853810,3057647616),(7782706,14155776),(23744818,169869312),(2356786,2654208),(20680498,28311552),(11243314,28311552),(4870450,56623104),(362739250,1528823808),(42619186,56623104),(11478322,56623104),(3757618,7077888),(104548402,150994944),(42305842,42467328),(1677106,7077888),(47031346,84934656),(75342898,84934656),(28156978,28311552),(103654450,254803968),(188589106,254803968),(349021234,509607936),(122528818,169869312),(65905714,169869312),(9282610,509607936),(688759858,1528823808),(179151922,1528823808),(375346,1179648),(523014706,603979776),(2660914,4718592),(73824562,84934656),(129263410,191102976),(463808818,509607936),(1184050,42467328),(40225330,42467328),(109852210,169869312),(18800434,56623104),(10950706,18874368),(37674802,56623104),(10621234,14155776),(15480370,56623104),(76681522,226492416),(51180850,63700992),(1538866,2654208),(2872882,28311552),(518194,2359296),(30361906,42467328),(128818,3538944),(2488114,7077888)]
private def tests : List Ray := (1539730,1769472) :: (4046482,10616832) :: phases
private def bucket (i : ℕ) : List Ray :=
  (if i < 144946 then (if i < 80434 then (if i < 64306 then (if i < 36658 then if i = 4402 then [(1184050,42467328),(10621234,14155776),(76681522,226492416)] else if i = 6706 then [(9148978,9437184),(2660914,4718592)] else [] else if i = 36658 then [(20680498,28311552),(11243314,28311552)] else if i = 38962 then [(38962,4718592),(3577906,4718592),(10950706,18874368)] else if i = 59698 then [(875063602,1528823808),(301754674,382205952)] else []) else (if i < 71218 then if i = 64306 then [(1538866,2654208)] else if i = 65170 then [(1539730,1769472)] else if i = 68914 then [(2133298,3538944),(340102450,1811939328)] else [] else if i = 71218 then [(10982962,21233664),(1545778,7077888),(28087858,28311552),(42243634,56623104)] else if i = 75826 then [(3614770,4718592)] else if i = 78130 then [(1847602,10616832),(667954,3538944),(3027250,3538944)] else [])) else (if i < 114994 then (if i < 91954 then if i = 80434 then [(4504114,4718592),(375346,1179648)] else if i = 89650 then [(3038770,7077888)] else [] else if i = 91954 then [(1920853810,3057647616),(129263410,191102976)] else if i = 96562 then [(73824562,84934656)] else if i = 98866 then [(98866,75497472)] else []) else (if i < 133426 then if i = 114994 then [(7782706,14155776)] else if i = 117298 then [(40225330,42467328)] else if i = 128818 then [(128818,3538944),(2488114,7077888)] else [] else if i = 133426 then [(42305842,42467328)] else if i = 135730 then [(523014706,603979776)] else if i = 140338 then [(47031346,84934656),(75342898,84934656),(28156978,28311552),(103654450,254803968),(188589106,254803968),(349021234,509607936),(122528818,169869312),(65905714,169869312),(9282610,509607936),(688759858,1528823808),(179151922,1528823808)] else []))) else (if i < 218674 then (if i < 202546 then (if i < 151858 then if i = 144946 then [(13710898,113246208),(439858,7077888),(109852210,169869312),(15480370,56623104)] else if i = 149554 then [(99829810,113246208),(103368754,150994944),(104548402,150994944)] else [] else if i = 151858 then [(23744818,169869312),(4870450,56623104),(42619186,56623104)] else if i = 161074 then [(51180850,63700992)] else if i = 184114 then [(55627570,113246208)] else []) else (if i < 209458 then if i = 202546 then [(1677106,7077888)] else if i = 204850 then [(49160242,169869312),(30285874,56623104),(275652658,509607936),(11411506,56623104),(162406450,169869312)] else if i = 207154 then [(463808818,509607936)] else [] else if i = 209458 then [(21738034,37748736)] else if i = 211762 then [(42384178,42467328),(18791218,42467328),(193379122,382205952),(4635442,42467328),(28228402,42467328),(14072626,42467328),(9354034,42467328),(37665586,42467328)] else if i = 212626 then [(4046482,10616832)] else [])) else (if i < 260146 then (if i < 225586 then if i = 218674 then [(3757618,7077888),(2872882,28311552)] else if i = 220978 then [(18800434,56623104),(37674802,56623104)] else if i = 223282 then [(518194,2359296)] else [] else if i = 225586 then [(8483122,21233664),(3764530,7077888),(6123826,7077888)] else if i = 227890 then [(227890,9437184)] else if i = 239410 then [(1025058610,1528823808),(45655858,382205952),(642852658,764411904)] else []) else (if i < 280882 then if i = 260146 then [(1144882,1179648)] else if i = 271666 then [(11478322,56623104)] else if i = 276274 then [(22394674,28311552),(5879602,7077888),(2930482,3538944),(571186,3538944)] else [] else if i = 280882 then [(30361906,42467328)] else if i = 285490 then [(875314,10616832)] else if i = 292402 then [(2356786,2654208),(362739250,1528823808)] else []))))
private theorem indexed :
    tests.all (fun r => decide (294912 ∣ r.2 ∧ r ∈ bucket (r.1 % 294912))) = true := by
  decide +kernel

def Blocked (b : ℕ) : Prop := ∃ r ∈ tests, In r b

private def candidates (g : Gate) : List Ray :=
  if 294912 ∣ g.form.slope then bucket (g.form.constant % 294912) else tests

private def clearGate (g : Gate) : Bool :=
  (candidates g).all (disjoint g.form.constant g.form.slope)

private theorem incompatible {b : ℕ} {g : Gate} (blocked : Blocked b)
    (ok : clearGate g = true)
    (eq : b % g.form.slope = g.form.constant % g.form.slope) : False := by
  obtain ⟨r,mem,h⟩ := blocked
  have a : Nat.ModEq g.form.slope b g.form.constant := eq
  have t : Nat.ModEq r.2 b r.1 := h
  have relevant : r ∈ candidates g := by
    unfold candidates
    split
    · rename_i hd
      obtain ⟨hr,atKey⟩ : 294912 ∣ r.2 ∧ r ∈ bucket (r.1 % 294912) :=
        of_decide_eq_true (List.all_eq_true.mp indexed r mem)
      have same : g.form.constant % 294912 = r.1 % 294912 :=
        (a.of_dvd hd).symm.trans (t.of_dvd hr)
      rw [same]
      exact atKey
    · exact mem
  have test := List.all_eq_true.mp ok r relevant
  exact (of_decide_eq_true test)
    ((a.of_dvd (Nat.gcd_dvd_right r.2 g.form.slope)).symm.trans
      (t.of_dvd (Nat.gcd_dvd_left r.2 g.form.slope)))

private theorem footCheck {gs : List Gate} (book : Row314FootRank.CompanionBook gs) :
    gs.all clearGate = true := by
  cases book <;> decide +kernel

private theorem cheapCheck {gs : List Gate} (book : Row314JointCheap.Known gs) :
    gs.all clearGate = true := by
  cases book <;> decide +kernel

private theorem interiorCheck {rs : List Row314FootInterior.Receipt}
    (path : Row314JointInterior.PathData rs) :
    rs.all (fun r => clearGate r.gate) = true := by
  cases path <;> decide +kernel

theorem off_foot {b : ℕ} (blocked : Blocked b) : ¬ Row314FootRank.Foot b := by
  rintro ⟨gs,book,g,mem,eq⟩
  exact incompatible blocked (List.all_eq_true.mp (footCheck book) g mem) eq

theorem off_low {b : ℕ} (blocked : Blocked b) : ¬ Row314LocalizedFootprints.LowDonors b := by
  intro hit
  rcases Row314LocalizedFootprints.lowDonors_subset hit with
    ⟨gs,book,g,mem,eq⟩ | ⟨rs,path,r,mem,eq⟩
  · exact incompatible blocked (List.all_eq_true.mp (cheapCheck book) g mem) eq
  · exact incompatible (g := r.gate) blocked (List.all_eq_true.mp (interiorCheck path) r mem) eq


private def images (r : Ray) : Bool :=
  disjoint 290098 497664 r &&
  (disjoint 36658 82944 r || decide (5971968 ∣ r.2 ∧
    (r.1 % 5971968 = 3852082 ∨ r.1 % 5971968 = 2276146)))

private theorem verified : phases.all images = true := by decide +kernel

theorem not_keep {r : Ray} {b : ℕ} (mem : r ∈ phases) (inside : In r b) : ¬ Keep b := by
  have blocked : Blocked b :=
    ⟨r,List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr mem))),inside⟩
  obtain ⟨newer,earlier⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified r mem)
  rintro ((foot | low | dead) | ⟨t,eq,foot⟩ | ⟨t,eq,_⟩)
  · exact off_foot blocked foot
  · exact off_low blocked low
  · exact dead
  · change b = 82 + 288 * (127 + 288 * t) at eq
    have val : b = 36658 + 82944*t := by omega
    rcases Bool.or_eq_true_iff.mp earlier with miss|hit
    · exact disjoint_sound miss t (val ▸ inside)
    obtain ⟨dv,addr⟩ : 5971968 ∣ r.2 ∧
        (r.1 % 5971968 = 3852082 ∨ r.1 % 5971968 = 2276146) := of_decide_eq_true hit
    have idx : b % 5971968 = r.1 % 5971968 := (show Nat.ModEq r.2 b r.1 from inside).of_dvd dv
    refine off_foot ?_ foot
    rcases addr with ha | ha
    · refine ⟨(1539730,1769472), List.mem_cons.mpr (Or.inl rfl), ?_⟩
      change (82+288*(226+512*t)) % 1769472 = 1539730 % 1769472
      omega
    · refine ⟨(4046482,10616832), List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))), ?_⟩
      change (82+288*(226+512*t)) % 10616832 = 4046482 % 10616832
      omega
  · change b = 82 + 288 * (1007 + 1728 * t) at eq
    have val : b = 290098 + 497664*t := by omega
    exact disjoint_sound newer t (val ▸ inside)

#print axioms not_keep
end CollatzConjecture.Row314ExceptionalOwnerSieve
