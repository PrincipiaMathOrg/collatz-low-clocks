import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

/-!
The Shield-slot helper `H17 w = 109966590928237735570+110680464442257309696*w` of the exceptional
ray `B w = 16126576134864274+16231265527136256*w` is never a Shield node for the CheapSix shield of
`Row314TwoFamilyIndependentFootprints`, for every `w`.  Same method as `Row314P2ShieldFree`:
no DirectImages ray and no ConditionalInterior.Transition gate meets the H17 line; exactly four
(book, gate) pairs of `Row314CarrySix.Book` meet it (w = 39189700 mod 43046721, 42473506 mod 43046721, 14288977 mod 14348907, 81843133 mod 387420489),
and their companion-six sources lie on four progressions where no SixDonor ticket, Book gate or
SixImages ray lands, so the source is never CheapSix.
-/

namespace CollatzConjecture.Row314H17ShieldFree
open ThreeHeightSixGateCertificates
open Row314JointOwnOne Row314IndependentOwnOne Row314FootOne
set_option maxRecDepth 400000
set_option maxHeartbeats 40000000

/-- The Shield-slot helper H17 on the exceptional ray. -/
abbrev h17 (w : ℕ) : ℕ := 109966590928237735570+110680464442257309696*w

/-- `a+s'*t` never meets `c+s*k` when the residues differ modulo `gcd s' s`. -/
def avoids (c s a s' : ℕ) : Bool := a % Nat.gcd s' s != c % Nat.gcd s' s

theorem avoids_sound {c s a s' : ℕ} (h : avoids c s a s' = true) (k t : ℕ) : c+s*k ≠ a+s'*t := by
  intro e
  have hs : s % Nat.gcd s' s = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right s' s)
  have hs' : s' % Nat.gcd s' s = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left s' s)
  have h1 : (c+s*k) % Nat.gcd s' s = c % Nat.gcd s' s := by
    rw [Nat.add_mod,Nat.mul_mod,hs]; simp
  have h2 : (a+s'*t) % Nat.gcd s' s = a % Nat.gcd s' s := by
    rw [Nat.add_mod,Nat.mul_mod,hs']; simp
  unfold avoids at h
  rw [bne_iff_ne,ne_eq] at h
  exact h (by rw [← h2,← e,h1])

/-- The six companion-six source progressions of edges into H17. -/
def sources : List (ℕ × ℕ) := [(2644434877195136240226226,2904698108822600835661824),(636893086153884865132978,645488468627244630147072),(8677699427881061479098802,8714094326467802506985472),(2761297388146936974823858,13071141489701703760478208)]
/-- The six (book, gate) pairs whose gate meets the H17 line. -/
def meeting : List (ℕ × ℕ × ℕ × ℕ) := [(13184434,10077696,21625767442,16529940864),(2056114,1119744,15176431954,8264970432),(34187698,30233088,6230707858,5509980288),(150115762,90699264,492454744210,297538935552)]
def directRays : List (ℕ × ℕ) := [(169400530,143327232),(217176274,143327232),(301156498,254803968),(386091154,254803968),(5086988434,4831838208),(5144340754,2579890176),(23149533394,11609505792),(41154726034,20639121408),(94931992018,77309411328),(136744552594,77309411328),(154156157074,77309411328),(161728380370,154618822656),(173067324562,97844723712),(200822465746,173946175488),(280554874066,173946175488),(357017716882,309237645312),(498764220562,309237645312),(1112012375698,660451885056),(1387729143442,1174136684544),(1451960903314,1391569403904),(1471344879250,1391569403904),(1625963701906,1391569403904),(1761198548626,1391569403904),(1779108038290,1174136684544),(1779342873490,1391569403904),(2089820169874,1391569403904),(2225055016594,1391569403904),(2379673839250,1391569403904),(2399057815186,1391569403904),(5004055690642,2972033482752),(6005282197906,4696546738176),(6244781145490,5283615080448),(6728384849554,4174708211712),(7346860140178,4174708211712),(7482094986898,4174708211712),(8005986172306,5283615080448),(8100570277522,4174708211712),(8896099005586,5283615080448),(11101833147538,9393093476352),(14232864306322,9393093476352),(27023769890578,21134460321792),(189640977565330,95105071448064),(853384399043986,427972821516288),(1517127820522642,760840571584512)]
def sixRays : List (ℕ × ℕ) := [(123919282,63700992),(146867122,75497472),(363106738,339738624),(610846642,362797056),(1601921458,1207959552),(2316852658,1811939328),(3604323250,2717908992),(3672876466,2717908992),(4593941938,3623878656),(6107508658,3057647616),(6436764082,4831838208),(7422300082,5804752896),(10042519474,6879707136),(14119604146,9663676416)]

def clean (a s' : ℕ) : Bool := sources.all (fun q => avoids q.1 q.2 a s')

def bookOK (f : Form) (gs : List Gate) : Bool := gs.all (fun g =>
  (avoids 109966590928237735570 110680464442257309696 g.form.constant g.form.slope ||
    meeting.contains (f.constant,f.slope,g.form.constant,g.form.slope)) &&
  clean g.form.constant g.form.slope)

private theorem book_ok {f : Form} {gs : List Gate} (h : Row314CarrySix.Book f gs) : bookOK f gs = true := by
  cases h <;> decide +kernel

private theorem used_ok {rs : List Ticket} (h : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => clean r.gate.form.constant r.gate.form.slope) = true := by
  cases h <;> decide +kernel

private theorem registered_ok {f : Form} {rs : List Row314FootInterior.Receipt}
    (h : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r => avoids 109966590928237735570 110680464442257309696 r.gate.form.constant r.gate.form.slope) = true := by
  cases h <;> decide +kernel

private theorem direct_ok : directRays.all (fun p => avoids 109966590928237735570 110680464442257309696 p.1 p.2) = true := by
  decide +kernel

private theorem six_ok : sixRays.all (fun p => clean p.1 p.2) = true := by
  decide +kernel

private theorem direct_mem {x : ℕ} (h : Row314RepriceLower.DirectImages x) :
    ∃ a s, (a,s) ∈ directRays ∧ ∃ t, x = a+s*t := by
  cases h <;> exact ⟨_,_,by decide +kernel,_,rfl⟩

private theorem six_mem {x : ℕ} (h : Row314TwoFamilyLower.SixImages x) :
    ∃ a s, (a,s) ∈ sixRays ∧ ∃ t, x = a+s*t := by
  cases h <;> exact ⟨_,_,by decide +kernel,_,rfl⟩

private theorem clean_sound {a s' : ℕ} (h : clean a s' = true) {c s : ℕ} (mem : (c,s) ∈ sources)
    (k t : ℕ) : c+s*k ≠ a+s'*t :=
  avoids_sound (List.all_eq_true.1 h (c,s) mem) k t

/-- A point on one of the six source progressions is never CheapSix. -/
theorem source_clean {c s : ℕ} (mem : (c,s) ∈ sources) (k : ℕ) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix (c+s*k) := by
  rintro (⟨_,rs,used,r,mr,t,e⟩ | ⟨_,a,f,gs,book,g,mg,t',_,e⟩ | six)
  · exact clean_sound (List.all_eq_true.1 (used_ok used) r mr) mem k t e
  · have ok := List.all_eq_true.1 (book_ok book) g mg
    simp only [Bool.and_eq_true] at ok
    exact clean_sound ok.2 mem k t' e
  · obtain ⟨a,s',ms,t,e⟩ := six_mem six
    exact clean_sound (List.all_eq_true.1 six_ok (a,s') ms) mem k t e

theorem not_direct (w : ℕ) : ¬Row314RepriceLower.DirectImages (h17 w) := by
  intro h
  obtain ⟨a,s,ms,t,e⟩ := direct_mem h
  exact avoids_sound (List.all_eq_true.1 direct_ok (a,s) ms) w t e

theorem not_transition (b w : ℕ) : ¬Row314ConditionalInterior.Transition b (h17 w) := by
  rintro ⟨_,f,rs,reg,r,mr,t,_,e⟩
  exact avoids_sound (List.all_eq_true.1 (registered_ok reg) r mr) w t e

/-- Every companion-six source of an edge into H17 fails CheapSix. -/
theorem edge_source_not_cheap {b w : ℕ} (edge : Row314CarrySix.Edge b (h17 w)) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  simp only [Bool.and_eq_true,Bool.or_eq_true] at ok
  rcases ok.1 with av | sp
  · exact avoids_sound av w t hc
  have mem : (f.constant,f.slope,g.form.constant,g.form.slope) ∈ meeting := List.mem_of_elem_eq_true sp
  simp only [meeting,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  change b = f.constant+f.slope*t at hb
  change 109966590928237735570+110680464442257309696*w = g.form.constant+g.form.slope*t at hc
  rcases mem with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have hat : 43046721*t = 286371330485968667+288230376151711744*w := by
      have e : 384*(43046721*t) = 384*(286371330485968667+288230376151711744*w) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    have htm : t % 288230376151711744 = 262404708099464027 := by
      have e1 : (12347859434715329*(43046721*t)) % 288230376151711744 = t % 288230376151711744 := by
        rw [← Nat.mul_assoc,Nat.mul_mod,show (12347859434715329*43046721) % 288230376151711744 = 1 by norm_num,Nat.one_mul,Nat.mod_mod]
      have e2 : (12347859434715329*(43046721*t)) % 288230376151711744 = (12347859434715329*286371330485968667) % 288230376151711744 := by
        rw [hat,Nat.mul_add,Nat.mul_left_comm,Nat.add_mul_mod_self_left]
      rw [← e1,e2]
    obtain ⟨q,rfl⟩ : ∃ q, t = 262404708099464027+288230376151711744*q := ⟨t/288230376151711744,by rw [← htm]; exact (Nat.mod_add_div t 288230376151711744).symm⟩
    have hq : b = 2644434877195136240226226+2904698108822600835661824*q := by rw [hb]; ring
    exact source_clean (c:=2644434877195136240226226) (s:=2904698108822600835661824) (by decide) q (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have hat : 43046721*t = 572742661005527623+576460752303423488*w := by
      have e : 192*(43046721*t) = 192*(572742661005527623+576460752303423488*w) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    have htm : t % 576460752303423488 = 568784549105764231 := by
      have e1 : (12347859434715329*(43046721*t)) % 576460752303423488 = t % 576460752303423488 := by
        rw [← Nat.mul_assoc,Nat.mul_mod,show (12347859434715329*43046721) % 576460752303423488 = 1 by norm_num,Nat.one_mul,Nat.mod_mod]
      have e2 : (12347859434715329*(43046721*t)) % 576460752303423488 = (12347859434715329*572742661005527623) % 576460752303423488 := by
        rw [hat,Nat.mul_add,Nat.mul_left_comm,Nat.add_mul_mod_self_left]
      rw [← e1,e2]
    obtain ⟨q,rfl⟩ : ∃ q, t = 568784549105764231+576460752303423488*q := ⟨t/576460752303423488,by rw [← htm]; exact (Nat.mod_add_div t 576460752303423488).symm⟩
    have hq : b = 636893086153884865132978+645488468627244630147072*q := by rw [hb]; ring
    exact source_clean (c:=636893086153884865132978) (s:=645488468627244630147072) (by decide) q (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have hat : 14348907*t = 286371330526059968+288230376151711744*w := by
      have e : 384*(14348907*t) = 384*(286371330526059968+288230376151711744*w) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    have htm : t % 288230376151711744 = 287026565988927808 := by
      have e1 : (37043578304145987*(14348907*t)) % 288230376151711744 = t % 288230376151711744 := by
        rw [← Nat.mul_assoc,Nat.mul_mod,show (37043578304145987*14348907) % 288230376151711744 = 1 by norm_num,Nat.one_mul,Nat.mod_mod]
      have e2 : (37043578304145987*(14348907*t)) % 288230376151711744 = (37043578304145987*286371330526059968) % 288230376151711744 := by
        rw [hat,Nat.mul_add,Nat.mul_left_comm,Nat.add_mul_mod_self_left]
      rw [← e1,e2]
    obtain ⟨q,rfl⟩ : ∃ q, t = 287026565988927808+288230376151711744*q := ⟨t/288230376151711744,by rw [← htm]; exact (Nat.mod_add_div t 288230376151711744).symm⟩
    have hq : b = 8677699427881061479098802+8714094326467802506985472*q := by rw [hb]; ring
    exact source_clean (c:=8677699427881061479098802) (s:=8714094326467802506985472) (by decide) q (hq ▸ cheap)
  · rw [h1,h2] at hb
    rw [h3,h4] at hc
    have hat : 387420489*t = 143185664629925770+144115188075855872*w := by
      have e : 768*(387420489*t) = 768*(143185664629925770+144115188075855872*w) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e
    have htm : t % 144115188075855872 = 30444540191053114 := by
      have e1 : (81435977757110521*(387420489*t)) % 144115188075855872 = t % 144115188075855872 := by
        rw [← Nat.mul_assoc,Nat.mul_mod,show (81435977757110521*387420489) % 144115188075855872 = 1 by norm_num,Nat.one_mul,Nat.mod_mod]
      have e2 : (81435977757110521*(387420489*t)) % 144115188075855872 = (81435977757110521*143185664629925770) % 144115188075855872 := by
        rw [hat,Nat.mul_add,Nat.mul_left_comm,Nat.add_mul_mod_self_left]
      rw [← e1,e2]
    obtain ⟨q,rfl⟩ : ∃ q, t = 30444540191053114+144115188075855872*q := ⟨t/144115188075855872,by rw [← htm]; exact (Nat.mod_add_div t 144115188075855872).symm⟩
    have hq : b = 2761297388146936974823858+13071141489701703760478208*q := by rw [hb]; ring
    exact source_clean (c:=2761297388146936974823858) (s:=13071141489701703760478208) (by decide) q (hq ▸ cheap)


/-- The H17 helper is never a Shield node, for every `w`. -/
theorem not_shield (w : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (h17 w) := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct w dir
    · exact edge_source_not_cheap edge cheap
  | next _ step => exact not_transition _ w step

#print axioms not_shield

end CollatzConjecture.Row314H17ShieldFree
