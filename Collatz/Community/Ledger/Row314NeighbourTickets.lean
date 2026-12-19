import Collatz.Community.Ledger.HeavyLockShieldLinear
import Mathlib.Data.Nat.ModEq

/- For each member of the progression, the caller receives a six-donor ticket
   at exactly the listed indices. Positive direction includes actual index maps. -/
namespace CollatzConjecture.Row314NeighbourTickets
open ThreeHeightSixGateCertificates (Gate value)
open Row314IndependentOwnOne
open Row314TwoFamilyIndependentOne (SixDonor Used)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314TwoFamilyLower (SixImages)
open HeavyLockOwnerCover (apart apart_sound)

set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 2048

def contact (z : ℕ) := 1617547186 + 1934917632*z

def binary : List (ℕ × ℕ) :=
  [ (231,256),
    (205,512),
    (1099,2048),
    (1177,4096),
    (2526,4096),
    (4184,8192),
    (2317,16384),
    (8224,32768),
    (28552,32768),
    (30418,32768),
    (33,65536),
    (33637,65536),
    (54785,65536),
    (55433,65536),
    (56029,65536),
    (24299,131072),
    (3239,262144),
    (29205,262144),
    (39946,262144),
    (69993,262144),
    (74269,262144),
    (83413,262144),
    (93664,262144),
    (125499,262144),
    (130984,262144),
    (184193,262144),
    (228977,262144),
    (134274,524288),
    (406497,524288),
    (482817,524288),
    (118684,1048576),
    (328796,1048576),
    (442169,1048576),
    (840937,1048576),
    (933661,1048576),
    (1801025,2097152) ]

def windows : List (ℕ × ℕ) := (11,27) :: binary
def Covered (z : ℕ) := ∃ p ∈ windows, z % p.2 = p.1
def BinaryHit (z : ℕ) := ∃ p ∈ binary, z % p.2 = p.1

def good (a d : ℕ) := apart a d 1617547186 1934917632 || windows.any fun p =>
  decide (0 < d ∧ p.1 < p.2 ∧ p.2=d/d.gcd 1934917632 ∧ contact p.1 % d = a % d)

def allGood (rs : List Row314FootOne.Ticket) :=
  rs.all fun r => good r.gate.form.constant r.gate.form.slope

private theorem clash {z a d t : ℕ} (eq : contact z = a+d*t) :
    apart a d 1617547186 1934917632 = false := by
  have h : contact z % d = a % d := by rw [eq,Nat.add_mul_mod_self_left]
  have k : contact z % 1934917632 = 1617547186 % 1934917632 := by
    unfold contact
    rw [Nat.add_mul_mod_self_left]
  exact apart_sound h k

private theorem disjoint {z a d t : ℕ} (safe : apart a d 1617547186 1934917632 = true)
    (eq : contact z = a+d*t) : False := by
  rw [clash eq] at safe
  contradiction

private theorem recover {z a d t : ℕ} (chk : good a d = true)
    (eq : contact z = a+d*t) : Covered z := by
  rcases Bool.or_eq_true_iff.mp chk with clear|inside
  · exact (disjoint clear eq).elim
  obtain ⟨p,mem,h⟩ := List.any_eq_true.mp inside
  obtain ⟨pd,lt,per,start⟩ := of_decide_eq_true h
  have ht : Nat.ModEq d (1617547186 + 1934917632*z) a := by
    change contact z % d = a % d
    rw [eq,Nat.add_mul_mod_self_left]
  have h0 : Nat.ModEq d (1617547186 + 1934917632*p.1) a := start
  have dc := (ht.trans h0.symm).add_left_cancel' 1617547186
  refine ⟨p,mem,?_⟩
  rw [← Nat.mod_eq_of_lt lt,per]
  exact dc.cancel_left_div_gcd pd

theorem of_donor {z : ℕ} (h : SixDonor (contact z)) : Covered z := by
  obtain ⟨_,rs,tag,r,mem,t,eq⟩ := h
  have cert : allGood rs = true := by cases tag <;> decide +kernel
  exact recover (List.all_eq_true.mp cert r mem) eq

def supplies (p : ℕ × ℕ) : Prop :=
  ∃ rs, Used rs ∧ ∃ r ∈ rs, ∃ i j : ℕ,
    contact p.1 = value r.gate.form i ∧ 1934917632*p.2 = r.gate.form.slope*j

private theorem supplies_all (p : ℕ × ℕ) (mem : p ∈ windows) : supplies p := by
  simp only [windows,binary,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨replace729_10,.breplace729_10,replace729_10[8]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),6,16,by decide +kernel⟩
  · exact ⟨replace729_512,.breplace729_512,replace729_512[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),5940,6561,by decide +kernel⟩
  · exact ⟨replace243_164,.breplace243_164,replace243_164[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),2636,6561,by decide +kernel⟩
  · exact ⟨replace729_352,.breplace729_352,replace729_352[10]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),1173,2187,by decide +kernel⟩
  · exact ⟨replace729_485,.breplace729_485,replace729_485[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),1885,6561,by decide +kernel⟩
  · exact ⟨replace243_122,.breplace243_122,replace243_122[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),4045,6561,by decide +kernel⟩
  · exact ⟨replace729_473,.breplace729_473,replace729_473[5]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),3350,6561,by decide +kernel⟩
  · exact ⟨replace729_132,.breplace729_132,replace729_132[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),927,6561,by decide +kernel⟩
  · exact ⟨replace2187_2059,.breplace2187_2059,replace2187_2059[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),546,2187,by decide +kernel⟩
  · exact ⟨replace729_11,.breplace729_11,replace729_11[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),5716,6561,by decide +kernel⟩
  · exact ⟨replace729_464,.breplace729_464,replace729_464[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),6089,6561,by decide +kernel⟩
  · exact ⟨replace729_94,.breplace729_94,replace729_94[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),0,2187,by decide +kernel⟩
  · exact ⟨replace729_424,.breplace729_424,replace729_424[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),3366,6561,by decide +kernel⟩
  · exact ⟨replace729_561,.breplace729_561,replace729_561[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),5483,6561,by decide +kernel⟩
  · exact ⟨replace6561_4218,.breplace6561_4218,replace6561_4218[8]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),5549,6561,by decide +kernel⟩
  · exact ⟨replace729_226,.breplace729_226,replace729_226[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),5608,6561,by decide +kernel⟩
  · exact ⟨replace729_265,.breplace729_265,replace729_265[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),1214,6561,by decide +kernel⟩
  · exact ⟨replace6561_573,.breplace6561_573,replace6561_573[5]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),80,6561,by decide +kernel⟩
  · exact ⟨replace2187_2122,.breplace2187_2122,replace2187_2122[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),729,6561,by decide +kernel⟩
  · exact ⟨replace729_582,.breplace729_582,replace729_582[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),998,6561,by decide +kernel⟩
  · exact ⟨replace2187_1797,.breplace2187_1797,replace2187_1797[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),1750,6561,by decide +kernel⟩
  · exact ⟨replace729_614,.breplace729_614,replace729_614[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),1857,6561,by decide +kernel⟩
  · exact ⟨replace2187_1532,.breplace2187_1532,replace2187_1532[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),2086,6561,by decide +kernel⟩
  · exact ⟨replace729_193,.breplace729_193,replace729_193[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),2343,6561,by decide +kernel⟩
  · exact ⟨replace729_28,.breplace729_28,replace729_28[18]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),3139,6561,by decide +kernel⟩
  · exact ⟨replace729_232,.breplace729_232,replace729_232[5]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),3277,6561,by decide +kernel⟩
  · exact ⟨replace2187_1491,.breplace2187_1491,replace2187_1491[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),1535,2187,by decide +kernel⟩
  · exact ⟨replace2187_663,.breplace2187_663,replace2187_663[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),1909,2187,by decide +kernel⟩
  · exact ⟨replace2187_723,.breplace2187_723,replace2187_723[5]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),1679,6561,by decide +kernel⟩
  · exact ⟨replace2187_1429,.breplace2187_1429,replace2187_1429[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),1694,2187,by decide +kernel⟩
  · exact ⟨replace729_9,.breplace729_9,replace729_9[13]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),2012,2187,by decide +kernel⟩
  · exact ⟨replace2187_1351,.breplace2187_1351,replace2187_1351[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),740,6561,by decide +kernel⟩
  · exact ⟨replace729_219,.breplace729_219,replace729_219[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),2056,6561,by decide +kernel⟩
  · exact ⟨replace729_497,.breplace729_497,replace729_497[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),2765,6561,by decide +kernel⟩
  · exact ⟨replace2187_1741,.breplace2187_1741,replace2187_1741[11]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),5260,6561,by decide +kernel⟩
  · exact ⟨replace729_711,.breplace729_711,replace729_711[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),5840,6561,by decide +kernel⟩
  · exact ⟨replace243_15,.breplace243_15,replace243_15[10]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),625,729,by decide +kernel⟩

theorem to_donor {z : ℕ} (h : Covered z) : SixDonor (contact z) := by
  obtain ⟨p,mem,hz⟩ := h
  obtain ⟨rs,tag,r,hit,i,j,base,step⟩ := supplies_all p mem
  have rebase : z = p.1 + p.2 * (z / p.2) := by
    simpa only [hz] using (Nat.mod_add_div z p.2).symm
  refine ⟨by unfold contact; omega,rs,tag,r,hit,i+j*(z/p.2),?_⟩
  calc
    contact z = contact (p.1+p.2*(z/p.2)) := congrArg contact rebase
    _ = contact p.1 + 1934917632*p.2*(z/p.2) := by unfold contact; ring
    _ = value r.gate.form (i+j*(z/p.2)) := by rw [base,step]; unfold value; ring

theorem donor_iff (z : ℕ) : SixDonor (contact z) ↔ Covered z := ⟨of_donor,to_donor⟩

def clearEdges (gs : List Gate) := gs.all fun g =>
  apart g.form.constant g.form.slope 1617547186 1934917632

theorem no_edge {z b : ℕ} (h : Row314CarrySix.Edge b (contact z)) : False := by
  obtain ⟨f,gs,tag,g,mem,t,_,eq⟩ := h
  have cert : clearEdges gs = true := by cases tag <;> decide +kernel
  exact disjoint (List.all_eq_true.mp cert g mem) eq

theorem image_only {z b : ℕ} (h : SixImages b) (eq : contact z = b) :
    ∃ t, z = 3+3*t := by
  cases h with
  | ray0 t _ => exact (disjoint (a:=123919282) (d:=63700992) (by decide +kernel) eq).elim
  | ray1 t _ => exact (disjoint (a:=146867122) (d:=75497472) (by decide +kernel) eq).elim
  | ray2 t _ => exact (disjoint (a:=363106738) (d:=339738624) (by decide +kernel) eq).elim
  | ray3 t _ => exact (disjoint (a:=610846642) (d:=362797056) (by decide +kernel) eq).elim
  | ray4 t _ => exact (disjoint (a:=1601921458) (d:=1207959552) (by decide +kernel) eq).elim
  | ray5 t _ => exact (disjoint (a:=2316852658) (d:=1811939328) (by decide +kernel) eq).elim
  | ray6 t _ => exact (disjoint (a:=3604323250) (d:=2717908992) (by decide +kernel) eq).elim
  | ray7 t _ => exact (disjoint (a:=3672876466) (d:=2717908992) (by decide +kernel) eq).elim
  | ray8 t _ => exact (disjoint (a:=4593941938) (d:=3623878656) (by decide +kernel) eq).elim
  | ray9 t _ => exact (disjoint (a:=6107508658) (d:=3057647616) (by decide +kernel) eq).elim
  | ray10 t _ => exact (disjoint (a:=6436764082) (d:=4831838208) (by decide +kernel) eq).elim
  | ray11 t _ => exact ⟨t,by unfold contact at eq; omega⟩
  | ray12 t _ => exact (disjoint (a:=10042519474) (d:=6879707136) (by decide +kernel) eq).elim
  | ray13 t _ => exact (disjoint (a:=14119604146) (d:=9663676416) (by decide +kernel) eq).elim

theorem image_iff (z : ℕ) : SixImages (contact z) ↔ ∃ t, z = 3+3*t := by
  refine ⟨fun h => image_only h rfl,?_⟩
  rintro ⟨t,rfl⟩
  rw [show contact (3+3*t) = 7422300082 + 5804752896*t by unfold contact; ring]
  apply Row314TwoFamilyLower.SixImages.ray11
  omega

theorem split (z : ℕ) : Covered z ↔ z % 27 = 11 ∨ BinaryHit z := by
  constructor
  · rintro ⟨p,mem,h⟩
    rcases List.mem_cons.mp mem with rfl|other
    · exact Or.inl h
    exact Or.inr ⟨p,other,h⟩
  · rintro (h|⟨p,mem,h⟩)
    · exact ⟨(11,27),List.mem_cons_self ..,h⟩
    exact ⟨p,List.mem_cons_of_mem _ mem,h⟩

theorem cheap_iff (z : ℕ) :
    CheapSix (contact z) ↔ (∃ t, z=3+3*t) ∨ z%27=11 ∨ BinaryHit z := by
  constructor
  · rintro (h|⟨_,b,h⟩|h)
    · exact Or.inr ((split z).mp (of_donor h))
    · exact (no_edge h).elim
    exact Or.inl ((image_iff z).mp h)
  · rintro (h|h)
    · exact Or.inr (Or.inr ((image_iff z).mpr h))
    exact Or.inl (to_donor ((split z).mpr h))

theorem starts_after {z : ℕ} (h : CheapSix (contact z)) : 3 ≤ z := by
  rcases (cheap_iff z).mp h with ⟨t,ht⟩|hz|⟨p,mem,hz⟩
  · omega
  · omega
  have check : binary.all (fun c => decide (3 ≤ c.1)) = true := by decide +kernel
  have low : 3 ≤ p.1 := of_decide_eq_true (List.all_eq_true.mp check p mem)
  exact low.trans (hz ▸ Nat.mod_le z p.2 : p.1 ≤ z)

#print axioms of_donor
#print axioms to_donor
#print axioms donor_iff
#print axioms no_edge
#print axioms image_only
#print axioms image_iff
#print axioms split
#print axioms cheap_iff
#print axioms starts_after
end CollatzConjecture.Row314NeighbourTickets
