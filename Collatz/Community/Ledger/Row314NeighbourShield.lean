import Collatz.Community.Ledger.HeavyLockShieldLinear
import Collatz.Community.Ledger.Ray40ChartClassSource

/- The unique companion-six request on the chart of ray 40.
   The direct ray itself also has a cheap caller on this very gate. -/
namespace CollatzConjecture.Row314NeighbourShield

open ThreeHeightSixGateCertificates (Form Gate value)
open HeavyLockOwnerCover (apart apart_sound)
open Row314FootRank (b6561_3297)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 2048

def gate (u : ℕ) := 165393231634 + 110075314176 * u
def header (u : ℕ) := 45426610 + 30233088 * u
def large (b : ℕ) := b % 509607936 = 280260370
def requested (b : ℕ) := ∃ u, b = gate u ∧ CheapSix (header u)

def nb (e n : ℕ) := 27023769890578 + 2^30*3^8*e + 2^30*3^9*n
def caller (e n : ℕ) := 45426610 + 30233088*(244 + 64*e + 192*n)

theorem widen {b : ℕ} (h : b % 18345885696 = 280260370) : large b := by
  unfold large
  rw [← Nat.mod_mod_of_dvd b (by decide : 509607936 ∣ 18345885696),h]

theorem gate_chart (u : ℕ) : gate u % 18345885696 = 280260370 := by
  have eq : gate u = 280260370 + 18345885696 * (9 + 6*u) := by unfold gate; ring
  rw [eq,Nat.add_mul_mod_self_left]

private theorem miss {a d : ℕ} (clear : apart a d 280260370 509607936 = true)
    (t : ℕ) (h : large (a+d*t)) : False := by
  have h₁ : (a+d*t)%d=a%d := by simp
  have h₂ : (a+d*t)%509607936=280260370%509607936 := h
  rw [apart_sound h₁ h₂] at clear
  contradiction

/-- A direct purchase still factors through the same inexpensive companion. -/
theorem direct_gate (t : ℕ) : requested (27023769890578 + 21134460321792*t) := by
  refine ⟨244+192*t,by unfold gate; ring,Or.inr (Or.inr ?_)⟩
  rw [show header (244+192*t) = 7422300082 + 5804752896*t by unfold header; ring]
  apply Row314TwoFamilyLower.SixImages.ray11
  omega

theorem direct {b : ℕ} (src : Row314RepriceLower.DirectImages b) (h : large b) :
    requested b := by
  cases src with
  | ray0 t => exact (miss (a:=169400530) (d:=143327232) (by decide +kernel) t h).elim
  | ray1 t => exact (miss (a:=217176274) (d:=143327232) (by decide +kernel) t h).elim
  | ray2 t => exact (miss (a:=301156498) (d:=254803968) (by decide +kernel) t h).elim
  | ray3 t => exact (miss (a:=386091154) (d:=254803968) (by decide +kernel) t h).elim
  | ray4 t => exact (miss (a:=5086988434) (d:=4831838208) (by decide +kernel) t h).elim
  | ray5 t => exact (miss (a:=5144340754) (d:=2579890176) (by decide +kernel) t h).elim
  | ray6 t => exact (miss (a:=23149533394) (d:=11609505792) (by decide +kernel) t h).elim
  | ray7 t => exact (miss (a:=41154726034) (d:=20639121408) (by decide +kernel) t h).elim
  | ray8 t => exact (miss (a:=94931992018) (d:=77309411328) (by decide +kernel) t h).elim
  | ray9 t => exact (miss (a:=136744552594) (d:=77309411328) (by decide +kernel) t h).elim
  | ray10 t => exact (miss (a:=154156157074) (d:=77309411328) (by decide +kernel) t h).elim
  | ray11 t => exact (miss (a:=161728380370) (d:=154618822656) (by decide +kernel) t h).elim
  | ray12 t => exact (miss (a:=173067324562) (d:=97844723712) (by decide +kernel) t h).elim
  | ray13 t => exact (miss (a:=200822465746) (d:=173946175488) (by decide +kernel) t h).elim
  | ray14 t => exact (miss (a:=280554874066) (d:=173946175488) (by decide +kernel) t h).elim
  | ray15 t => exact (miss (a:=357017716882) (d:=309237645312) (by decide +kernel) t h).elim
  | ray16 t => exact (miss (a:=498764220562) (d:=309237645312) (by decide +kernel) t h).elim
  | ray17 t => exact (miss (a:=1112012375698) (d:=660451885056) (by decide +kernel) t h).elim
  | ray18 t => exact (miss (a:=1387729143442) (d:=1174136684544) (by decide +kernel) t h).elim
  | ray19 t => exact (miss (a:=1451960903314) (d:=1391569403904) (by decide +kernel) t h).elim
  | ray20 t => exact (miss (a:=1471344879250) (d:=1391569403904) (by decide +kernel) t h).elim
  | ray21 t => exact (miss (a:=1625963701906) (d:=1391569403904) (by decide +kernel) t h).elim
  | ray22 t => exact (miss (a:=1761198548626) (d:=1391569403904) (by decide +kernel) t h).elim
  | ray23 t => exact (miss (a:=1779108038290) (d:=1174136684544) (by decide +kernel) t h).elim
  | ray24 t => exact (miss (a:=1779342873490) (d:=1391569403904) (by decide +kernel) t h).elim
  | ray25 t => exact (miss (a:=2089820169874) (d:=1391569403904) (by decide +kernel) t h).elim
  | ray26 t => exact (miss (a:=2225055016594) (d:=1391569403904) (by decide +kernel) t h).elim
  | ray27 t => exact (miss (a:=2379673839250) (d:=1391569403904) (by decide +kernel) t h).elim
  | ray28 t => exact (miss (a:=2399057815186) (d:=1391569403904) (by decide +kernel) t h).elim
  | ray29 t => exact (miss (a:=5004055690642) (d:=2972033482752) (by decide +kernel) t h).elim
  | ray30 t => exact (miss (a:=6005282197906) (d:=4696546738176) (by decide +kernel) t h).elim
  | ray31 t => exact (miss (a:=6244781145490) (d:=5283615080448) (by decide +kernel) t h).elim
  | ray32 t => exact (miss (a:=6728384849554) (d:=4174708211712) (by decide +kernel) t h).elim
  | ray33 t => exact (miss (a:=7346860140178) (d:=4174708211712) (by decide +kernel) t h).elim
  | ray34 t => exact (miss (a:=7482094986898) (d:=4174708211712) (by decide +kernel) t h).elim
  | ray35 t => exact (miss (a:=8005986172306) (d:=5283615080448) (by decide +kernel) t h).elim
  | ray36 t => exact (miss (a:=8100570277522) (d:=4174708211712) (by decide +kernel) t h).elim
  | ray37 t => exact (miss (a:=8896099005586) (d:=5283615080448) (by decide +kernel) t h).elim
  | ray38 t => exact (miss (a:=11101833147538) (d:=9393093476352) (by decide +kernel) t h).elim
  | ray39 t => exact (miss (a:=14232864306322) (d:=9393093476352) (by decide +kernel) t h).elim
  | ray40 t => exact direct_gate t
  | ray41 t => exact (miss (a:=189640977565330) (d:=95105071448064) (by decide +kernel) t h).elim
  | ray42 t => exact (miss (a:=853384399043986) (d:=427972821516288) (by decide +kernel) t h).elim
  | ray43 t => exact (miss (a:=1517127820522642) (d:=760840571584512) (by decide +kernel) t h).elim

def eligible (f : Form) (gs : List Gate) : Bool := gs.all fun g =>
  apart g.form.constant g.form.slope 280260370 509607936 ||
  decide (f.constant = 45426610 ∧ f.slope = 30233088 ∧
    g.form.constant = 165393231634 ∧ g.form.slope = 110075314176)

/-- Every incoming edge in this class has the stated parent at the same index. -/
theorem incoming {a b : ℕ} (src : Row314CarrySix.Edge a b) (h : large b) :
    ∃ u, b = gate u ∧ a = header u := by
  obtain ⟨f,gs,tag,g,mem,t,rfl,rfl⟩ := src
  have cert : eligible f gs = true := by cases tag <;> decide +kernel
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp cert g mem) with away|matchGate
  · exact (miss away t h).elim
  obtain ⟨a₀,a₁,b₀,b₁⟩ := of_decide_eq_true matchGate
  exact ⟨t, by simp only [gate,value,b₀,b₁], by simp only [header,value,a₀,a₁]⟩

theorem from_request {u : ℕ} (cheap : CheapSix (header u)) : Shield (gate u) := by
  have one : gate u % 576 = 82 := by unfold gate; omega
  have old : Row314RebookedFootprints.Shield (gate u) := by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨one,b6561_3297,.of6561_3297,by decide +kernel,b6561_3297[16]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change gate u % 110075314176 = 165393231634 % 110075314176
    simp [gate]
  have edge : Row314CarrySix.Edge (header u) (gate u) :=
    ⟨_,_,Row314CarrySix.Book.b6561_3297,b6561_3297[16]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),u,rfl,rfl⟩
  exact .seed old (Or.inr ⟨_,cheap,edge⟩)

/-- No interior transition can end here. Both possible seeds have the same description. -/
theorem large_iff {b : ℕ} (h : large b) : Shield b ↔ requested b := by
  constructor
  · intro sh
    cases sh with
    | seed _ menu =>
      rcases menu with hit|⟨a,cheap,edge⟩
      · exact direct hit h
      obtain ⟨t,e,p⟩ := incoming edge h
      exact ⟨t,e,p ▸ cheap⟩
    | next _ step =>
      have phase := (HeavyLockShieldLinear.linear step).2.2
      unfold large at h
      rw [← Nat.mod_mod_of_dvd _ (by decide : 2304 ∣ 509607936),h] at phase
      exact ((by decide : 280260370 % 2304 ≠ 1234) phase).elim
  · rintro ⟨u,rfl,cheap⟩
    exact from_request cheap

theorem gate_iff (u : ℕ) : Shield (gate u) ↔ CheapSix (header u) := by
  refine ⟨fun sh => ?_,from_request⟩
  obtain ⟨v,eq,cheap⟩ := (large_iff (widen (gate_chart u))).mp sh
  have h : u=v := by unfold gate at eq; omega
  exact h.symm ▸ cheap

theorem address (e n : ℕ) : nb e n = gate (244+64*e+192*n) := by
  unfold nb gate
  ring

/-- Includes both neighbours, the direct ray, and every nonnegative shift. -/
theorem shield_iff (e n : ℕ) : Shield (nb e n) ↔ CheapSix (caller e n) := by
  rw [address]
  exact gate_iff _

theorem source_request {h : ℕ} (src : Source h) (chart : parent h % 18345885696 = 280260370) :
    requested (parent h) := by
  apply (large_iff (widen chart)).mp
  exact Classical.byContradiction fun no => Ray40ChartClassSource.not_source chart no src

theorem source_caller {h e n : ℕ} (src : Source h) (eq : parent h = nb e n) :
    CheapSix (caller e n) := by
  apply (shield_iff e n).mp
  rw [← eq]
  exact Classical.byContradiction fun no =>
    Ray40ChartClassSource.neighbour_not_source (e:=e) (n:=n) eq no src

#print axioms widen
#print axioms gate_chart
#print axioms direct_gate
#print axioms direct
#print axioms incoming
#print axioms from_request
#print axioms large_iff
#print axioms gate_iff
#print axioms address
#print axioms shield_iff
#print axioms source_request
#print axioms source_caller
end CollatzConjecture.Row314NeighbourShield
