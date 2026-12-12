import Collatz.Community.Ledger.Zero81MarkedTransfers
namespace CollatzConjecture.Zero81TwoCheapHelpers
open Zero81HeightThreeCells Zero81RankPurchases TriplingNineStackedThree
open private cheap303_price from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private follow from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
def D (t : ℕ) := 18313291+18874368*t
def E (t : ℕ) := 814843+839808*t

private theorem safe (x : ℕ) (p : x%1152=1099 ∨ x%1152=379) : Safe x := by
  apply Zero81LiveClasses.safe_of_residue
  have rem:=Nat.mod_mod_of_dvd x (by decide : 1152∣9216)
  rintro h;rw [h] at rem;omega

theorem price (x : ℕ) (p : x%1152=1099 ∨ x%1152=379) : ThreeHeightSixRank.W x=81*x := by
  obtain ⟨m,nine⟩:=safe x p
  have row : x%144=91 := by omega
  have n64 : ¬64∣3*x-1 := by rintro ⟨i,e⟩;omega
  have n7 : ¬2^7∣3*x-1 := fun h=>n64 ((by decide : 64∣2^7).trans h)
  have n12 : ¬2^12∣3*x-1 := fun h=>n64 ((by decide : 64∣2^12).trans h)
  have n21 : ¬2^21∣3*x-1 := fun h=>n64 ((by decide : 64∣2^21).trans h)
  have h6 : ¬ThreeHeightSixGateCertificates.Height6 x := fun h=>n64 h.2.1
  have c7 : ThreeCompanionSevenRank.Cheap7 x := Or.inr (Or.inl ⟨row,n7,m,nine⟩)
  have deep : ThreeDeepShiftRank.Cheap x := Or.inr (Or.inl ⟨row,n7,m,nine⟩)
  delta ThreeHeightSixRank.W
  rw [ite_eq_left ⟨c7,h6⟩]
  delta ThreeCompanionSevenRank.W
  rw [ite_eq_left c7]
  delta ThreeDeepShiftRank.W
  rw [ite_eq_left deep]
  delta ThreeAllRowsDropRank.W
  rw [ite_eq_left (Or.inr (Or.inl ⟨row,n12,m,nine⟩))]
  let i:=x/144
  have e : x=91+144*i := by unfold i;omega
  have lo : ¬2^21∣272+432*i := by
    have eq : 272+432*i=3*x-1 := by omega
    rw [eq];exact n21
  have fee : i%8≠5 := by unfold i;omega
  rw [e] at m nine ⊢
  exact cheap303_price i lo m nine fee

theorem chain {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (d : P (D t)↔P (9*D t-1)) (e : P (E t)↔P (9*E t-1)) :
    P (241435+248832*t)↔P (9*(241435+248832*t)-1) := by
  have l:=follow inv t (241435,248832) (18313291,18874368) 0 11 (by decide +kernel)
  have m:=follow inv t (164819618,169869312) (7333586,7558272) 19 5 (by decide +kernel)
  have r:=follow inv t (814843,839808) (2172914,2239488) 0 3 (by decide +kernel)
  unfold MersenneFiveWords.val at l m r
  rw [show 9*D t-1=164819618+169869312*t by unfold D;omega] at d
  rw [show 9*E t-1=7333586+7558272*t by unfold E;omega] at e
  rw [show 9*(241435+248832*t)-1=2172914+2239488*t by omega]
  exact l.trans (d.trans (m.trans (e.symm.trans r)))

theorem paid {w : Cell} (ok : good w=true) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (n t : ℕ) (eq : C w n=241435+248832*t) (fit : D t<57*B w n)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B w n)) : P (B w n)↔P (9*B w n-1) := by
  have cap : 81*(57*B w n)≤ThreeHeightSixRank.W (B w n) := by rw [physical];exact Zero81MarkedTransfers.budget57 _
  have buy (x : ℕ) (phase : x%1152=1099 ∨ x%1152=379) (pos : 0<x) (lt : x<57*B w n) : P x↔P (9*x-1) := by
    apply below x pos (by omega);rw [price x phase];exact (Nat.mul_lt_mul_of_pos_left lt (by decide)).trans_le cap
  apply transfer ok inv n
  rw [eq]
  apply chain inv
  · exact buy _ (Or.inl (by unfold D;omega)) (by unfold D;omega) fit
  · have small : E t<D t := by unfold E D;omega
    exact buy _ (Or.inr (by unfold E;omega)) (by unfold E;omega) (small.trans fit)
#print axioms price
#print axioms chain
#print axioms paid
end CollatzConjecture.Zero81TwoCheapHelpers
