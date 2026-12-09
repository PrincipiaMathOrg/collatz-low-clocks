import Collatz.Community.Ledger.TriplingClockThirteenDepthZeroPhaseThreeResidual
namespace CollatzConjecture.TriplingClockThirteenResidualCrestReturn
open TriplingClockThirteenDepthZeroPhaseThreeResidual
set_option maxHeartbeats 1000000
section Crest
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))

include hp
private theorem half (n : ℕ) : P (2*n) ↔ P n := by
  simpa [shortcutStep,Nat.even_iff] using hp (2*n)

private theorem odd (n : ℕ) : P (2*n+1) ↔ P (3*n+2) := by
  have e : ¬ Even (2*n+1) := by simp
  simpa [shortcutStep,e,show (3*(2*n+1)+1)/2=3*n+2 by omega] using hp (2*n+1)

private theorem runOdd (r v : ℕ) (pos : 0<v) : P (2^r*v-1) ↔ P (3^r*v-1) := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    have h : 0<2^r*v := Nat.mul_pos (by positivity) pos
    have a := odd hp (2^r*v-1)
    have b := ih (3*v) (by omega)
    rw [show 2^(r+1)*v=2*(2^r*v) by rw [pow_succ]; ring,
        show 3^(r+1)*v=3^r*(3*v) by rw [pow_succ]; ring]
    rw [show 2^r*(3*v)=3*(2^r*v) by ring] at b
    exact (by convert a using 2 <;> omega : P (2*(2^r*v)-1) ↔ P (3*(2^r*v)-1)).trans b

end Crest

def crestResidualIndex13 (j : ℕ) := 3015671397721735913997+4786794979138807529472*j
def crestResidualX13 (j : ℕ) := 39571640080904618663477248+62812323716259432401731584*j

/-- The site immediately below the missing dyadic level has a seven-edge ordinary route. -/
theorem triplingClockThirteenResidualHalfMinusOnePaid {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (crestResidualX13 j/2-1) ↔ P 1 := by
  have s0 := hp (39571640080904618663477246+62812323716259432401731584*j)
  rw [show shortcutStep (39571640080904618663477246+62812323716259432401731584*j)=19785820040452309331738623+31406161858129716200865792*j by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s0
  have s1 := hp (26381093387269745775651497+41874882477506288267821056*j)
  rw [show shortcutStep (26381093387269745775651497+41874882477506288267821056*j)=39571640080904618663477246+62812323716259432401731584*j by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s1
  have s2 := hp (17587395591513163850434331+27916588318337525511880704*j)
  rw [show shortcutStep (17587395591513163850434331+27916588318337525511880704*j)=26381093387269745775651497+41874882477506288267821056*j by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s2
  have s3 := hp (11724930394342109233622887+18611058878891683674587136*j)
  rw [show shortcutStep (11724930394342109233622887+18611058878891683674587136*j)=17587395591513163850434331+27916588318337525511880704*j by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s3
  have s4 := hp (23449860788684218467245774+37222117757783367349174272*j)
  rw [show shortcutStep (23449860788684218467245774+37222117757783367349174272*j)=11724930394342109233622887+18611058878891683674587136*j by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s4
  have s5 := hp (15633240525789478978163849+24814745171855578232782848*j)
  rw [show shortcutStep (15633240525789478978163849+24814745171855578232782848*j)=23449860788684218467245774+37222117757783367349174272*j by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s5
  have s6 := hp (10422160350526319318775899+16543163447903718821855232*j)
  rw [show shortcutStep (10422160350526319318775899+16543163447903718821855232*j)=15633240525789478978163849+24814745171855578232782848*j by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s6
  have paid := TriplingInitialInterval38.initial_interval hp hw below (n:=10422160350526319318775899+16543163447903718821855232*j)
    (by omega) ((show 38*(10422160350526319318775899+16543163447903718821855232*j)<residualParent13 j by unfold residualParent13; omega).trans_le
    ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  rw [show crestResidualX13 j/2-1=19785820040452309331738623+31406161858129716200865792*j by unfold crestResidualX13; omega]
  exact s0.symm.trans (s1.symm.trans (s2.symm.trans (s3.symm.trans (s4.symm.trans (s5.symm.trans (s6.symm.trans (paid)))))))

/-- At every crest depth the precrest half and the target coalesce when the
smaller crest centre is 3 modulo 4. Only the original below hypothesis is used. -/
theorem triplingClockThirteenResidualOddCrestHalfReturn {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (j r m : ℕ) (factor : crestResidualX13 j = 2^(r+1)*m)
    (crest : (3^r*m)%4=3)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have e : residualParent13 j = 96787+147456*(crestResidualIndex13 j) := by
    unfold residualParent13 crestResidualIndex13; omega
  have p := triplingClockThirteenDepthZeroPhaseThreeSingleLabel hp hw (crestResidualIndex13 j)
    (by rwa [←e])
  rw [←e] at p
  apply p.mpr
  have target : 27*(319+486*crestResidualIndex13 j) = crestResidualX13 j-1 := by
    unfold crestResidualX13 crestResidualIndex13; omega
  rw [target]
  have pos : 0 < m := by
    by_contra! h
    have hm : m=0 := by omega
    simp [hm] at crest
  have lhs := runOdd hp r m pos
  have rhs := runOdd hp (r+1) m pos
  rw [←factor] at rhs
  have h : crestResidualX13 j=2*(2^r*m) := by rw [factor,pow_succ]; ring
  have paid := triplingClockThirteenResidualHalfMinusOnePaid hp hw j below
  rw [h, Nat.mul_div_cancel_left _ (by decide : 0<2)] at paid
  let t := 3^r*m/4
  have ht : 3^r*m=4*t+3 := by dsimp [t]; omega
  have join : P (3^(r+1)*m-1) ↔ P (3^r*m-1) := by
    rw [show 3^(r+1)*m=3*(3^r*m) by rw [pow_succ]; ring,ht]
    rw [show 3*(4*t+3)-1=2*(2*(3*t+2)) by omega,show 4*t+3-1=2*(2*t+1) by omega]
    exact (half hp _).trans ((half hp _).trans ((odd hp t).symm.trans (half hp _).symm))
  exact rhs.trans (join.trans (lhs.symm.trans paid))

#print axioms triplingClockThirteenResidualHalfMinusOnePaid
#print axioms triplingClockThirteenResidualOddCrestHalfReturn
end CollatzConjecture.TriplingClockThirteenResidualCrestReturn
