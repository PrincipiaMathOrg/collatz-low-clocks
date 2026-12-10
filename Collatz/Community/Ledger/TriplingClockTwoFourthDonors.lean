import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingClockThreeSixthClassification

namespace CollatzConjecture.TriplingClockTwoFourthDonors
open TriplingChargedClassRank (Free rank)
open TriplingClockThreeSixthClassification (baseBanned)

abbrev sixthBanned := (4608,2368)::(4608,3520)::baseBanned
abbrev thirdSixthBanned := (9216,4672)::sixthBanned

/-- On the progression 62 modulo 64 only the two named ternary charges may intervene. -/
def Checked (bl : List (ℕ × ℕ)) : Bool :=
  bl.all (fun c => (c==(4782969,1) || c==(4782969,4782952)) ||
    TriplingIntervalChargedExcept.avoids (62,64) c.1 c.2)

theorem checked_base : Checked baseBanned=true := by decide +kernel
theorem checked_sixth : Checked sixthBanned=true := by decide +kernel
theorem checked_third_sixth : Checked thirdSixthBanned=true := by decide +kernel

def OffPoles (n : ℕ) : Prop := n%4782969≠1 ∧ n%4782969≠4782952

theorem raw {bl : List (ℕ × ℕ)} (checked : Checked bl=true) {n : ℕ}
    (res : n%64=62) (off : OffPoles n) : rank bl n=n := by
  apply TriplingChargedClassRank.rank_free
  intro c hc
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked c hc) with tr | safe
  · rcases Bool.or_eq_true_iff.mp tr with h|h
    · cases (beq_iff_eq.mp h); exact off.1
    · cases (beq_iff_eq.mp h); exact off.2
  · have h:=TriplingIntervalChargedExcept.avoids_sound safe (n/64)
    change (62+64*(n/64))%c.1≠c.2 at h
    rwa [show 62+64*(n/64)=n by omega] at h

/-- Gate 4z−2 compares the two signed labels at every positive even z. -/
theorem transfer {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) {z : ℕ}
    (pos : 0<z) (even : z%2=0)
    (gate : P (4*z-2) ↔ P (9*(4*z-2)-1)) : P (2*z-1) ↔ P (9*z-5) := by
  have edge {x y : ℕ} (h : shortcutStep x=y) : P x↔P y := h ▸ hp x
  have a : P (4*z-2) ↔ P (2*z-1) := edge (by unfold shortcutStep; split <;> simp only [Nat.even_iff] at * <;> omega)
  have b : P (9*(4*z-2)-1) ↔ P (54*z-28) := edge (by unfold shortcutStep; split <;> simp only [Nat.even_iff] at * <;> omega)
  have c : P (54*z-28) ↔ P (27*z-14) := edge (by unfold shortcutStep; split <;> simp only [Nat.even_iff] at * <;> omega)
  have d : P (27*z-14) ↔ P ((27*z-14)/2) := edge (by unfold shortcutStep; split <;> simp only [Nat.even_iff] at *; omega)
  have e : P (9*z-5) ↔ P ((27*z-14)/2) := edge (by unfold shortcutStep; split <;> simp only [Nat.even_iff] at * <;> omega)
  exact a.symm.trans (gate.trans (b.trans (c.trans (d.trans e.symm))))

/-- The two gate prices cannot simultaneously hit a ternary charge. -/
theorem available {t : ℕ} (pos : 0<t) : OffPoles (3*t-2) ∨ OffPoles (12*t-2) := by
  let c := 3*t-2
  change OffPoles c ∨ _
  by_cases h : OffPoles c
  · exact Or.inl h
  right
  have residue : c%4782969=1 ∨ c%4782969=4782952 := by unfold OffPoles at h; tauto
  have formula : 12*t-2=4*c+6 := by dsimp only [c]; omega
  unfold OffPoles
  rw [formula, Nat.add_mod, Nat.mul_mod]
  rcases residue with h|h <;> rw [h] <;> decide

/-- On the physical trit, only the positive charge can hit the smaller gate and
only the negative charge can hit the larger gate. -/
theorem physical_poles {t : ℕ} (trit : t%9=1) :
    (OffPoles (3*t-2) ↔ (3*t-2)%4782969≠1) ∧
    (OffPoles (12*t-2) ↔ (12*t-2)%4782969≠4782952) := by
  have lower : (3*t-2)%27=1 := by omega
  have upper : (12*t-2)%27=10 := by omega
  have reduce (x : ℕ) : (x%4782969)%27=x%27 := Nat.mod_mod_of_dvd _ (by decide)
  have h1 := reduce (3*t-2)
  have h2 := reduce (12*t-2)
  unfold OffPoles
  constructor
  · exact ⟨And.left, fun off => ⟨off,by intro bad; rw [bad,lower] at h1; contradiction⟩⟩
  · exact ⟨And.right, fun off => ⟨by intro bad; rw [bad,upper] at h2; contradiction,off⟩⟩

/-- Both conditional comparisons and the resulting unconditional choice at the original parent. -/
theorem menu {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    {bl : List (ℕ × ℕ)} (checked : Checked bl=true) {t : ℕ} (trit : t%9=1) (deep : 64∣t)
    (below : TriplingAgreementBelowWith (rank bl) P (16*t-6)) :
    (OffPoles (3*t-2) → (P (2*(3*t/4)-1) ↔ P (9*(3*t/4)-5))) ∧
    (OffPoles (12*t-2) → (P (6*t-1) ↔ P (27*t-5))) ∧
    ((P (2*(3*t/4)-1) ↔ P (9*(3*t/4)-5)) ∨ (P (6*t-1) ↔ P (27*t-5))) := by
  have floor : 16*t-6 ≤ rank bl (16*t-6) := by unfold TriplingChargedClassRank.rank;split <;> omega
  have buy (c : ℕ) (pos : 0<c) (ad : c%9=1) (res : c%64=62) (lt : c<16*t-6) (off : OffPoles c) :=
    below c pos ad ((raw checked res off).le.trans_lt (lt.trans_le floor))
  have small (off : OffPoles (3*t-2)) := transfer hp (z:=3*t/4) (by omega) (by omega)
    (by rw [show 4*(3*t/4)-2=3*t-2 by omega]; exact buy _ (by omega) (by omega) (by omega) (by omega) off)
  have large (off : OffPoles (12*t-2)) : P (6*t-1) ↔ P (27*t-5) := by
    simpa only [←Nat.mul_assoc] using transfer hp (z:=3*t) (by omega) (by omega)
      (by rw [show 4*(3*t)-2=12*t-2 by omega]; exact buy _ (by omega) (by omega) (by omega) (by omega) off)
  exact ⟨small,large,(available (t:=t) (by omega)).imp small large⟩

/-- With t=64s and s=1+9k, the third gate is 48s−2=46+432k. -/
def ThirdChecked (bl : List (ℕ × ℕ)) : Bool := TriplingChargedClassRank.permit bl (46,432)

theorem third_base : ThirdChecked baseBanned=true := by decide +kernel
theorem third_sixth : ThirdChecked sixthBanned=true := by decide +kernel
theorem third_third_sixth : ThirdChecked thirdSixthBanned=true := by decide +kernel

/-- The third signed upper label is always funded at the original parent. -/
theorem paid_third {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    {bl : List (ℕ × ℕ)} (checked : ThirdChecked bl=true) {s : ℕ} (trit : s%9=1)
    (below : TriplingAgreementBelowWith (rank bl) P (16*(64*s)-6))
    (interval : ∀n, 0<n → 38*n<rank bl (16*(64*s)-6) → (P n↔P 1)) :
    P (108*s-5) ↔ P 1 := by
  have floor : 16*(64*s)-6 ≤ rank bl (16*(64*s)-6) := by
    unfold TriplingChargedClassRank.rank; split <;> omega
  have free := TriplingChargedClassRank.permit_free (x:=(46,432)) checked (s/9)
  change Free bl (46+432*(s/9)) at free
  rw [show 46+432*(s/9)=48*s-2 by omega] at free
  have gate := below (48*s-2) (by omega) (by omega)
    ((TriplingChargedClassRank.rank_free free).le.trans_lt
      ((by omega : 48*s-2<16*(64*s)-6).trans_le floor))
  have compare := transfer hp (z:=12*s) (by omega) (by omega) (by simpa only [←Nat.mul_assoc] using gate)
  have low := interval (24*s-1) (by omega) ((by omega : 38*(24*s-1)<16*(64*s)-6).trans_le floor)
  have labels : P (24*s-1) ↔ P (108*s-5) := by simpa only [←Nat.mul_assoc] using compare
  exact labels.symm.trans low

#print axioms checked_base
#print axioms checked_sixth
#print axioms checked_third_sixth
#print axioms raw
#print axioms transfer
#print axioms available
#print axioms physical_poles
#print axioms menu
#print axioms third_base
#print axioms third_sixth
#print axioms third_third_sixth
#print axioms paid_third
end CollatzConjecture.TriplingClockTwoFourthDonors
