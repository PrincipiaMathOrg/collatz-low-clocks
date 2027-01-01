import Collatz.Community.Ledger.OriginalTwoDonorRaw303
import Collatz.Community.Ledger.OriginalTwoDonorVariableRealization
import Collatz.Community.Ledger.ThreeOriginalPrices

namespace CollatzConjecture.OriginalRankShortTwoDonor303

open Function
open OriginalSinglePairReduction (Coupled Invariant upper)
open OriginalSignedWallExitIteration (Run grade)
open OriginalTwoDonorVariableBridge (callback contact upper_contact)
open TriplingNineStackedThree (rank weight tier)
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
open private clock from Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private source_phase from Collatz.Community.Ledger.OriginalTwoDonorRaw303

set_option exponentiation.threshold 1024
set_option maxHeartbeats 800000

private abbrev cap : ℕ := 351332391321952904864

private theorem ending_phase {Y : ℕ} (h : Y%16=15) : Y%8=7 := by omega

private theorem rank_cap (x : ℕ) : rank x ≤ cap*x := by
  have level : weight (tier x) ≤ weight 5 := by
    unfold tier
    split_ifs <;> decide
  unfold rank
  split
  · exact Nat.mul_le_mul_right _ (level.trans (by decide))
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)

private theorem shifted_price {L s v Y : ℕ}
    (coefficient : (2:ℕ)^27*cap*L ≤ 3^177)
    (margin : 0 < s) (shift : s ≤ L*v)
    (mass : 3^177*v = 2^27*Y+1) :
    cap*(L*v-s) < Y := by
  let m : ℕ := 2^27
  have scale : m*cap*(L*v) ≤ m*Y+1 := calc
    _ = (m*cap*L)*v := by ac_rfl
    _ ≤ 3^177*v := Nat.mul_le_mul_right _ coefficient
    _ = _ := mass
  have parts : m*cap*(L*v-s) + m*cap*s = m*cap*(L*v) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel shift]
  have gap : 1 < m*cap*s :=
    (by decide +kernel : 1 < m*cap).trans_le (Nat.le_mul_of_pos_right _ margin)
  apply Nat.lt_of_mul_lt_mul_left (a:=m)
  rw [← Nat.mul_assoc]
  clear mass coefficient shift margin
  omega

/-- Height 59 pays both donors strictly below the terminal value at the original
Three rank. Any positive raw run ending in this terminal cofactor can use them. -/
theorem close_coupled {n B Y v : ℕ} (run : Run (n+1) B Y)
    (coupling : Coupled B Y) (caller : rank B=B)
    (vp : 0<v) (mass : 3^177*v=2^27*Y+1) (ad : (2^177*v-1)%9=1)
    {P : ℕ → Prop} (hp : Invariant P) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (upper B) := by
  let U := 2^177*v-1
  let D := 3^118*v-1
  let H := callback 11 v
  have lower : OriginalPositiveCenterTwoBlock.Return 59 27 Y U D :=
    OriginalPositiveCenterTwoBlock.at_cofactor (by decide) vp mass ad
  have ularge : 1 < (2:ℕ)^177*v :=
    (by decide +kernel : 1 < (2:ℕ)^177).trans_le (Nat.le_mul_of_pos_right _ vp)
  have upr : 0<U := Nat.sub_pos_of_lt ularge
  have hfloor : 72 ≤ (2:ℕ)^165*(3^12*v) :=
    (by decide +kernel : 72 ≤ (2:ℕ)^165).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hform : H = (2^165*3^12)*v-71 := by
    dsimp only [H, callback]
    rw [Nat.mul_assoc]
  have hpos : 0<H := Nat.sub_pos_of_lt ((by decide : 71 < 72).trans_le hfloor)
  have had : H%9=1 := by
    have hm : H+71 = 2^165*(3^12*v) := Nat.sub_add_cancel ((by decide : 71≤72).trans hfloor)
    have div : 9 ∣ H+71 := hm ▸
      dvd_mul_of_dvd_right ((by decide : 9 ∣ (3:ℕ)^12).trans (dvd_mul_right _ v)) _
    clear hm mass hfloor ularge
    omega
  have paidU : cap*U<Y := shifted_price (L:=2^177) (s:=1) (by decide +kernel) (by decide)
    ularge.le mass
  have paidH : cap*H<Y := by
    rw [hform]
    exact shifted_price (L:=2^165*3^12) (s:=71) (by decide +kernel) (by decide)
      (by rw [Nat.mul_assoc]; exact (by decide : 71≤72).trans hfloor) mass
  have pU : rank U<rank B := caller.symm ▸
    (rank_cap U).trans_lt (paidU.trans_le run.le)
  have pH : rank H<rank B := caller.symm ▸
    (rank_cap H).trans_lt (paidH.trans_le run.le)
  have near : Y%8=7 := ending_phase run.last.2.2
  have terminal : shortcutStep^[195] H=shortcutStep^[3] (upper Y) :=
    contact (h:=11) vp mass near
  have residual : shortcutStep^[165] (upper H)=upper D :=
    upper_contact (h:=11) vp
  apply (coupling.agreement hp).mpr
  calc
    P Y ↔ P U := of_meet hp ⟨0,204,(clock lower).symm⟩
    _ ↔ P (upper U) := below U upr ad pU
    _ ↔ P (upper D) := of_meet hp ⟨177,0,lower.upper_arm⟩
    _ ↔ P (upper H) := of_meet hp ⟨0,165,residual.symm⟩
    _ ↔ P H := (below H hpos had pH).symm
    _ ↔ P (upper Y) := of_meet hp ⟨195,3,terminal⟩

/-- The height-59 terminal class pulls back at each prescribed positive
depth. The first parent modulus is 3^198. -/
theorem terminal_address (n : ℕ) : ∃ b<3^(19*(n+1)+179), b%27=10 ∧
    ∀ B, B ≡ b [MOD 3^(19*(n+1)+179)] →
      ∃ Y, Run (n+1) B Y ∧ grade Y=2 ∧
        ∃ v>0, 3^177*v=2^27*Y+1 ∧ (2^177*v-1)%9=1 := by
  obtain ⟨a, _, near, donor⟩ := OriginalPositiveCenterTwoBlock.address_class
    (m:=27) (n:=177) (H:=5) (b:=82) (by decide) (by decide)
  obtain ⟨b, small, pick⟩ :=
    OriginalSignedWallExitTerminalClass.address_class (n+1) 179 a
  have select (B : ℕ) (hit : B ≡ b [MOD 3^(19*(n+1)+179)]) :
      ∃ Y, Run (n+1) B Y ∧ Y ≡ a [MOD 3^179] :=
    (OriginalSignedWallExitTerminalClass.exact_iff (n:=n+1) (s:=179) (b:=a) (z:=B)).mp
      ((pick B).mpr hit)
  obtain ⟨_, initial, _⟩ := select b (Nat.ModEq.refl _)
  refine ⟨b, small, source_phase initial, ?_⟩
  intro B hit
  obtain ⟨Y, run, phase⟩ := select B hit
  obtain ⟨v, vp, mass, ad⟩ := donor Y phase
  have center : Y ≡ 1 [MOD 3^3] :=
    (((phase.of_dvd (pow_dvd_pow 3 (by decide : 5≤179))).trans near).of_dvd
      (by decide : 3^3 ∣ 3^5)).trans (by decide : 82 ≡ 1 [MOD 3^3])
  have terminal : grade Y=2 :=
    grade_of_class (s:=3) (by decide) (grade_centers (b:=1) (.inl rfl)) center
  exact ⟨Y, run, terminal, v, vp, mass, ad⟩

theorem short_address (n : ℕ) : ∃ b<3^(19*(n+1)+179), b%27=10 ∧
    ∀ B, B ≡ b [MOD 3^(19*(n+1)+179)] →
      ∃ Y, Run (n+1) B Y ∧ grade Y=2 ∧
        (Coupled B Y → rank B=B →
          ∀ P : ℕ → Prop, Invariant P → TriplingAgreementBelowWith rank P B →
            (P B ↔ P (upper B))) := by
  obtain ⟨b, small, phase, select⟩ := terminal_address n
  refine ⟨b, small, phase, ?_⟩
  intro B hit
  obtain ⟨Y, run, terminal, v, vp, mass, ad⟩ := select B hit
  exact ⟨Y, run, terminal,
    fun coupling caller _ hp below => close_coupled run coupling caller vp mass ad hp below⟩

theorem original_address (n : ℕ) : ∃ b<3^(19*(n+1)+179), b%27=10 ∧
    ∀ B, B%144=91 → B ≡ b [MOD 3^(19*(n+1)+179)] →
      grade B=19*(n+1)+2 ∧
      ∀ P : ℕ → Prop, Invariant P → TriplingAgreementBelowWith rank P B →
        (P B ↔ P (upper B)) := by
  obtain ⟨b, small, phase, select⟩ := short_address n
  refine ⟨b, small, phase, ?_⟩
  intro B row hit
  obtain ⟨Y, run, terminal, close⟩ := select B hit
  exact ⟨by simpa only [terminal] using run.grade_balance.symm,
    close (run.coupled (Or.inr (by omega)))
      (ThreeOriginalPrices.rank_bottom B (Or.inr (Or.inl row)))⟩

theorem cofinal_original (n f i₀ L : ℕ) :
    ∃ i>L, i ≡ i₀ [MOD 2^f] ∧ grade (91+144*i)=19*(n+1)+2 ∧
      ∀ P : ℕ → Prop, Invariant P → TriplingAgreementBelowWith rank P (91+144*i) →
        (P (91+144*i) ↔ P (upper (91+144*i))) := by
  obtain ⟨b, _, phase, pay⟩ := original_address n
  obtain ⟨i, big, binary, ternary⟩ :=
    OriginalTwoDonorRaw303.cofinal_index (s:=19*(n+1)+179) (b:=b) (by omega) f i₀ L
  exact ⟨i, big, binary, pay (91+144*i) (by omega) ternary⟩

#print axioms close_coupled
#print axioms terminal_address
#print axioms short_address
#print axioms original_address
#print axioms cofinal_original

end CollatzConjecture.OriginalRankShortTwoDonor303
