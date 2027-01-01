import Collatz.Community.Ledger.OldSiblingHole

/-! Every new second-sibling source escapes the whole old sibling scheme
below2^71. No trajectory/residue cover certificate or convergence base.
The modular identities are inductive arithmetic; s=0,1,2,>=3 are
structural valuation cases. GPT-6.1-Sol, C8 assisting C9/C7/C4. -/
namespace CollatzConjecture.SecondSiblingSeparation
open OldSiblingHole BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem root_data (n r : ℕ) (hr : r ≤ 22)
    (hc9 : (2*(3*n+1))%9=2)
    (h81 : (2*(3*n+1)*4^r+1)%81=0) :
    ∃ k : ℕ, k ≤ 7 ∧ r=3*k+1 ∧
      (((2*(3*n+1))%81)*((4+9*k)%81)%81+1)%81=0 := by
  have he9 := Nat.mod_mod_of_dvd (2*(3*n+1)*4^r+1) (by norm_num : 9∣81)
  have h9 : (2*(3*n+1)*4^r+1)%9=0 := by rw [h81] at he9; omega
  rw [Nat.add_mod,Nat.mul_mod,hc9,four_pow_mod_nine] at h9
  norm_num only [Nat.reduceMod] at h9
  have hrmod : r%3=1 := by omega
  let k := r/3
  have hkr : r=3*k+1 := by dsimp [k]; omega
  have hk : k ≤ 7 := by omega
  rw [Nat.add_mod,Nat.mul_mod,hkr,four_pow_block_mod81] at h81
  norm_num only [Nat.reduceMod] at h81
  exact ⟨k,hk,hkr,h81⟩

private theorem second_phase_remainder (n u : ℕ)
    (hsource : 16*n+3=81*u) (hnew : (64*u+1)%81=0) :
    (32768*n+10923)%6561=2187 := by
  omega

private theorem later_phase_remainder (n : ℕ) (hn : n%243=15) :
    (32768*n+10923)%243=162 := by
  omega

/-- The full independent-prefix second-sibling family avoids every old
integral smaller sibling donor, not just a selected depth or catalogue. -/
theorem family_outside_all_old (n s p u v : ℕ) (hn : n<2^71)
    (hp : 5 ≤ p) (hsource : 16*n+3=3^(s+2)*u)
    (hb : 3^(p-1)*v=4^(s+1)*u+1) : ¬OldCovered n := by
  have hsrcpow : (3:ℕ)^2∣3^(s+2) := pow_dvd_pow 3 (by omega)
  norm_num at hsrcpow
  have hsrc9 : (9:ℕ)∣16*n+3 := by
    rw [hsource]
    exact dvd_mul_of_dvd_left hsrcpow u
  have hsrczero := Nat.mod_eq_zero_of_dvd hsrc9
  have hn9 : n%9=6 := by omega
  have hnewpow : (3:ℕ)^4∣3^(p-1) := pow_dvd_pow 3 (by omega)
  norm_num at hnewpow
  have hnew81 : (81:ℕ)∣4^(s+1)*u+1 := by
    rw [←hb]
    exact dvd_mul_of_dvd_left hnewpow v
  rintro ⟨r,a,w,ha,hw,hbw,hs⟩
  have hbalance : 3^(a+1)*w=2*4^r*(3*n+1)+1 := by
    calc
      _ = 3*(3^a*w) := by rw [pow_succ]; ring
      _ = 3*(2*(4^r*n+(4^r-1)/3)+1) := by rw [hbw]
      _ = _ := sibling_balance n r
  obtain ⟨ha70,hr22,hsize⟩ := parameters n r a w hw hn hbalance hs
  by_cases hr0 : r=0
  · subst r
    have hpow : (3:ℕ)^2∣3^(a+1) := pow_dvd_pow 3 (by omega)
    norm_num at hpow
    have hd : (9:ℕ)∣3^(a+1)*w := dvd_mul_of_dvd_left hpow w
    rw [hbalance] at hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    norm_num at hz
    omega
  · have h34 : (3:ℕ)^a ≤ 4^a := Nat.pow_le_pow_left (by omega) a
    have h42 : (4:ℕ)^a=2^(2*a) := by
      calc
        _ = ((2:ℕ)^2)^a := by norm_num
        _ = _ := by rw [pow_mul]
    rw [h42] at h34
    have hstrict : a+2*r+1<2*a := by
      by_contra hnot
      have hp2 : (2:ℕ)^(2*a) ≤ 2^(a+2*r+1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have ha4 : 4 ≤ a := by omega
    have hpow : (3:ℕ)^5∣3^(a+1) := pow_dvd_pow 3 (by omega)
    norm_num at hpow
    have hd : (243:ℕ)∣3^(a+1)*w := dvd_mul_of_dvd_left hpow w
    rw [hbalance] at hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    have hcomm : 2*4^r*(3*n+1)+1=2*(3*n+1)*4^r+1 := by ring
    rw [hcomm] at hz
    have he81 := Nat.mod_mod_of_dvd (2*(3*n+1)*4^r+1) (by norm_num : 81∣243)
    have h81 : (2*(3*n+1)*4^r+1)%81=0 := by rw [hz] at he81; omega
    have hc9 : (2*(3*n+1))%9=2 := by omega
    obtain ⟨k,hk,hkr,hroot⟩ := root_data n r hr22 hc9 h81
    by_cases hs0 : s=0
    · subst s
      norm_num at hsource hnew81
      have hnewzero := Nat.mod_eq_zero_of_dvd hnew81
      have hn81 : n%81=6 := by omega
      have hc81 : (2*(3*n+1))%81=38 := by omega
      rw [hc81] at hroot
      have hk5 : k=5 := by omega
      have hr16 : r=16 := by omega
      have hc243 : (2*(3*n+1))%243=38 := by omega
      rw [hr16,Nat.add_mod,Nat.mul_mod,hc243] at hz
      norm_num at hz
    · by_cases hs1 : s=1
      · subst s
        norm_num at hsource hnew81
        have hnewzero := Nat.mod_eq_zero_of_dvd hnew81
        have hn81 : n%81=69 := by omega
        have hc81 : (2*(3*n+1))%81=11 := by omega
        rw [hc81] at hroot
        have hk2 : k=2 := by omega
        have hr7 : r=7 := by omega
        have hc243 : (2*(3*n+1))%243=173 := by omega
        rw [hr7,Nat.add_mod,Nat.mul_mod,hc243] at hz
        norm_num at hz
      · have hpow81 : (3:ℕ)^4∣3^(s+2) := pow_dvd_pow 3 (by omega)
        norm_num at hpow81
        have hd81 : (81:ℕ)∣16*n+3 := by
          rw [hsource]
          exact dvd_mul_of_dvd_left hpow81 u
        have hz81 := Nat.mod_eq_zero_of_dvd hd81
        have hn81 : n%81=15 := by omega
        have hc81 : (2*(3*n+1))%81=11 := by omega
        rw [hc81] at hroot
        have hk2 : k=2 := by omega
        have hr7 : r=7 := by omega
        have ha16 : 16 ≤ a := by omega
        have hF : 3^a*w=32768*n+10923 := by
          calc
            _ = 2*(4^7*n+(4^7-1)/3)+1 := by simpa only [hr7] using hbw
            _ = _ := by norm_num <;> ring
        by_cases hs2 : s=2
        · subst s
          norm_num at hsource hnew81
          have hnewzero := Nat.mod_eq_zero_of_dvd hnew81
          have hrem := second_phase_remainder n u hsource hnewzero
          have hpow8 : (3:ℕ)^8∣3^a := pow_dvd_pow 3 (by omega)
          norm_num at hpow8
          have hd8 : (6561:ℕ)∣3^a*w := dvd_mul_of_dvd_left hpow8 w
          rw [hF] at hd8
          have hz8 := Nat.mod_eq_zero_of_dvd hd8
          rw [hrem] at hz8
          norm_num at hz8
        · have hpow243 : (3:ℕ)^5∣3^(s+2) := pow_dvd_pow 3 (by omega)
          norm_num at hpow243
          have hd243 : (243:ℕ)∣16*n+3 := by
            rw [hsource]
            exact dvd_mul_of_dvd_left hpow243 u
          have hz243 := Nat.mod_eq_zero_of_dvd hd243
          have hn243 : n%243=15 := by omega
          have hpow5 : (3:ℕ)^5∣3^a := pow_dvd_pow 3 (by omega)
          norm_num at hpow5
          have hd5 : (243:ℕ)∣3^a*w := dvd_mul_of_dvd_left hpow5 w
          rw [hF] at hd5
          have hz5 := Nat.mod_eq_zero_of_dvd hd5
          rw [later_phase_remainder n hn243] at hz5
          norm_num at hz5

theorem protected_23825_outside (t : ℕ)
    (hn : protectedSource (23825+39366*t)<2^71) :
    ¬OldCovered (protectedSource (23825+39366*t)) := by
  let n := protectedSource (23825+39366*t)
  let u := (16*n+3)/9
  let v := (4*u+1)/2187
  have hnmod : n%19683=11994 := by dsimp [n,protectedSource]; omega
  have hnu : 16*n+3=9*u := by dsimp [u]; omega
  have humod : u%2187=1640 := by dsimp [u]; omega
  have hb : 2187*v=4*u+1 := by dsimp [v]; omega
  exact family_outside_all_old n 0 8 u v hn (by omega)
    (by simpa using hnu) (by simpa using hb)

#print axioms family_outside_all_old
#print axioms protected_23825_outside
end CollatzConjecture.SecondSiblingSeparation
