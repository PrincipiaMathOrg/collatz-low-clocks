import Collatz.Community.Ledger.NineteenGains
import Collatz.Community.Ledger.NearNeighborDescent
import Collatz.Community.Ledger.LongVisitorDetour
import Collatz.Community.Ledger.LinkedClockOrder

/-!
Any strict gain loss at a low reciprocal sum yields an actual smaller
visitor at the same endpoint for n ≡ -1 mod 128. The competing clock
is unrestricted. The local affine interval is open at offset 28.
-/
namespace CollatzConjecture.ArbitraryClockTransfer
open Function Finset CommonContinuation ExactArrival ReciprocalGainTransfer
open ParityGainSum NearNeighborDescent RivalReciprocal
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

theorem last_five (v : ℕ) : shortcutStep^[5] (64*v+23) = 54*v+20 := by
  rw [show 64*v+23=2*(32*v+11)+1 by ring,iterate_succ_apply,odd,
    show 3*(32*v+11)+2=16*(6*v+2)+3 by ring,NearNeighborDescent.four]
  ring

theorem last_seven (v : ℕ) : shortcutStep^[7] (128*v+15) = 81*v+10 := by
  rw [show 128*v+15=2*(64*v+7)+1 by ring,iterate_succ_apply,odd,
    show 3*(64*v+7)+2=64*(3*v)+23 by ring,iterate_succ_apply',last_five,
    show 54*(3*v)+20=2*(81*v+10) by ring,even]

theorem interval28 {n m : ℕ} (hr : n%128=127) (hl : n < m) (hu : m < n+28) :
    ∃ d : ℕ, d ≤ 7 ∧ shortcutStep^[d] m < n := by
  by_cases ht : m < n+16
  · exact interval hr hl ht
  have hn : 127 ≤ n := by omega
  by_cases he : m%2=0
  · refine ⟨1,by norm_num,?_⟩
    rw [iterate_one,show m=2*(m/2) by omega,even]
    omega
  by_cases hf : m%4=1
  · refine ⟨2,by norm_num,?_⟩
    rw [show m=4*(m/4)+1 by omega,two]
    omega
  let v := n/128+1
  have hx : n+1=128*v := by dsimp [v]; omega
  have hb : m=n+16 ∨ m=n+20 ∨ m=n+24 := by omega
  rcases hb with h|h|h
  · refine ⟨7,by norm_num,?_⟩
    rw [show m=128*v+15 by omega,last_seven]
    omega
  · refine ⟨4,by norm_num,?_⟩
    rw [show m=16*(8*v+1)+3 by omega,NearNeighborDescent.four]
    omega
  · refine ⟨6,by norm_num,?_⟩
    rw [show m=64*(2*v)+23 by omega,iterate_succ_apply',last_five,
      show 54*(2*v)+20=2*(54*v+10) by ring,even]
    omega

theorem short {n h m j : ℕ} (hh : h ≤ j+1538) (hj : j ≤ h+1538)
    (hg : gain h n < gain j m) : gain h n * (1+1/25000) ≤ gain j m := by
  rw [gain_formula,gain_formula,div_lt_div_iff₀ (by positivity) (by positivity)] at hg
  have hp : 2^j*3^shortcutOddCount h n < (2:ℕ)^h*3^shortcutOddCount j m := by
    rw [mul_comm,mul_comm ((2:ℕ)^h)]
    exact_mod_cast hg
  have hd := ExactForkGain.gap hj hh hp
  have he : (25001:ℝ)*(2^j*3^shortcutOddCount h n) ≤ 25000*(2^h*3^shortcutOddCount j m) :=
    by exact_mod_cast hd
  rw [gain_formula,gain_formula,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

/-- Abstract transfer for a neighbourhood with a uniform drop property.
The gain comparison is exact and the endpoint stays fixed. -/
theorem transfer {n h m j B : ℕ}
    (hnear : ∀ y : ℕ, n < y → y < n+B → ∃ d : ℕ, d ≤ 7 ∧ shortcutStep^[d] y < n)
    (hh : h ≤ 1538) (hm : 0 < m)
    (hw : weight h n < 4*(B:ℝ)+29/10) (hs : weight h n < 4*(n:ℝ)/25000)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m) :
    ∃ d : ℕ, d ≤ 7 ∧ d ≤ j ∧ 0 < shortcutStep^[d] m ∧ shortcutStep^[d] m < n ∧
      shortcutStep^[h] n = shortcutStep^[j-d] (shortcutStep^[d] m) ∧
      gain h n < gain (j-d) (shortcutStep^[d] m) := by
  rcases lt_or_ge m n with hl|hl
  · exact ⟨0,by omega,by omega,hm,hl,by simpa using he,by simpa using hg⟩
  have hj : h+1538 < j := by
    by_contra! hle
    have hx := room hl he (by norm_num : (0:ℝ)<1/25000)
      (short (by omega) hle hg)
    linarith only [hs,hx]
  have hn := LongVisitorDetour.different (by omega) he hg
  have hv := NineteenGains.unavoidable m j (by omega)
  have ht : m < n+B := by
    have h := cheaper he hg
    exact_mod_cast (show (m:ℝ) < n+(B:ℝ) by linarith only [h,hw,hv])
  obtain ⟨d,hd,hd'⟩ := hnear m (lt_of_le_of_ne hl hn) ht
  obtain ⟨hp,heq,hgt⟩ := shorten hm (show d≤j by omega) hd' hl
  exact ⟨d,hd,by omega,hp,hd',he.trans heq.symm,hg.trans hgt⟩

theorem same_value {n h m j : ℕ} (hn : 2^20 ≤ n) (hr : n%128=127)
    (hh : h ≤ 1538) (hm : 0 < m) (hw : weight h n < 1149/10)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m) :
    ∃ d : ℕ, d ≤ 7 ∧ d ≤ j ∧ 0 < shortcutStep^[d] m ∧ shortcutStep^[d] m < n ∧
      shortcutStep^[h] n = shortcutStep^[j-d] (shortcutStep^[d] m) ∧
      gain h n < gain (j-d) (shortcutStep^[d] m) := by
  have hs : weight h n < 4*(n:ℝ)/25000 := by
    have ht : (2:ℝ)^20 ≤ n := by exact_mod_cast hn
    linarith only [hw,ht]
  apply transfer (B:=28) (fun _ a b => interval28 hr a b) hh hm _ hs he hg
  norm_num
  linarith only [hw]

theorem force {n h m j : ℕ} (hn : 2^20 ≤ n) (hr : n%128=127)
    (hh : h ≤ 1538) (hm : 0 < m) (hw : weight h n < 1149/10)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hg : gain h n < gain j m) :
    MeetsSmaller n := by
  obtain ⟨d,_,_,hp,hd,hv,_⟩ := same_value hn hr hh hm hw he hg
  by_contra hno
  exact (not_lt_of_ge (Linked.floor (show Linked n (shortcutStep^[d] m)
    from ⟨hp,h,j-d,hv⟩) hno)) hd

theorem wins {n H : ℕ} (hn : 2^20 ≤ n) (hr : n%128=127) (hh : H ≤ 1538)
    (hw : weight H n < 1149/10) (hno : ¬MeetsSmaller n) : Wins n H := by
  intro i hi m j hm he
  have hx : weight i n ≤ weight H n := sum_le_sum_of_subset_of_nonneg
    (range_mono hi) (fun t _ _ => (one_div_pos.mpr (gain_pos t n)).le)
  exact ⟨le_of_not_gt (fun hg => hno (force hn hr (hi.trans hh) hm (hx.trans_lt hw) he hg)),
    fun _ => (show Linked n m from ⟨hm,i,j,he⟩).floor hno⟩

#print axioms interval28
#print axioms transfer
#print axioms same_value
#print axioms force
#print axioms wins
end
end CollatzConjecture.ArbitraryClockTransfer
