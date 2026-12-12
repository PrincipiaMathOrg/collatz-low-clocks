import Collatz.Community.Ledger.Row314CompFiveChartSixData0
import Collatz.Community.Ledger.Row314CompFiveChartSixData1
import Collatz.Community.Ledger.Row314CompFiveChartSixData2
import Collatz.Community.Ledger.Row314CompFiveChartSixData3

namespace CollatzConjecture.Row314CompFiveChartSix
open Row314OwnTwoPaths (Leaf BuyOne)
open ThreeHeightSixGateCertificates (value)

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 10000

def book : List Leaf := page0 ++ page1 ++ page2 ++ page3 ++ page4 ++ page5 ++ page6 ++ page7 ++ page8

private theorem checked_leaf {l : Leaf} (mem : l ∈ book) : Checked l := by
  apply of_decide_eq_true
  apply List.all_eq_true.mp ?_ l mem
  simp only [book, List.all_append, Bool.true_and, page0_checked, page1_checked, page2_checked, page3_checked, page4_checked, page5_checked, page6_checked, page7_checked, page8_checked]

private inductive Partition where
  | leaf (index : ℕ)
  | binary (low high : Partition)
  | ternary (low middle high : Partition)

private def Partition.valid : Partition → ℕ → ℕ → Bool
  | .leaf i, a, p =>
    match book[i]? with
    | some l => decide (l.period ∣ 18*p ∧ (13+18*a)%l.period = l.seed)
    | none => false
  | .binary low high, a, p =>
    low.valid a (2*p) && high.valid (a+p) (2*p)
  | .ternary low middle high, a, p =>
    (low.valid a (3*p) && middle.valid (a+p) (3*p)) &&
      high.valid (a+2*p) (3*p)

private def certificate : Partition := (.binary (.ternary (.leaf 0) (.binary (.leaf 1) (.leaf 2)) (.binary (.binary (.leaf 3) (.ternary (.leaf 4) (.ternary (.leaf 5) (.leaf 6) (.leaf 7)) (.ternary (.leaf 8) (.leaf 9) (.leaf 10)))) (.leaf 11))) (.binary (.binary (.ternary (.leaf 12) (.ternary (.leaf 13) (.binary (.binary (.leaf 14) (.leaf 15)) (.binary (.leaf 16) (.leaf 17))) (.leaf 18)) (.ternary (.ternary (.leaf 19) (.leaf 20) (.leaf 21)) (.ternary (.binary (.binary (.leaf 22) (.ternary (.ternary (.leaf 23) (.leaf 24) (.leaf 25)) (.ternary (.leaf 26) (.leaf 27) (.leaf 28)) (.ternary (.leaf 29) (.leaf 30) (.leaf 31)))) (.binary (.leaf 32) (.leaf 33))) (.binary (.ternary (.ternary (.leaf 34) (.leaf 35) (.leaf 36)) (.ternary (.leaf 37) (.leaf 38) (.binary (.binary (.binary (.leaf 39) (.leaf 40)) (.binary (.leaf 41) (.leaf 42))) (.binary (.binary (.leaf 43) (.leaf 44)) (.binary (.leaf 45) (.leaf 46))))) (.ternary (.leaf 47) (.leaf 48) (.leaf 49))) (.binary (.ternary (.ternary (.leaf 50) (.leaf 51) (.leaf 52)) (.ternary (.binary (.binary (.binary (.leaf 53) (.leaf 54)) (.binary (.leaf 55) (.leaf 56))) (.binary (.binary (.leaf 57) (.leaf 58)) (.binary (.leaf 59) (.leaf 60)))) (.leaf 61) (.leaf 62)) (.ternary (.leaf 63) (.leaf 64) (.leaf 65))) (.leaf 66))) (.leaf 67)) (.ternary (.leaf 68) (.leaf 69) (.binary (.binary (.leaf 70) (.leaf 71)) (.binary (.leaf 72) (.leaf 73)))))) (.ternary (.leaf 74) (.ternary (.binary (.leaf 75) (.leaf 76)) (.leaf 77) (.binary (.leaf 78) (.leaf 79))) (.ternary (.leaf 80) (.leaf 81) (.binary (.binary (.leaf 82) (.leaf 83)) (.binary (.leaf 84) (.leaf 85)))))) (.ternary (.ternary (.binary (.leaf 86) (.leaf 87)) (.leaf 88) (.leaf 89)) (.ternary (.leaf 90) (.leaf 91) (.leaf 92)) (.leaf 93))))

private theorem certificate_valid : certificate.valid 0 1 = true := by
  decide +kernel

private theorem split_index (a p k r : ℕ) :
    a+p*k = a+p*(k%r)+(r*p)*(k/r) := by
  calc
    _ = a+p*(k%r+r*(k/r)) :=
      congrArg (fun j : ℕ => a+p*j) (Nat.mod_add_div k r).symm
    _ = _ := by ring

private theorem Partition.sound {tree : Partition} {a p k : ℕ}
    (valid : tree.valid a p = true) :
    ∃ l ∈ book, (13+18*(a+p*k))%l.period = l.seed := by
  induction tree generalizing a p k with
  | leaf i =>
    unfold Partition.valid at valid
    cases eq : book[i]? with
    | none => simp [eq] at valid
    | some l =>
      rw [eq] at valid
      obtain ⟨⟨w,div⟩,phase⟩ := of_decide_eq_true valid
      refine ⟨l,List.mem_of_getElem? eq,?_⟩
      have add : 13+18*(a+p*k) = (13+18*a)+(18*p)*k := by ring
      rw [add,div,Nat.mul_assoc,Nat.add_mul_mod_self_left,phase]
  | binary lo hi ihLo ihHi =>
    obtain ⟨okLo,okHi⟩ := Bool.and_eq_true_iff.mp valid
    have eq := split_index a p k 2
    have phase : k%2=0 ∨ k%2=1 := by omega
    rcases phase with phase|phase
    · rw [eq,phase,Nat.mul_zero,Nat.add_zero]
      exact ihLo okLo
    · rw [eq,phase,Nat.mul_one]
      exact ihHi okHi
  | ternary lo mid hi ihLo ihMid ihHi =>
    obtain ⟨left,okHi⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨okLo,okMid⟩ := Bool.and_eq_true_iff.mp left
    have eq := split_index a p k 3
    have phase : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases phase with phase|phase|phase
    · rw [eq,phase,Nat.mul_zero,Nat.add_zero]
      exact ihLo okLo
    · rw [eq,phase,Nat.mul_one]
      exact ihMid okMid
    · rw [eq,phase,Nat.mul_comm p 2]
      exact ihHi okHi

/-- Every index in the sixth companion-five chart selects a validated leaf. -/
theorem select (u : ℕ) : ∃ l ∈ book, (13+18*u)%l.period = l.seed := by
  simpa only [one_mul,zero_add] using Partition.sound (k:=u) certificate_valid

/-- The whole chart uses only protected-safe own-height-one payments. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%9=6) (buy : BuyOne cap P (2098+2304*t)) :
    P (2098+2304*t) ↔ P (9*(2098+2304*t)-1) := by
  obtain ⟨l,mem,address⟩ := select (t/9)
  have h : 1+2*t = 13+18*(t/9) := by omega
  rw [← h] at address
  let k := (1+2*t)/l.period
  have addr : l.seed+l.period*k=1+2*t := by
    simpa only [address,k] using Nat.mod_add_div (1+2*t) l.period
  have physical : value l.source k = 2098+2304*t := by
    unfold value Leaf.source
    change 946+1152*l.seed+(1152*l.period)*k=_
    calc
      _ = 946+1152*(l.seed+l.period*k) := by ring
      _ = _ := by rw [addr]; ring
  rw [←physical] at buy ⊢
  exact Leaf.payOne inv (checked_leaf mem).1 (checked_leaf mem).2 k buy

#print axioms pay

end CollatzConjecture.Row314CompFiveChartSix
