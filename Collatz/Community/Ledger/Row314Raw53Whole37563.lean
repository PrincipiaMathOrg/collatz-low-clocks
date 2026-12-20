import Collatz.Community.Ledger.Row314Raw53Whole37563Page0
import Collatz.Community.Ledger.Row314Raw53Whole37563Page1
import Collatz.Community.Ledger.Row314Raw53Whole37563Page2
import Collatz.Community.Ledger.Row314Raw53Original6696

namespace CollatzConjecture.Row314Raw53Whole37563
open Row314RegisteredCarryCharts (buyer)
open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
set_option maxRecDepth 50000
set_option maxHeartbeats 1600000

private theorem parent37563_4782969 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (37563+4782969*k))) :
    ThreeLowPairRank.Q P (buyer (37563+4782969*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h | h | h
  · have eq : 37563+4782969*k = 37563+14348907*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart6 _ inv below
  · have eq : 37563+4782969*k = 4820532+14348907*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart7 _ inv below
  · have eq : 37563+4782969*k = 9603501+14348907*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart8 _ inv below

private theorem parent37563_1594323 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (37563+1594323*k))) :
    ThreeLowPairRank.Q P (buyer (37563+1594323*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h | h | h
  · have eq : 37563+1594323*k = 37563+4782969*(k/3) := by omega
    rw [eq] at below ⊢
    exact parent37563_4782969 _ inv below
  · have eq : 37563+1594323*k = 1631886+4782969*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart4 _ inv below
  · have eq : 37563+1594323*k = 3226209+4782969*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart5 _ inv below

private theorem parent37563_531441 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (37563+531441*k))) :
    ThreeLowPairRank.Q P (buyer (37563+531441*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h | h | h
  · have eq : 37563+531441*k = 37563+1594323*(k/3) := by omega
    rw [eq] at below ⊢
    exact parent37563_1594323 _ inv below
  · have eq : 37563+531441*k = 569004+1594323*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart2 _ inv below
  · have eq : 37563+531441*k = 1100445+1594323*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart3 _ inv below

theorem raw_original (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (37563+177147*k))) :
    ThreeLowPairRank.Q P (buyer (37563+177147*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h | h | h
  · have eq : 37563+177147*k = 37563+531441*(k/3) := by omega
    rw [eq] at below ⊢
    exact parent37563_531441 _ inv below
  · have eq : 37563+177147*k = 214710+531441*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart0 _ inv below
  · have eq : 37563+177147*k = 391857+531441*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart1 _ inv below

theorem original (g : Guard) (hg : g∈guards) (i : ℕ)
    (addr : (raw g.nativeRow i)%177147=37563) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  rw [same_buyer _ hg] at prior ⊢
  have eq : raw g.nativeRow i = 37563+177147*((raw g.nativeRow i)/177147) := by omega
  rw [eq] at prior ⊢
  exact raw_original _ inv prior

#print axioms raw_original
#print axioms original
end CollatzConjecture.Row314Raw53Whole37563
