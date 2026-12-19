import Collatz.Community.Ledger.Row314Raw53Whole27299Page0
import Collatz.Community.Ledger.Row314Raw53Whole27299Page1
import Collatz.Community.Ledger.Row314Raw53Whole27299Page2
import Collatz.Community.Ledger.Row314Raw53Whole27299Page3
import Collatz.Community.Ledger.Row314Raw53Whole27299Page4
import Collatz.Community.Ledger.Row314Raw53Original6696

namespace CollatzConjecture.Row314Raw53Whole27299
open Function
open Row314DirectAffineCoupons (stock val)
open Row314Shared54Coupons (priced)
open Row314RegisteredCarryCharts (Chart FootEntry UsedEntry source buyer)
open Row314SignedCarryBuyer (Crest)
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000

open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)

private theorem arbitrary (x : ℕ) : Crest x 1 ∨ Crest x 3 := by
  obtain ⟨e,m,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have whole : Odd (3^e*m) := (Odd.pow (by decide)).mul odd
  have unit : 3^e*m%2=1 := Nat.odd_iff.mp whole
  have choice : 3^e*m % 4=1 ∨ 3^e*m % 4=3 := by omega
  rcases choice with left|right
  · exact Or.inl ⟨e,m,fac,Nat.odd_iff.mp odd,left⟩
  · exact Or.inr ⟨e,m,fac,Nat.odd_iff.mp odd,right⟩



private theorem branch922667924_1162261467positive (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (922667924+1162261467*k)-1)) 3) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (922667924+1162261467*k))) :
    ThreeLowPairRank.Q P (buyer (922667924+1162261467*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with choice | choice | choice
  · have eq : 922667924+1162261467*k = 922667924+3486784401*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart19 (k/3) inv below
  · have eq : 922667924+1162261467*k = 2084929391+3486784401*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart20 (k/3) inv below
  · have eq : 922667924+1162261467*k = 3247190858+3486784401*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart21 (k/3) inv below

private theorem branch147826946_387420489positive (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (147826946+387420489*k)-1)) 3) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (147826946+387420489*k))) :
    ThreeLowPairRank.Q P (buyer (147826946+387420489*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with choice | choice | choice
  · have eq : 147826946+387420489*k = 147826946+1162261467*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart17 (k/3) inv below
  · have eq : 147826946+387420489*k = 535247435+1162261467*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart18 (k/3) inv below
  · have eq : 147826946+387420489*k = 922667924+1162261467*(k/3) := by omega
    rw [eq] at below ⊢
    rw [eq] at hi
    exact branch922667924_1162261467positive (k/3) hi inv below

private theorem branch18686783_129140163positive (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (18686783+129140163*k)-1)) 3) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (18686783+129140163*k))) :
    ThreeLowPairRank.Q P (buyer (18686783+129140163*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with choice | choice | choice
  · have eq : 18686783+129140163*k = 18686783+387420489*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart15 (k/3) inv below
  · have eq : 18686783+129140163*k = 147826946+387420489*(k/3) := by omega
    rw [eq] at below ⊢
    rw [eq] at hi
    exact branch147826946_387420489positive (k/3) hi inv below
  · have eq : 18686783+129140163*k = 276967109+387420489*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart16 (k/3) inv below

private theorem branch18686783_43046721positive (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (18686783+43046721*k)-1)) 3) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (18686783+43046721*k))) :
    ThreeLowPairRank.Q P (buyer (18686783+43046721*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with choice | choice | choice
  · have eq : 18686783+43046721*k = 18686783+129140163*(k/3) := by omega
    rw [eq] at below ⊢
    rw [eq] at hi
    exact branch18686783_129140163positive (k/3) hi inv below
  · have eq : 18686783+43046721*k = 61733504+129140163*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart13 (k/3) inv below
  · have eq : 18686783+43046721*k = 104780225+129140163*(k/3) := by omega
    rw [eq] at below ⊢
    rw [eq] at hi
    exact chart14 (k/3) hi inv below

private theorem branch4337876_14348907positive (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (4337876+14348907*k)-1)) 3) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (4337876+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (4337876+14348907*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with choice | choice | choice
  · have eq : 4337876+14348907*k = 4337876+43046721*(k/3) := by omega
    rw [eq] at below ⊢
    rw [eq] at hi
    exact chart11 (k/3) hi inv below
  · have eq : 4337876+14348907*k = 18686783+43046721*(k/3) := by omega
    rw [eq] at below ⊢
    rw [eq] at hi
    exact branch18686783_43046721positive (k/3) hi inv below
  · have eq : 4337876+14348907*k = 33035690+43046721*(k/3) := by omega
    rw [eq] at below ⊢
    rw [eq] at hi
    exact chart12 (k/3) hi inv below

private theorem branch4337876_14348907 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (4337876+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (4337876+14348907*k)) := by
  rcases arbitrary (shortcutStep^[24] (9*val source (4337876+14348907*k)-1)) with low | high
  · exact chart8 k low inv below
  · exact branch4337876_14348907positive k high inv below

private theorem branch4337876_4782969 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (4337876+4782969*k))) :
    ThreeLowPairRank.Q P (buyer (4337876+4782969*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with choice | choice | choice
  · have eq : 4337876+4782969*k = 4337876+14348907*(k/3) := by omega
    rw [eq] at below ⊢
    exact branch4337876_14348907 (k/3) inv below
  · have eq : 4337876+4782969*k = 9120845+14348907*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart9 (k/3) inv below
  · have eq : 4337876+4782969*k = 13903814+14348907*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart10 (k/3) inv below

private theorem branch1149230_1594323 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1149230+1594323*k))) :
    ThreeLowPairRank.Q P (buyer (1149230+1594323*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with choice | choice | choice
  · have eq : 1149230+1594323*k = 1149230+4782969*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart6 (k/3) inv below
  · have eq : 1149230+1594323*k = 2743553+4782969*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart7 (k/3) inv below
  · have eq : 1149230+1594323*k = 4337876+4782969*(k/3) := by omega
    rw [eq] at below ⊢
    exact branch4337876_4782969 (k/3) inv below

private theorem branch86348_531441 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (86348+531441*k))) :
    ThreeLowPairRank.Q P (buyer (86348+531441*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with choice | choice | choice
  · have eq : 86348+531441*k = 86348+1594323*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart4 (k/3) inv below
  · have eq : 86348+531441*k = 617789+1594323*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart5 (k/3) inv below
  · have eq : 86348+531441*k = 1149230+1594323*(k/3) := by omega
    rw [eq] at below ⊢
    exact branch1149230_1594323 (k/3) inv below

private theorem branch86348_177147 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (86348+177147*k))) :
    ThreeLowPairRank.Q P (buyer (86348+177147*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with choice | choice | choice
  · have eq : 86348+177147*k = 86348+531441*(k/3) := by omega
    rw [eq] at below ⊢
    exact branch86348_531441 (k/3) inv below
  · have eq : 86348+177147*k = 263495+531441*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart2 (k/3) inv below
  · have eq : 86348+177147*k = 440642+531441*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart3 (k/3) inv below

theorem raw_original (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (27299+59049*k))) :
    ThreeLowPairRank.Q P (buyer (27299+59049*k)) := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with choice | choice | choice
  · have eq : 27299+59049*k = 27299+177147*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart0 (k/3) inv below
  · have eq : 27299+59049*k = 86348+177147*(k/3) := by omega
    rw [eq] at below ⊢
    exact branch86348_177147 (k/3) inv below
  · have eq : 27299+59049*k = 145397+177147*(k/3) := by omega
    rw [eq] at below ⊢
    exact chart1 (k/3) inv below

theorem original (g : Guard) (hg : g∈guards) (i : ℕ)
    (addr : (raw g.nativeRow i)%59049=27299) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  rw [same_buyer _ hg] at prior ⊢
  have eq : raw g.nativeRow i = 27299+59049*((raw g.nativeRow i)/59049) := by omega
  rw [eq] at prior ⊢
  exact raw_original _ inv prior

#print axioms raw_original
#print axioms original
end CollatzConjecture.Row314Raw53Whole27299
