import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Ledger.OddMergerObstruction
import Collatz.Community.Ledger.Row314OwnThreeCore

namespace CollatzConjecture.Row314CompFiveSmallerPair
open Function
open ThreeLowPairRank (Q)
open Row314CommonRank (parent Paid Below)
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank

def source (q : ℕ) : ℕ := 4324402 + 4718592*q
def donor (q : ℕ) : ℕ := 912178 + 995328*q

theorem source_row (q : ℕ) : source q = parent (15015 + 16384*q) := by
  unfold source Row314CommonRank.parent
  omega

theorem donor_row (q : ℕ) : donor q = parent (3167 + 3456*q) := by
  unfold donor Row314CommonRank.parent
  omega

private theorem affine (q : ℕ) {i a s u : ℕ} (stride : s = 2^i*u) :
    shortcutStep^[i] (a+s*q) = shortcutStep^[i] a + (shortcutSlope i a*u)*q := by
  rw [stride, Nat.mul_assoc, shortcutIterate_add_pow, ← Nat.mul_assoc]

private theorem join (q : ℕ) {i j a b s t u v : ℕ}
    (stepA : s=2^i*u) (stepB : t=2^j*v)
    (base : shortcutStep^[i] a=shortcutStep^[j] b)
    (slope : shortcutSlope i a*u=shortcutSlope j b*v) :
    shortcutStep^[i] (a+s*q) = shortcutStep^[j] (b+t*q) := by
  rw [affine q stepA, affine q stepB, base, slope]

theorem lower (q : ℕ) : shortcutStep^[11] (source q) = shortcutStep^[4] (donor q) := by
  unfold source donor
  exact join (i:=11) (j:=4) (u:=2304) (v:=62208) q
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem upper (q : ℕ) :
    shortcutStep^[19] (9*source q-1) = shortcutStep^[12] (9*donor q-1) := by
  have a : 9*source q-1=38919617 + 42467328*q := by unfold source; omega
  have b : 9*donor q-1=8209601 + 8957952*q := by unfold donor; omega
  rw [a,b]
  exact join (i:=19) (j:=12) (u:=81) (v:=2187) q
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem size (q : ℕ) : 4*donor q < source q := by
  unfold source donor
  omega

theorem paid {W : ℕ → ℕ} (q : ℕ) (fee : W (donor q) < W (source q)) :
    Paid W (15015 + 16384*q) := by
  have p : 0 < donor q := by unfold donor; omega
  have unit : donor q % 9 = 1 := by unfold donor; omega
  have eq := source_row q
  exact Or.inr (Or.inr (Or.inl
    ⟨donor q,p,unit,by simpa only [eq] using fee,
      ⟨11,4,by simpa only [eq] using lower q⟩,
      ⟨19,12,by simpa only [eq] using upper q⟩⟩))

theorem pay {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (q : ℕ) (fee : W (donor q) < W (source q)) (below : Below W P (source q)) :
    Q P (source q) := by
  rw [source_row q] at below ⊢
  exact Row314CommonRank.pay inv (paid q fee) below


private theorem live_guard {h : ℕ} (hn : h % 16 = 7 ∨ h % 16 = 15) :
    Row314SeedContraction.Live314 h := by
  have h8 : h % 8 = 7 := by omega
  rintro (⟨z,hz⟩ | ⟨z,hz⟩ | ⟨g,w,hw,_⟩)
  · change 46+162*h = 64*z at hz
    omega
  · change 56+216*h = 128*z at hz
    omega
  · rw [pow_add, Nat.mul_comm (4^g) (4^11), Nat.mul_assoc] at hw
    change 3*(82+288*h) = 278+4194304*(4^g*w) at hw
    omega

theorem source_live (q : ℕ) : ThreeRow224Price.Live (source q) := by
  rw [source_row]
  exact live_of_guard (live_guard (Or.inl (by omega)))

theorem donor_live (q : ℕ) : ThreeRow224Price.Live (donor q) := by
  rw [donor_row]
  exact live_of_guard (live_guard (Or.inr (by omega)))

theorem common_core_fee (L q : ℕ) :
    Row314OwnThreeFourFive.weight L (donor q) < Row314OwnThreeFourFive.weight L (source q) := by
  have sb : source q % 288 = 82 := by unfold source; omega
  have cd : donor q % 288 = 82 := by unfold donor; omega
  have bs : ¬Row314OwnThreeFourFive.Raised (source q) := by
    unfold Row314OwnThreeFourFive.Raised source
    omega
  have bc : ¬Row314OwnThreeFourFive.Raised (donor q) := by
    unfold Row314OwnThreeFourFive.Raised donor
    omega
  have ch := ThreeRow314Price.at_open314 (L:=L) (price:=Row314OwnThreeFourFive.price)
    (multiplier:=Row314OwnThreeFourFive.ceiling) (donor_live q) cd
  have bh := ThreeRow314Price.at_open314 (L:=L) (price:=Row314OwnThreeFourFive.price)
    (multiplier:=Row314OwnThreeFourFive.ceiling) (source_live q) sb
  change ThreeRow314Price.weight L Row314OwnThreeFourFive.price Row314OwnThreeFourFive.ceiling (donor q) <
    ThreeRow314Price.weight L Row314OwnThreeFourFive.price Row314OwnThreeFourFive.ceiling (source q)
  rw [ch, bh]
  simp only [Row314OwnThreeFourFive.price, ite_eq_right bs, ite_eq_right bc, Nat.one_mul]
  have smaller := size q
  omega

theorem core_paid (L q : ℕ) :
    Paid (Row314OwnThreeFourFive.weight L) (15015+16384*q) :=
  paid q (common_core_fee L q)

theorem outside_named_cuts (q : ℕ) :
    let h := 15015+16384*q
    h%512 ≠ 226 ∧ h%2048 ≠ 307 ∧ h%8192 ≠ 4775 ∧
    h%9216 ≠ 6661 ∧ h%20736 ≠ 3921 ∧ h%73728 ≠ 937 ∧ h%8192 ≠ 4370 := by
  dsimp
  omega

#print axioms core_paid
#print axioms lower
#print axioms upper
#print axioms paid
#print axioms pay
end CollatzConjecture.Row314CompFiveSmallerPair
