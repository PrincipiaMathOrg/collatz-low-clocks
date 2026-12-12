import Collatz.Community.Ledger.Row314CompFiveSmallerPair

namespace CollatzConjecture.Row314OwnOneSmallerPair
open Function
open ThreeLowPairRank (Q)
open Row314CommonRank (parent Paid Below)
open private join from Collatz.Community.Ledger.Row314CompFiveSmallerPair
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank

private abbrev PairSource := Row314CompFiveSmallerPair.source
private abbrev PairDonor := Row314CompFiveSmallerPair.donor

def source (q : ℕ) : ℕ := 41242258 + 75497472*q
def donor (q : ℕ) : ℕ := PairDonor (4+9*q)

theorem source_row (q : ℕ) : source q = parent (143202+262144*q) := by
  unfold source Row314CommonRank.parent
  omega

theorem donor_row (q : ℕ) : donor q = parent (16991+31104*q) := by
  unfold donor PairDonor Row314CompFiveSmallerPair.donor Row314CommonRank.parent
  omega

private theorem lower_link (q : ℕ) :
    shortcutStep^[4] (PairSource (4+9*q)) = shortcutStep^[8] (source q) := by
  have b : PairSource (4+9*q) = 23198770 + 42467328*q := by
    unfold PairSource Row314CompFiveSmallerPair.source
    omega
  rw [b]
  unfold source
  exact join (i:=4) (j:=8) (u:=2654208) (v:=294912) q
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem upper_link (q : ℕ) :
    shortcutStep^[12] (9*PairSource (4+9*q)-1) = shortcutStep^[16] (9*source q-1) := by
  have b : 9*PairSource (4+9*q)-1 = 208788929 + 382205952*q := by
    unfold PairSource Row314CompFiveSmallerPair.source
    omega
  have c : 9*source q-1 = 371180321 + 679477248*q := by unfold source; omega
  rw [b,c]
  exact join (i:=12) (j:=16) (u:=93312) (v:=10368) q
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem lower (q : ℕ) : shortcutStep^[15] (source q) = shortcutStep^[4] (donor q) := by
  have extend := congrArg (shortcutStep^[7]) (lower_link q)
  simp only [← iterate_add_apply] at extend
  exact extend.symm.trans (Row314CompFiveSmallerPair.lower (4+9*q))

theorem upper (q : ℕ) :
    shortcutStep^[23] (9*source q-1) = shortcutStep^[12] (9*donor q-1) := by
  have extend := congrArg (shortcutStep^[7]) (upper_link q)
  simp only [← iterate_add_apply] at extend
  exact extend.symm.trans (Row314CompFiveSmallerPair.upper (4+9*q))

theorem size (q : ℕ) : 8*donor q < source q := by
  unfold donor PairDonor Row314CompFiveSmallerPair.donor source
  omega

theorem paid {W : ℕ → ℕ} (q : ℕ) (fee : W (donor q) < W (source q)) :
    Paid W (143202+262144*q) := by
  have p : 0 < donor q := by rw [donor_row]; unfold Row314CommonRank.parent; omega
  have unit : donor q % 9 = 1 := by rw [donor_row]; unfold Row314CommonRank.parent; omega
  have eq := source_row q
  exact Or.inr (Or.inr (Or.inl
    ⟨donor q,p,unit,by simpa only [eq] using fee,
      ⟨15,4,by simpa only [eq] using lower q⟩,
      ⟨23,12,by simpa only [eq] using upper q⟩⟩))

private theorem live_guard {h : ℕ} (hn : h % 2 = 0) :
    Row314SeedContraction.Live314 h := by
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
  exact live_of_guard (live_guard (by omega))

theorem donor_live (q : ℕ) : ThreeRow224Price.Live (donor q) :=
  Row314CompFiveSmallerPair.donor_live (4+9*q)

theorem common_core_fee (L q : ℕ) :
    Row314OwnThreeFourFive.weight L (donor q) < Row314OwnThreeFourFive.weight L (source q) := by
  have sb : source q % 288 = 82 := by unfold source; omega
  have cd : donor q % 288 = 82 := by rw [donor_row]; unfold Row314CommonRank.parent; omega
  have bs : ¬Row314OwnThreeFourFive.Raised (source q) := by
    unfold Row314OwnThreeFourFive.Raised source
    omega
  have bc : ¬Row314OwnThreeFourFive.Raised (donor q) := by
    unfold Row314OwnThreeFourFive.Raised donor PairDonor Row314CompFiveSmallerPair.donor
    omega
  have ch := ThreeRow314Price.at_open314 (L:=L) (price:=Row314OwnThreeFourFive.price)
    (multiplier:=Row314OwnThreeFourFive.ceiling) (donor_live q) cd
  have bh := ThreeRow314Price.at_open314 (L:=L) (price:=Row314OwnThreeFourFive.price)
    (multiplier:=Row314OwnThreeFourFive.ceiling) (source_live q) sb
  change ThreeRow314Price.weight L Row314OwnThreeFourFive.price Row314OwnThreeFourFive.ceiling (donor q) <
    ThreeRow314Price.weight L Row314OwnThreeFourFive.price Row314OwnThreeFourFive.ceiling (source q)
  rw [ch,bh]
  simp only [Row314OwnThreeFourFive.price, ite_eq_right bs, ite_eq_right bc, Nat.one_mul]
  have smaller := size q
  omega

theorem core_paid (L q : ℕ) :
    Paid (Row314OwnThreeFourFive.weight L) (143202+262144*q) :=
  paid q (common_core_fee L q)

theorem outside_named_cuts (q : ℕ) :
    let h := 143202+262144*q
    h%512 ≠ 226 ∧ h%2048 ≠ 307 ∧ h%8192 ≠ 4775 ∧
    h%9216 ≠ 6661 ∧ h%20736 ≠ 3921 ∧ h%73728 ≠ 937 ∧ h%8192 ≠ 4370 := by
  dsimp
  omega


private theorem comp_donor_meets (r : ℕ) :
    shortcutStep^[22] (PairDonor (646+1024*r)) =
      shortcutStep^[22] (9*PairDonor (646+1024*r)-1) := by
  have d : PairDonor (646+1024*r) = 643894066 + 1019215872*r := by
    unfold PairDonor Row314CompFiveSmallerPair.donor
    omega
  have e : 9*PairDonor (646+1024*r)-1=5795046593 + 9172942848*r := by
    rw [d]
    omega
  rw [e,d]
  exact join (i:=22) (j:=22) (u:=243) (v:=2187) r
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The helper is in the previously published gate-free cell 7519 modulo 2^17. -/
theorem donor_gateFree_cell (r : ℕ) :
    PairDonor (646+1024*r) = parent (7519+2^17*(17+27*r)) := by
  unfold PairDonor Row314CompFiveSmallerPair.donor Row314CommonRank.parent
  change 912178 + 995328*(646+1024*r) = 82 + 288*(7519+131072*(17+27*r))
  omega

private theorem own_donor_meets (r : ℕ) :
    shortcutStep^[22] (donor (754+1024*r)) =
      shortcutStep^[22] (9*donor (754+1024*r)-1) := by
  have h := comp_donor_meets (6+9*r)
  have idx : 646+1024*(6+9*r)=4+9*(754+1024*r) := by omega
  simpa only [idx,donor] using h

theorem own_one_meets (r : ℕ) :
    shortcutStep^[33] (source (754+1024*r)) =
      shortcutStep^[33] (9*source (754+1024*r)-1) := by
  have low := congrArg (shortcutStep^[18]) (lower (754+1024*r))
  have high := congrArg (shortcutStep^[10]) (upper (754+1024*r))
  simp only [← iterate_add_apply] at low high
  exact low.trans ((own_donor_meets r).trans high.symm)

theorem companion_five_meets (r : ℕ) :
    shortcutStep^[29] (PairSource (646+1024*r)) =
      shortcutStep^[29] (9*PairSource (646+1024*r)-1) := by
  have low := congrArg (shortcutStep^[18]) (Row314CompFiveSmallerPair.lower (646+1024*r))
  have high := congrArg (shortcutStep^[10]) (Row314CompFiveSmallerPair.upper (646+1024*r))
  simp only [←iterate_add_apply] at low high
  exact low.trans ((comp_donor_meets r).trans high.symm)

theorem own_one_gateFree (W : ℕ → ℕ) (r : ℕ) :
    Paid W (197799778+268435456*r) := by
  have h : 143202+262144*(754+1024*r)=197799778+268435456*r := by omega
  rw [←h]
  exact Or.inl ⟨33,by simpa only [source_row] using own_one_meets r⟩

theorem companion_five_gateFree (W : ℕ → ℕ) (r : ℕ) :
    Paid W (10599079+16777216*r) := by
  have h : 15015+16384*(646+1024*r)=10599079+16777216*r := by omega
  rw [←h]
  exact Or.inl ⟨29,by
    simpa only [Row314CompFiveSmallerPair.source_row] using companion_five_meets r⟩

#print axioms own_one_gateFree
#print axioms companion_five_gateFree

#print axioms lower
#print axioms upper
#print axioms core_paid
end CollatzConjecture.Row314OwnOneSmallerPair
