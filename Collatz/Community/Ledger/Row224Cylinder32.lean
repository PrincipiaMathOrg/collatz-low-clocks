import Collatz.Community.Ledger.EvenCoverActualParent
import Collatz.Community.Ledger.ExactGateHeightThree

/-!
Row 224, the whole cylinder `B ≡ -ExactGateHeightThree.D (mod 2^32)`, `B ≡ 1 (mod 9)`
(equivalently `B ≡ 19903687732 (mod 9*2^32)`), is paid at the actual rank
`EvenCoverActualParent.W` by one smaller row-224 helper `n = (3^11*B + 4607236)/2^24`.

For `B = 9*2^32*z + 19903687732` and `n = 2^8*3^13*z + 210158740`:
`T^[31] B = T^[7] n = 2*3^15*z + 14776787`,
`T^[31] (9B-1) = T^[7] (9n-1) = 2*3^18*z + 398973233`,
`W n = 128000*n < 81000*B ≤ W B`. No wallet or `Good` is used.
-/

namespace CollatzConjecture.Row224Cylinder32
open Function TriplingNineStackedThree
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

abbrev W := EvenCoverActualParent.W

/-- The cylinder parent, `z : ℕ`. -/
def B (z : ℕ) : ℕ := 38654705664*z+19903687732
/-- Its helper. -/
def n (z : ℕ) : ℕ := 408146688*z+210158740

/-- Membership in the removed cylinder. -/
def InCyl (b : ℕ) : Prop := b%9=1 ∧ 2^32 ∣ b+ExactGateHeightThree.D

theorem helper_eq (z : ℕ) : 2^24*n z=3^11*B z+4607236 := by
  unfold n B; ring

theorem B_inCyl (z : ℕ) : InCyl (B z) := by
  refine ⟨by unfold B; omega, ⟨9*z+208335155954366925602, ?_⟩⟩
  unfold B ExactGateHeightThree.D; ring

theorem D_split : ExactGateHeightThree.D=4294967296*208335155954366925597+1571148748 := by
  unfold ExactGateHeightThree.D; norm_num

set_option maxHeartbeats 1000000 in
theorem inCyl_eq (b : ℕ) (h : InCyl b) : b=B (b/38654705664) := by
  obtain ⟨u,q,hq⟩ := h
  have e : (2:ℕ)^32=4294967296 := by norm_num
  rw [e,D_split] at hq
  unfold B
  omega

theorem B_row (z : ℕ) : B z%1152=820 ∧ B z=244+288*(69110026+134217728*z) := by
  unfold B; omega

theorem n_shape (z : ℕ) : 0<n z ∧ n z%9=1 ∧ n z%1152=532 ∧ n z=244+288*(729717+1417176*z) := by
  unfold n; omega

theorem armB (z : ℕ) : shortcutStep^[31] (B z)=shortcutStep^[7] (n z) := by
  rw [show B z=19903687732+2^31*(18*z) by unfold B; ring,
    show n z=210158740+2^7*(3188646*z) by unfold n; ring,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[31] 19903687732=14776787 by decide +kernel,
    show shortcutSlope 31 19903687732=1594323 by decide +kernel,
    show shortcutStep^[7] 210158740=14776787 by decide +kernel,
    show shortcutSlope 7 210158740=9 by decide +kernel]
  ring

theorem armTop (z : ℕ) : shortcutStep^[31] (9*B z-1)=shortcutStep^[7] (9*n z-1) := by
  rw [show 9*B z-1=179133189587+2^31*(162*z) by
      rw [show (2:ℕ)^31=2147483648 by norm_num]; unfold B; omega,
    show 9*n z-1=1891428659+2^7*(28697814*z) by
      rw [show (2:ℕ)^7=128 by norm_num]; unfold n; omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[31] 179133189587=398973233 by decide +kernel,
    show shortcutSlope 31 179133189587=4782969 by decide +kernel,
    show shortcutStep^[7] 1891428659=398973233 by decide +kernel,
    show shortcutSlope 7 1891428659=27 by decide +kernel]
  ring

/-- The actual rank on a row-224 parent of height below 19. -/
theorem W_low (k : ℕ) (lo : ¬2^19 ∣ 56+72*k) :
    W (244+288*k)=1000*((if k%12=9 then 128 else 81)*(244+288*k)) := by
  have no39 : ¬2^39 ∣ 56+72*k := fun h => lo ((pow_dvd_pow 2 (by norm_num)).trans h)
  change ThreeLow224RankWindow.W 1 (244+288*k)=_
  rw [scaled224 1 k no39,low224 k lo,residueRank_224]

theorem price (z : ℕ) : W (n z)<W (B z) := by
  obtain ⟨_,_,_,hn⟩ := n_shape z
  obtain ⟨_,hb⟩ := B_row z
  have loN : ¬2^19 ∣ 56+72*(729717+1417176*z) := by
    rw [show (2:ℕ)^19=524288 by norm_num]; omega
  have loB : ¬2^19 ∣ 56+72*(69110026+134217728*z) := by
    rw [show (2:ℕ)^19=524288 by norm_num]; omega
  rw [hn,hb,W_low _ loN,W_low _ loB,
    if_pos (show (729717+1417176*z)%12=9 by omega)]
  split <;> omega

/-- Every parent of the cylinder is paid at the actual rank by its one helper. -/
theorem pays {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (B z)) : P (B z) ↔ P (9*B z-1) := by
  have label (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  obtain ⟨pos,unit,_,_⟩ := n_shape z
  have h := below (n z) pos unit (price z)
  rw [label 31 (B z),label 31 (9*B z-1),armB,armTop]
  exact (label 7 _).symm.trans (h.trans (label 7 _))

/-- `EvenCoverActualParent.Remaining` with the whole cylinder removed from row 224. -/
def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬InCyl (244+288*k) → ¬EvenCoverActualParent.Good (244+288*k) →
    TriplingAgreementBelowWith W P (244+288*k) → (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬EvenCoverActualParent.Good (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
  (∀ h, ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
    (∃ g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) →
    ¬EvenCoverActualParent.Good (82+288*h) →
    TriplingAgreementBelowWith W P (82+288*h) → (P (82+288*h) ↔ P (9*(82+288*h)-1)))

/-- Same rank, same callers; the row-224 open callbacks lose the whole cylinder. -/
theorem residue_agreement_iff_remaining {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (∀ n : ℕ, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  rw [EvenCoverActualParent.residue_agreement_iff_remaining inv]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun k h _ => a k h,b,c⟩
  · rintro ⟨a,b,c⟩
    refine ⟨fun k h ng below => ?_,b,c⟩
    by_cases cyl : InCyl (244+288*k)
    · have hz := inCyl_eq _ cyl
      rw [hz] at below ⊢
      exact pays inv _ below
    · exact a k h cyl ng below

set_option exponentiation.threshold 1024 in
/-- The cylinder contains the landed ray `ExactGateHeightThree.ray z`, `z % 9 = 8`. -/
theorem ray_inCyl (z : ℕ) (res : z%9=8) : InCyl (ExactGateHeightThree.ray z) := by
  obtain ⟨q,rfl⟩ : ∃ q, z=8+9*q := ⟨z/9,by omega⟩
  unfold InCyl ExactGateHeightThree.ray ExactGateHeightThree.D
  refine ⟨?_,⟨2^432*(8+9*q),?_⟩⟩
  · rw [show (2:ℕ)^464=47634102635436893179040485073748265163400240214004076398607741693502376385799646303105256699577209032590132615988260237052123652332890095616 by norm_num]; omega
  · rw [show (2:ℕ)^464=47634102635436893179040485073748265163400240214004076398607741693502376385799646303105256699577209032590132615988260237052123652332890095616 by norm_num,show (2:ℕ)^432=11090678776483259438313656736572334813745748301503266300681918322458485231222502492159897624416558312389564843845614287315896631296 by norm_num,
      show (2:ℕ)^32=4294967296 by norm_num]; omega

#print axioms armB
#print axioms armTop
#print axioms price
#print axioms pays
#print axioms residue_agreement_iff_remaining
#print axioms ray_inCyl
end CollatzConjecture.Row224Cylinder32
