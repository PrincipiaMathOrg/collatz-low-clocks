import Collatz.Community.Ledger.TriplingClockThirteenSiteNormalForm
import Collatz.Ledger.TriplingIntervalRoute

/-!
# Clock 13, the three plus-one rays: the five-step proxy

On the plus-one rays of profiles (30,32), (33,35), (39,41) (parents
B ≡ 2192860513 mod 3^20) put x = (4B − 31)/27. Then x = 19 + 32 t and five
shortcut steps send x to 17 + 27 t and 9x − 1 to 16 + 27 t; with B = 32 y this is
T^5 x = 4y and T^5 (9x − 1) = 4y − 1, and T^2 (4y − 1) = 9y − 1. Hence, rank free,
the comparison at B is the comparison at x
(`TriplingClockThirteenSiteNormalForm.phaseTwo_iff_proxy`). Here that statement
is instantiated on the three rays, together with the facts that make x a
candidate site: x < B, x ≡ 435 mod 512, x ≡ 2 mod 9 and W x = x for every
compatible W. Since x ≡ 2 mod 9 the comparison at x is not part of the
induction hypothesis; admitting it is an enlargement of the induction, and the
new obligation at x stays open.
-/
namespace CollatzConjecture.TriplingClockThirteenPlusOneProxy
open TriplingAffineRoute TriplingClockThirteenParentBudget TriplingClockThirteenSiteNormalForm

/-- Five shortcut steps on x = 19 + 32 t. -/
theorem five_steps (t : ℕ) : shortcutStep^[5] (19+32*t) = 27*t+17 := by
  rw [show 19+32*t = 19+2^5*(1*t) by rw [show (2:ℕ)^5 = 32 by norm_num]; omega,
    shortcutIterate_add_pow, show shortcutStep^[5] 19 = 17 by decide,
    show shortcutSlope 5 19 = 27 by decide]
  omega

/-- Five shortcut steps on 9x − 1. -/
theorem five_steps_upper (t : ℕ) : shortcutStep^[5] (9*(19+32*t)-1) = 27*t+16 := by
  rw [show 9*(19+32*t)-1 = 170+2^5*(9*t) by rw [show (2:ℕ)^5 = 32 by norm_num]; omega,
    shortcutIterate_add_pow, show shortcutStep^[5] 170 = 16 by decide,
    show shortcutSlope 5 170 = 3 by decide]
  omega

/-! ## Depth 30: B = 41209391350290092916736 + 61340159879159601954816 k, x = 6105095014857791543219 + 9087431093208829919232 k -/

/-- Rank free: the comparison at the parent is the comparison at x = (4B − 31)/27. -/
theorem thirty_iff_proxy {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (41209391350290092916736+61340159879159601954816*k) ↔ P (9*(41209391350290092916736+61340159879159601954816*k)-1)) ↔
      (P (6105095014857791543219+9087431093208829919232*k) ↔ P (9*(6105095014857791543219+9087431093208829919232*k)-1)) := by
  have hB : 2^30*(38379236450689+57127475625984*k) = 41209391350290092916736+61340159879159601954816*k := by
    rw [show (2:ℕ)^30 = 1073741824 by norm_num]
    omega
  have physical : 3^(30+2)*(38379236450689+57127475625984*k) = 1+2^13*(8681335446270164876333419+12922163778453346597864482*k) := by
    rw [show (3:ℕ)^(30+2) = 1853020188851841 by norm_num, show (2:ℕ)^13 = 8192 by norm_num]
    omega
  have hv : Odd (8681335446270164876333419+12922163778453346597864482*k) := by
    rw [Nat.odd_iff]
    omega
  have ray : 2^30*(38379236450689+57127475625984*k) = 32*(11+27*(47696054803576496431+70995555415693983744*k)) := by
    rw [hB]
    omega
  have h := phaseTwo_iff_proxy hp (by norm_num : 5 ≤ 30) (by omega : 0 < 38379236450689+57127475625984*k) hv physical ray
  rw [hB, show 51+128*(47696054803576496431+70995555415693983744*k) = 6105095014857791543219+9087431093208829919232*k by omega] at h
  exact h

/-- The proxy solves 27 x + 31 = 4 B, is 435 mod 512 and 2 mod 9 (so it is not an
admitted site), lies below the parent and is priced at itself by every
compatible weight. -/
theorem thirty_proxy_facts {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ) :
    27*(6105095014857791543219+9087431093208829919232*k)+31 = 4*(41209391350290092916736+61340159879159601954816*k) ∧ (6105095014857791543219+9087431093208829919232*k)%512 = 435 ∧
    (6105095014857791543219+9087431093208829919232*k)%9 = 2 ∧ 6105095014857791543219+9087431093208829919232*k < 41209391350290092916736+61340159879159601954816*k ∧
    W (6105095014857791543219+9087431093208829919232*k) = 6105095014857791543219+9087431093208829919232*k :=
  ⟨by omega, by omega, by omega, by omega,
    le_antisymm (light_sound hw (c := (6105095014857791543219,9087431093208829919232)) (by decide +kernel) k)
      ((extendedTriplingWeight_ge _).trans (hw.1 _))⟩

/-! ## Depth 33: B = 317386123149970656722944 + 490721279033276815638528 k, x = 47020166392588245440435 + 72699448745670639353856 k -/

/-- Rank free: the comparison at the parent is the comparison at x = (4B − 31)/27. -/
theorem thirtyThree_iff_proxy {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (317386123149970656722944+490721279033276815638528*k) ↔ P (9*(317386123149970656722944+490721279033276815638528*k)-1)) ↔
      (P (47020166392588245440435+72699448745670639353856*k) ↔ P (9*(47020166392588245440435+72699448745670639353856*k)-1)) := by
  have hB : 2^33*(36948607669907+57127475625984*k) = 317386123149970656722944+490721279033276815638528*k := by
    rw [show (2:ℕ)^33 = 8589934592 by norm_num]
    omega
  have physical : 3^(33+2)*(36948607669907+57127475625984*k) = 1+2^13*(225658682981225408898162319+348898422018240358142341014*k) := by
    rw [show (3:ℕ)^(33+2) = 50031545098999707 by norm_num, show (2:ℕ)^13 = 8192 by norm_num]
    omega
  have hv : Odd (225658682981225408898162319+348898422018240358142341014*k) := by
    rw [Nat.odd_iff]
    omega
  have ray : 2^33*(36948607669907+57127475625984*k) = 32*(11+27*(367345049942095667503+567964443325551869952*k)) := by
    rw [hB]
    omega
  have h := phaseTwo_iff_proxy hp (by norm_num : 5 ≤ 33) (by omega : 0 < 36948607669907+57127475625984*k) hv physical ray
  rw [hB, show 51+128*(367345049942095667503+567964443325551869952*k) = 47020166392588245440435+72699448745670639353856*k by omega] at h
  exact h

/-- The proxy solves 27 x + 31 = 4 B, is 435 mod 512 and 2 mod 9 (so it is not an
admitted site), lies below the parent and is priced at itself by every
compatible weight. -/
theorem thirtyThree_proxy_facts {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ) :
    27*(47020166392588245440435+72699448745670639353856*k)+31 = 4*(317386123149970656722944+490721279033276815638528*k) ∧ (47020166392588245440435+72699448745670639353856*k)%512 = 435 ∧
    (47020166392588245440435+72699448745670639353856*k)%9 = 2 ∧ 47020166392588245440435+72699448745670639353856*k < 317386123149970656722944+490721279033276815638528*k ∧
    W (47020166392588245440435+72699448745670639353856*k) = 47020166392588245440435+72699448745670639353856*k :=
  ⟨by omega, by omega, by omega, by omega,
    le_antisymm (light_sound hw (c := (47020166392588245440435,72699448745670639353856)) (by decide +kernel) k)
      ((extendedTriplingWeight_ge _).trans (hw.1 _))⟩

/-! ## Depth 39: B = 10015750610294147859349504 + 31406161858129716200865792 k, x = 1483814905228762645829555 + 4652764719722920918646784 k -/

/-- Rank free: the comparison at the parent is the comparison at x = (4B − 31)/27. -/
theorem thirtyNine_iff_proxy {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (10015750610294147859349504+31406161858129716200865792*k) ↔ P (9*(10015750610294147859349504+31406161858129716200865792*k)-1)) ↔
      (P (1483814905228762645829555+4652764719722920918646784*k) ↔ P (9*(1483814905228762645829555+4652764719722920918646784*k)-1)) := by
  have hB : 2^39*(18218544228683+57127475625984*k) = 10015750610294147859349504+31406161858129716200865792*k := by
    rw [show (2:ℕ)^39 = 549755813888 by norm_num]
    omega
  have physical : 3^(39+2)*(18218544228683+57127475625984*k) = 1+2^13*(81113879107675878676538596069+254346949651297221085766599206*k) := by
    rw [show (3:ℕ)^(39+2) = 36472996377170786403 by norm_num, show (2:ℕ)^13 = 8192 by norm_num]
    omega
  have hv : Odd (81113879107675878676538596069+254346949651297221085766599206*k) := by
    rw [Nat.odd_iff]
    omega
  have ray : 2^39*(18218544228683+57127475625984*k) = 32*(11+27*(11592303947099708170543+36349724372835319676928*k)) := by
    rw [hB]
    omega
  have h := phaseTwo_iff_proxy hp (by norm_num : 5 ≤ 39) (by omega : 0 < 18218544228683+57127475625984*k) hv physical ray
  rw [hB, show 51+128*(11592303947099708170543+36349724372835319676928*k) = 1483814905228762645829555+4652764719722920918646784*k by omega] at h
  exact h

/-- The proxy solves 27 x + 31 = 4 B, is 435 mod 512 and 2 mod 9 (so it is not an
admitted site), lies below the parent and is priced at itself by every
compatible weight. -/
theorem thirtyNine_proxy_facts {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ) :
    27*(1483814905228762645829555+4652764719722920918646784*k)+31 = 4*(10015750610294147859349504+31406161858129716200865792*k) ∧ (1483814905228762645829555+4652764719722920918646784*k)%512 = 435 ∧
    (1483814905228762645829555+4652764719722920918646784*k)%9 = 2 ∧ 1483814905228762645829555+4652764719722920918646784*k < 10015750610294147859349504+31406161858129716200865792*k ∧
    W (1483814905228762645829555+4652764719722920918646784*k) = 1483814905228762645829555+4652764719722920918646784*k :=
  ⟨by omega, by omega, by omega, by omega,
    le_antisymm (light_sound hw (c := (1483814905228762645829555,4652764719722920918646784)) (by decide +kernel) k)
      ((extendedTriplingWeight_ge _).trans (hw.1 _))⟩

#print axioms five_steps
#print axioms five_steps_upper
#print axioms thirty_iff_proxy
#print axioms thirtyThree_iff_proxy
#print axioms thirtyNine_iff_proxy
#print axioms thirtyNine_proxy_facts
end CollatzConjecture.TriplingClockThirteenPlusOneProxy
