import Collatz.Community.Ledger.Row314Exact30PortableOriginal
import Collatz.Community.Ledger.Row314Exact30Physical32D542D647Page00688Portable
import Collatz.Community.Ledger.Row314Common34C59
import Collatz.Community.Ledger.Row314Exact30ComplementWallet020
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005

namespace CollatzConjecture.Row314Exact30Physical32D542D647Page00688ViaPortable
open Row314Common13WalletAffine (Ray Registered val)
open Row314Exact30WalletPage (Coupon Price)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def price9 : Price :=
  ⟨⟨372019762,1207959552,1⟩, by
    intro j
    simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j⟩

private def price21 : Price :=
  ⟨⟨100590856498,309237645312,1⟩, by
    intro j
    simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 j⟩

private def price22 : Price :=
  ⟨⟨161613874,301989888,1⟩, by
    intro j
    simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j⟩

private def price37 : Price :=
  ⟨⟨16391605042,38654705664,1⟩, by
    intro j
    simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet23 j⟩

private def price39 : Price :=
  ⟨⟨63657547570,154618822656,1⟩, by
    intro j
    simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 j⟩

private def price51 : Price :=
  ⟨⟨21108399922,77309411328,1⟩, by
    intro j
    simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet127 j⟩

private def price57 : Price :=
  ⟨⟨412706098,603979776,1⟩, by
    intro j
    simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 j⟩

private def price60 : Price :=
  ⟨⟨1460530,603979776,1⟩, by
    intro j
    simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 j⟩

private def price83 : Price :=
  ⟨⟨363824434,603979776,1⟩, by
    intro j
    simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 j⟩

private def price131 : Price :=
  ⟨⟨41780242,150994944,1073741824⟩, by
    intro j
    simpa only [val, Nat.one_mul, show (2^30 : Nat) = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry158 j⟩

private def price185 : Price :=
  ⟨⟨36541304722,77309411328,1073741824⟩, by
    intro j
    simpa only [val, Nat.one_mul, show (2^30 : Nat) = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry53 j⟩

private def price190 : Price :=
  ⟨⟨149900050,1358954496,1073741824⟩, by
    intro j
    simpa only [val, Nat.one_mul, show (2^30 : Nat) = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry349 j⟩

private def price208 : Price :=
  ⟨⟨257504875570,309237645312,1⟩, by
    intro j
    simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet63 j⟩

private def price233 : Price :=
  ⟨⟨7838621798194,8349416423424,1⟩, by
    intro j
    simpa only [val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 j⟩

private def price325 : Price :=
  ⟨⟨2204255890,2717908992,1073741824⟩, by
    intro j
    simpa only [val, Nat.one_mul, show (2^30 : Nat) = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry307 j⟩

private def price483 : Price :=
  ⟨⟨392316562,2717908992,1073741824⟩, by
    intro j
    simpa only [val, Nat.one_mul, show (2^30 : Nat) = 1073741824 by decide +kernel] using CollatzConjecture.Row314Shared54Coupons.carry227 j⟩

private def price3697 : Price :=
  ⟨⟨193234388626,260919263232,1073741824⟩, by
    intro j
    simpa only [val, Nat.one_mul, show (2^30 : Nat) = 1073741824 by decide +kernel] using CollatzConjecture.Row314Common34Coupons.carry1889 j⟩

private def price6428 : Price :=
  ⟨⟨38289240082,38654705664,1073741824⟩, by
    intro j
    simpa only [val, Nat.one_mul, show (2^30 : Nat) = 1073741824 by decide +kernel] using CollatzConjecture.Row314Exact30ComplementWallets.ray495 j⟩

private def prices : Array Price := #[price9, price21, price22, price37, price39, price51, price57, price60, price83, price131, price185, price190, price208, price233, price325, price483, price3697, price6428]

def coupons : List Coupon := [
  ⟨16, ⟨46603, 59049, 0, 1, 3, 7419346502010119546397705874, 9400607173323356462515224576, 1073741824, false, 42, 85, 1, 0⟩⟩,
  ⟨17, ⟨4081618, 4782969, 0, 1, 3, 19939162589555408882093264360402962, 23365335863406724328387233481490432, 1073741824, false, 42, 111, 1, 0⟩⟩,
  ⟨10, ⟨7801705, 14348907, 0, 1, 3, 794004199883902199623953395748754, 1460333491462920270524202092593152, 1073741824, false, 42, 107, 1, 0⟩⟩,
  ⟨9, ⟨184384, 1594323, 0, 1, 3, 5277777978092036586803939869714, 45635421608216258453881315393536, 1073741824, false, 42, 102, 1, 0⟩⟩,
  ⟨15, ⟨3018736, 14348907, 0, 1, 3, 2765037324566358985042997320763026, 13143001423166282434717818833338368, 1073741824, false, 42, 107, 1, 0⟩⟩,
  ⟨14, ⟨12584674, 14348907, 0, 1, 3, 11527038273343880608188209876321938, 13143001423166282434717818833338368, 1073741824, false, 42, 107, 1, 0⟩⟩,
  ⟨11, ⟨302482, 531441, 0, 1, 3, 58442712156229376187879274793746, 102679698618486581521232959635456, 1073741824, false, 42, 100, 1, 0⟩⟩,
  ⟨1, ⟨3195883, 4782969, 0, 1, 3, 31224497081552771716635161445443890, 46730671726813448656774466962980864, 1, false, 42, 112, 1, 0⟩⟩,
  ⟨7, ⟨538678, 1594323, 0, 1, 3, 31578076733271801443897981969778994, 93461343453626897313548933925961728, 1, false, 42, 113, 1, 0⟩⟩,
  ⟨0, ⟨1247266, 1594323, 0, 1, 3, 1142444556274225351127186327507506, 1460333491462920270524202092593152, 1, false, 42, 107, 1, 0⟩⟩,
  ⟨0, ⟨361531, 1594323, 0, 1, 3, 82787043032039633542334380806706, 365083372865730067631050523148288, 1, false, 42, 105, 1, 0⟩⟩,
  ⟨3, ⟨2487295, 4782969, 0, 1, 3, 12442334516995243457840599723988486962, 23926103924128485712268527085046202368, 1, false, 42, 121, 1, 0⟩⟩,
  ⟨0, ⟨66286, 177147, 0, 1, 1, 4269096849337705911328646664754, 11408855402054064613470328848384, 1, false, 42, 100, 0, 0⟩⟩,
  ⟨4, ⟨7237, 4782969, 0, 1, 3, 1131454885500895127235193612080946, 747690747629015178508391471407693824, 1, false, 42, 116, 1, 0⟩⟩,
  ⟨8, ⟨892972, 4782969, 0, 1, 3, 272642000871932874781344033375538, 1460333491462920270524202092593152, 1, false, 42, 107, 1, 0⟩⟩,
  ⟨2, ⟨125335, 531441, 0, 1, 3, 2690682883340798038606121928754, 11408855402054064613470328848384, 1, true, 42, 100, 1, 0⟩⟩,
  ⟨12, ⟨1601560, 4782969, 0, 1, 3, 7823803252974144415521837279908914, 23365335863406724328387233481490432, 1, false, 42, 111, 1, 0⟩⟩,
  ⟨6, ⟨4258765, 4782969, 0, 1, 3, 10402272699655606743424040835835186, 11682667931703362164193616740745216, 1, false, 42, 110, 1, 0⟩⟩,
  ⟨6, ⟨479629, 531441, 0, 1, 3, 164745383755362791161381902705970, 182541686432865033815525261574144, 1, false, 42, 104, 1, 0⟩⟩,
  ⟨13, ⟨1424413, 4782969, 0, 1, 3, 751509407867580699562809311608737586, 2523456273247926227465821216000966656, 1, false, 42, 113, 1, 0⟩⟩,
  ⟨5, ⟨2664442, 4782969, 0, 1, 1, 52064400446035888176209571065929522, 93461343453626897313548933925961728, 1, false, 42, 113, 0, 0⟩⟩]

theorem checked : coupons.all (Row314Exact30WalletPage.check prices) = true := by
  have prices_eq : prices.map Row314Exact30PortableOriginal.erasePrice = CollatzConjecture.Row314Exact30Physical32D542D647Page00688Portable.prices := by rfl'
  have entries_eq : coupons.map Row314Exact30PortableOriginal.eraseCoupon = CollatzConjecture.Row314Exact30Physical32D542D647Page00688Portable.coupons := by rfl'
  rw [←Row314Exact30PortableOriginal.page, prices_eq, entries_eq]
  exact CollatzConjecture.Row314Exact30Physical32D542D647Page00688Portable.checked

theorem authentic {c : Coupon} (mem : c ∈ coupons) : Row314Exact30SignedPortfolio.Verified c.entry :=
  Row314Exact30WalletPage.verified (List.all_eq_true.mp checked c mem)

theorem original {c : Coupon} (mem : c ∈ coupons) (k : Nat)
    (admitted : c.entry.signs.testBit (Row314Exact30SignedPortfolio.physical (c.entry.first+c.entry.stride*k)) = true)
    {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (Row314Exact30OriginalClient.buyer (Row314Exact30InteriorBuyer.markedIndex (c.entry.first+c.entry.stride*k)))) :
    ThreeLowPairRank.Q P (Row314Exact30OriginalClient.buyer
      (Row314Exact30InteriorBuyer.markedIndex (c.entry.first+c.entry.stride*k))) :=
  Row314Exact30WalletPage.original checked mem k admitted inv prior

#print axioms checked
#print axioms authentic
#print axioms original
end CollatzConjecture.Row314Exact30Physical32D542D647Page00688ViaPortable
