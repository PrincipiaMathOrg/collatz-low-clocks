import Mathlib
import Collatz.Community.Ledger.TriplingClockThreeTree

/-! # Rank and new words for the clock-three tree with the `(2;1,4)` cylinder charged

`banned` adds to the 26 classes of `TriplingClockThreeTree.banned` the single class `-6 mod 2^40` (every `(2;1,4)` parent `16 t - 6` with `2^36 ∣ t`).
`look` extends the word table of `TriplingClockThreeTree` by `dictC` (base 6, first letter lowest,
under a leading 1). -/

namespace CollatzConjecture.TriplingClockTwoCylinderCharged
open TriplingChargedClassRank

/-- New words of the repaired leaves. -/
def dictC : Array ℕ := #[
0x6ee9c8c21d52,
0x180607b02724f36fe98118f92eae02,
0x29b9e823c1252,
0x17210d0ad96f1ee1397b111e878bfab1253160ee2,
0x207d162ed839c2ba6ef10042edffb18492e02,
0x808af08d53a41603ffe02,
0xeff6e8ff93e8444aee41c522,
0x14590322ae481bc2f8b88f5b5ac47a82,
0x24da64743e6f7449f0cd8fb1fd42,
0x3ea5e6515857350059e340,
0x1809db365ee522026a75133a9b2b40,
0x43ac566ed2048fd0548e823ac85658ff88ef311b6c509dad1946798bb0ce,
0x250c60f430e98e66a422b35a0aceea5d885799fa5bb0ce,
0x454050e,
0x4ae71b1749f0e433112e,
0x55132422cebb1fb116,
0xaec9c03f53c750591477c81233d6,
0xb83e9cafec6b036fe8399b4352e572,
0x3144bbff166,
0x18fbed115f72340e572,
0x282d5a7caded9612cb2,
0x360ec197fbaea2e4a816e1bc53f5cb2,
0x4becc6755d551b83c27d8e12cb2,
0xf14c024540558e12cb2,
0x1c169dc7b0180a9612cb2,
0x34d519ccaa46ea15838d46dac13a2625b0360f784f84c66372f9526f9e3b7b81ee1919abc8193ae80a06,
0x490f6a82d09bbacc63c5e7f118795bbae8acd6,
0x181da5a987921e9a2a9a3c1571e216,
0x331a6af20809a61ea66bcd0e,
0x6ab83b64a3ded51531d9a56,
0x551e65a414e2fe6cd6,
0xd26d589ca02d240,
0x42c4bb4a1e71d42286,
0x8374942e86,
0x50bce951a85e6406,
0x165e6d82c542b2fd71f04a14f8bf68352c70ea87ce2137a,
0x314bb791726,
0x4ee901a8606c7b26,
0x2bad8089c541b93b305becad06,
0x442a5c66f609795406,
0x2805f387d467968d975cae56,
0xeffc70ba141e1e47f2b19e06,
0x429f8cfcb6d57e6556,
0x80b553cddefafd48186af4f08437d1152d37f94ad06,
0x21dfe5276303a42bff7f4c5026,
0x281b38102976076e93c48212,
0x36346581cbe11e6461231a323c48212,
0x6,
0x2b482deef7133abdf5190712661fe8c8a5d72,
0xa8567a0aaa4f85ce8e572,
0xe3833c1a3914c571f7cc9c48e572,
0x1337d26735ae484281b4ce5b49e59c48e572,
0x17ac29297ff32d9b2140d0e]

theorem dictC_size : dictC.size = 53 := by decide +kernel

/-- The landed clock-three classes and the `(2;1,4)` cylinder `-6 mod 2^40`. -/
abbrev banned : List (ℕ × ℕ) := TriplingClockThreeTree.banned ++ [(1099511627776,1099511627770)]

/-- Word `i`: the words of `TriplingClockThreeTree.look` first, then `dictC`. -/
def look (i : ℕ) : List ℕ :=
  if i<3030 then TriplingClockThreeTree.look i
  else TriplingLowClockTree.unpack 400 dictC[i-3030]!

end CollatzConjecture.TriplingClockTwoCylinderCharged
