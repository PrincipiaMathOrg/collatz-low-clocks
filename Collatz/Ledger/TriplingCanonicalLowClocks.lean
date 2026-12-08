import Collatz.Ledger.TriplingClockTwoCanonicalTail

namespace CollatzConjecture

set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1200

/-- The canonical signed representative at a prescribed phase and upper clock. -/
def triplingCanonicalLowAnchor (D g : ℕ) : ℕ :=
  ((List.range (2 ^ (g + 1))).find? fun a =>
    (3 ^ D * a + 1) % (2 ^ (g + 1)) == 2 ^ g).getD 0

/-- Checked budgets from the canonical anchors at upper clocks three and four. -/
def triplingClocksThreeFourRows : List TriplingDyadicCycleRow := [
  ⟨13, 3, 29, ⟨.minusFive, 9, 3, 24, 4, 21⟩, ⟨.minusSeventeen, 20, 9, 17, 9, 16⟩⟩,
  ⟨5, 4, 60, ⟨.minusFive, 10, 4, 55, 5, 53⟩, ⟨.minusSeventeen, 64, 37, 49, 9, 48⟩⟩,
  ⟨5, 5, 60, ⟨.minusFive, 11, 4, 55, 5, 53⟩, ⟨.minusSeventeen, 65, 37, 49, 9, 48⟩⟩,
  ⟨7, 5, 36, ⟨.minusFive, 10, 3, 32, 4, 29⟩, ⟨.minusOne, 41, 19, 0, 0, 21⟩⟩,
  ⟨7, 6, 36, ⟨.minusFive, 11, 3, 32, 4, 29⟩, ⟨.minusOne, 42, 19, 0, 0, 21⟩⟩,
  ⟨13, 6, 36, ⟨.minusFive, 12, 3, 19, 12, 24⟩, ⟨.minusSeventeen, 42, 21, 27, 7, 24⟩⟩,
  ⟨13, 7, 36, ⟨.minusFive, 13, 3, 19, 12, 24⟩, ⟨.minusSeventeen, 43, 21, 27, 7, 24⟩⟩,
  ⟨15, 7, 53, ⟨.minusOne, 14, 2, 0, 0, 48⟩, ⟨.minusOne, 60, 29, 0, 0, 31⟩⟩,
  ⟨15, 8, 53, ⟨.minusOne, 15, 2, 0, 0, 48⟩, ⟨.minusOne, 61, 29, 0, 0, 31⟩⟩,
  ⟨5, 8, 53, ⟨.minusFive, 14, 4, 48, 5, 46⟩, ⟨.minusOne, 61, 30, 0, 0, 32⟩⟩,
  ⟨5, 9, 53, ⟨.minusFive, 15, 4, 48, 5, 46⟩, ⟨.minusOne, 62, 30, 0, 0, 32⟩⟩,
  ⟨7, 9, 63, ⟨.minusFive, 14, 3, 59, 4, 56⟩, ⟨.minusOne, 72, 36, 0, 0, 38⟩⟩,
  ⟨7, 10, 63, ⟨.minusFive, 15, 3, 59, 4, 56⟩, ⟨.minusOne, 73, 36, 0, 0, 38⟩⟩,
  ⟨13, 10, 117, ⟨.minusFive, 16, 3, 112, 4, 109⟩, ⟨.minusFive, 127, 71, 106, 4, 103⟩⟩,
  ⟨13, 11, 117, ⟨.minusFive, 17, 3, 112, 4, 109⟩, ⟨.minusFive, 128, 71, 106, 4, 103⟩⟩,
  ⟨15, 11, 76, ⟨.minusOne, 18, 2, 0, 0, 71⟩, ⟨.minusFive, 87, 45, 67, 4, 64⟩⟩,
  ⟨15, 12, 76, ⟨.minusOne, 19, 2, 0, 0, 71⟩, ⟨.minusFive, 88, 45, 67, 4, 64⟩⟩,
  ⟨5, 12, 76, ⟨.minusFive, 18, 4, 71, 5, 69⟩, ⟨.minusFive, 88, 46, 67, 5, 65⟩⟩,
  ⟨5, 13, 76, ⟨.minusFive, 19, 4, 71, 5, 69⟩, ⟨.minusFive, 89, 46, 67, 5, 65⟩⟩,
  ⟨7, 13, 51, ⟨.minusFive, 18, 3, 47, 4, 44⟩, ⟨.minusSeventeen, 64, 31, 38, 10, 38⟩⟩,
  ⟨7, 14, 51, ⟨.minusFive, 19, 3, 47, 4, 44⟩, ⟨.minusSeventeen, 65, 31, 38, 10, 38⟩⟩,
  ⟨13, 14, 136, ⟨.minusFive, 20, 3, 131, 4, 128⟩, ⟨.minusFive, 150, 83, 124, 4, 121⟩⟩,
  ⟨13, 15, 136, ⟨.minusFive, 21, 3, 131, 4, 128⟩, ⟨.minusFive, 151, 83, 124, 4, 121⟩⟩,
  ⟨15, 15, 91, ⟨.minusOne, 22, 2, 0, 0, 86⟩, ⟨.minusOne, 106, 53, 0, 0, 55⟩⟩,
  ⟨15, 16, 91, ⟨.minusOne, 23, 2, 0, 0, 86⟩, ⟨.minusOne, 107, 53, 0, 0, 55⟩⟩,
  ⟨5, 16, 91, ⟨.minusFive, 22, 4, 86, 5, 84⟩, ⟨.minusOne, 107, 54, 0, 0, 56⟩⟩,
  ⟨5, 17, 91, ⟨.minusFive, 23, 4, 86, 5, 84⟩, ⟨.minusOne, 108, 54, 0, 0, 56⟩⟩,
  ⟨7, 17, 147, ⟨.minusFive, 22, 3, 143, 4, 140⟩, ⟨.minusOne, 164, 89, 0, 0, 91⟩⟩,
  ⟨7, 18, 147, ⟨.minusFive, 23, 3, 143, 4, 140⟩, ⟨.minusOne, 165, 89, 0, 0, 91⟩⟩,
  ⟨13, 18, 136, ⟨.minusFive, 24, 3, 131, 4, 128⟩, ⟨.minusFive, 154, 83, 124, 4, 121⟩⟩,
  ⟨13, 19, 136, ⟨.minusFive, 25, 3, 131, 4, 128⟩, ⟨.minusFive, 155, 83, 124, 4, 121⟩⟩,
  ⟨15, 19, 252, ⟨.minusOne, 26, 2, 0, 0, 247⟩, ⟨.minusFive, 271, 156, 232, 5, 230⟩⟩,
  ⟨15, 20, 252, ⟨.minusOne, 27, 2, 0, 0, 247⟩, ⟨.minusFive, 272, 156, 232, 5, 230⟩⟩,
  ⟨5, 20, 252, ⟨.minusFive, 26, 4, 247, 5, 245⟩, ⟨.minusFive, 272, 157, 235, 4, 232⟩⟩,
  ⟨5, 21, 252, ⟨.minusFive, 27, 4, 247, 5, 245⟩, ⟨.minusFive, 273, 157, 235, 4, 232⟩⟩,
  ⟨7, 21, 147, ⟨.minusFive, 26, 3, 143, 4, 140⟩, ⟨.minusOne, 168, 89, 0, 0, 91⟩⟩,
  ⟨7, 22, 147, ⟨.minusFive, 27, 3, 143, 4, 140⟩, ⟨.minusOne, 169, 89, 0, 0, 91⟩⟩,
  ⟨13, 22, 185, ⟨.minusFive, 28, 3, 180, 4, 177⟩, ⟨.minusSeventeen, 207, 115, 170, 10, 170⟩⟩,
  ⟨13, 23, 185, ⟨.minusFive, 29, 3, 180, 4, 177⟩, ⟨.minusSeventeen, 208, 115, 170, 10, 170⟩⟩,
  ⟨15, 23, 228, ⟨.minusOne, 30, 2, 0, 0, 223⟩, ⟨.minusSeventeen, 251, 142, 214, 9, 213⟩⟩,
  ⟨15, 24, 228, ⟨.minusOne, 31, 2, 0, 0, 223⟩, ⟨.minusSeventeen, 252, 142, 214, 9, 213⟩⟩,
  ⟨5, 24, 228, ⟨.minusFive, 30, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 252, 143, 214, 10, 214⟩⟩,
  ⟨5, 25, 228, ⟨.minusFive, 31, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 253, 143, 214, 10, 214⟩⟩,
  ⟨7, 25, 135, ⟨.minusFive, 30, 3, 131, 4, 128⟩, ⟨.minusSeventeen, 160, 84, 126, 7, 123⟩⟩,
  ⟨7, 26, 135, ⟨.minusFive, 31, 3, 131, 4, 128⟩, ⟨.minusSeventeen, 161, 84, 126, 7, 123⟩⟩,
  ⟨13, 26, 269, ⟨.minusFive, 32, 3, 264, 4, 261⟩, ⟨.minusSeventeen, 295, 168, 258, 7, 255⟩⟩,
  ⟨13, 27, 269, ⟨.minusFive, 33, 3, 264, 4, 261⟩, ⟨.minusSeventeen, 296, 168, 258, 7, 255⟩⟩,
  ⟨15, 27, 252, ⟨.minusOne, 34, 2, 0, 0, 247⟩, ⟨.minusFive, 279, 156, 232, 5, 230⟩⟩,
  ⟨15, 28, 252, ⟨.minusOne, 35, 2, 0, 0, 247⟩, ⟨.minusFive, 280, 156, 232, 5, 230⟩⟩,
  ⟨5, 28, 252, ⟨.minusFive, 34, 4, 247, 5, 245⟩, ⟨.minusFive, 280, 157, 235, 4, 232⟩⟩,
  ⟨5, 29, 252, ⟨.minusFive, 35, 4, 247, 5, 245⟩, ⟨.minusFive, 281, 157, 235, 4, 232⟩⟩,
  ⟨7, 29, 231, ⟨.minusFive, 34, 3, 227, 4, 224⟩, ⟨.minusOne, 260, 142, 0, 0, 144⟩⟩,
  ⟨7, 30, 231, ⟨.minusFive, 35, 3, 227, 4, 224⟩, ⟨.minusOne, 261, 142, 0, 0, 144⟩⟩,
  ⟨13, 30, 125, ⟨.minusFive, 36, 3, 120, 4, 117⟩, ⟨.minusFive, 155, 76, 112, 5, 110⟩⟩,
  ⟨13, 31, 125, ⟨.minusFive, 37, 3, 120, 4, 117⟩, ⟨.minusFive, 156, 76, 112, 5, 110⟩⟩,
  ⟨15, 31, 263, ⟨.minusOne, 38, 2, 0, 0, 258⟩, ⟨.minusFive, 294, 163, 244, 4, 241⟩⟩,
  ⟨15, 32, 263, ⟨.minusOne, 39, 2, 0, 0, 258⟩, ⟨.minusFive, 295, 163, 244, 4, 241⟩⟩,
  ⟨5, 32, 263, ⟨.minusFive, 38, 4, 258, 5, 256⟩, ⟨.minusFive, 295, 164, 244, 5, 242⟩⟩,
  ⟨5, 33, 263, ⟨.minusFive, 39, 4, 258, 5, 256⟩, ⟨.minusFive, 296, 164, 244, 5, 242⟩⟩,
  ⟨7, 33, 162, ⟨.minusFive, 38, 3, 158, 4, 155⟩, ⟨.minusFive, 195, 100, 148, 5, 146⟩⟩,
  ⟨7, 34, 162, ⟨.minusFive, 39, 3, 158, 4, 155⟩, ⟨.minusFive, 196, 100, 148, 5, 146⟩⟩,
  ⟨13, 34, 269, ⟨.minusFive, 40, 3, 264, 4, 261⟩, ⟨.minusSeventeen, 303, 168, 258, 7, 255⟩⟩,
  ⟨13, 35, 269, ⟨.minusFive, 41, 3, 264, 4, 261⟩, ⟨.minusSeventeen, 304, 168, 258, 7, 255⟩⟩,
  ⟨15, 35, 228, ⟨.minusOne, 42, 2, 0, 0, 223⟩, ⟨.minusSeventeen, 263, 142, 214, 9, 213⟩⟩,
  ⟨15, 36, 228, ⟨.minusOne, 43, 2, 0, 0, 223⟩, ⟨.minusSeventeen, 264, 142, 214, 9, 213⟩⟩,
  ⟨5, 36, 228, ⟨.minusFive, 42, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 264, 143, 214, 10, 214⟩⟩,
  ⟨5, 37, 228, ⟨.minusFive, 43, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 265, 143, 214, 10, 214⟩⟩,
  ⟨7, 37, 238, ⟨.minusFive, 42, 3, 234, 4, 231⟩, ⟨.minusSeventeen, 275, 149, 225, 9, 224⟩⟩,
  ⟨7, 38, 238, ⟨.minusFive, 43, 3, 234, 4, 231⟩, ⟨.minusSeventeen, 276, 149, 225, 9, 224⟩⟩,
  ⟨13, 38, 269, ⟨.minusFive, 44, 3, 264, 4, 261⟩, ⟨.minusSeventeen, 307, 168, 258, 7, 255⟩⟩,
  ⟨13, 39, 269, ⟨.minusFive, 45, 3, 264, 4, 261⟩, ⟨.minusSeventeen, 308, 168, 258, 7, 255⟩⟩,
  ⟨15, 39, 370, ⟨.minusOne, 46, 2, 0, 0, 365⟩, ⟨.minusOne, 409, 229, 0, 0, 231⟩⟩,
  ⟨31, 2, 27, ⟨.minusSeventeen, 17, 9, 17, 7, 14⟩, ⟨.minusOne, 18, 5, 0, 0, 18⟩⟩,
  ⟨21, 2, 28, ⟨.minusSeventeen, 7, 3, 17, 8, 15⟩, ⟨.minusSeventeen, 26, 13, 20, 6, 16⟩⟩,
  ⟨21, 3, 28, ⟨.minusSeventeen, 8, 3, 17, 8, 15⟩, ⟨.minusSeventeen, 27, 13, 20, 6, 16⟩⟩,
  ⟨7, 4, 25, ⟨.minusFive, 9, 3, 21, 4, 18⟩, ⟨.minusSeventeen, 28, 14, 17, 7, 14⟩⟩,
  ⟨13, 4, 33, ⟨.minusFive, 10, 3, 28, 4, 25⟩, ⟨.minusFive, 37, 18, 25, 5, 23⟩⟩,
  ⟨13, 5, 33, ⟨.minusFive, 11, 3, 28, 4, 25⟩, ⟨.minusFive, 38, 18, 25, 5, 23⟩⟩,
  ⟨15, 5, 53, ⟨.minusOne, 12, 2, 0, 0, 48⟩, ⟨.minusOne, 58, 29, 0, 0, 31⟩⟩,
  ⟨15, 6, 53, ⟨.minusOne, 13, 2, 0, 0, 48⟩, ⟨.minusOne, 59, 29, 0, 0, 31⟩⟩,
  ⟨5, 6, 53, ⟨.minusFive, 12, 4, 48, 5, 46⟩, ⟨.minusOne, 59, 30, 0, 0, 32⟩⟩,
  ⟨5, 7, 53, ⟨.minusFive, 13, 4, 48, 5, 46⟩, ⟨.minusOne, 60, 30, 0, 0, 32⟩⟩,
  ⟨23, 7, 71, ⟨.minusSeventeen, 20, 8, 63, 6, 59⟩, ⟨.minusOne, 78, 40, 0, 0, 42⟩⟩,
  ⟨23, 8, 71, ⟨.minusSeventeen, 21, 8, 63, 6, 59⟩, ⟨.minusOne, 79, 40, 0, 0, 42⟩⟩,
  ⟨29, 8, 58, ⟨.minusOne, 16, 2, 0, 0, 52⟩, ⟨.minusFive, 66, 33, 49, 4, 46⟩⟩,
  ⟨29, 9, 58, ⟨.minusOne, 17, 2, 0, 0, 52⟩, ⟨.minusFive, 67, 33, 49, 4, 46⟩⟩,
  ⟨31, 9, 47, ⟨.minusSeventeen, 24, 9, 37, 7, 34⟩, ⟨.minusFive, 56, 26, 34, 7, 34⟩⟩,
  ⟨31, 10, 47, ⟨.minusSeventeen, 25, 9, 37, 7, 34⟩, ⟨.minusFive, 57, 26, 34, 7, 34⟩⟩,
  ⟨21, 10, 108, ⟨.minusSeventeen, 15, 3, 97, 8, 95⟩, ⟨.minusSeventeen, 118, 66, 93, 10, 93⟩⟩,
  ⟨21, 11, 108, ⟨.minusSeventeen, 16, 3, 97, 8, 95⟩, ⟨.minusSeventeen, 119, 66, 93, 10, 93⟩⟩,
  ⟨7, 11, 108, ⟨.minusFive, 16, 3, 104, 4, 101⟩, ⟨.minusSeventeen, 119, 67, 104, 4, 98⟩⟩,
  ⟨7, 12, 108, ⟨.minusFive, 17, 3, 104, 4, 101⟩, ⟨.minusSeventeen, 120, 67, 104, 4, 98⟩⟩,
  ⟨13, 12, 117, ⟨.minusFive, 18, 3, 112, 4, 109⟩, ⟨.minusFive, 129, 71, 106, 4, 103⟩⟩,
  ⟨13, 13, 117, ⟨.minusFive, 19, 3, 112, 4, 109⟩, ⟨.minusFive, 130, 71, 106, 4, 103⟩⟩,
  ⟨15, 13, 91, ⟨.minusOne, 20, 2, 0, 0, 86⟩, ⟨.minusOne, 104, 53, 0, 0, 55⟩⟩,
  ⟨15, 14, 91, ⟨.minusOne, 21, 2, 0, 0, 86⟩, ⟨.minusOne, 105, 53, 0, 0, 55⟩⟩,
  ⟨5, 14, 91, ⟨.minusFive, 20, 4, 86, 5, 84⟩, ⟨.minusOne, 105, 54, 0, 0, 56⟩⟩,
  ⟨5, 15, 91, ⟨.minusFive, 21, 4, 86, 5, 84⟩, ⟨.minusOne, 106, 54, 0, 0, 56⟩⟩,
  ⟨23, 15, 105, ⟨.minusSeventeen, 28, 8, 97, 6, 93⟩, ⟨.minusSeventeen, 120, 64, 93, 8, 91⟩⟩,
  ⟨23, 16, 105, ⟨.minusSeventeen, 29, 8, 97, 6, 93⟩, ⟨.minusSeventeen, 121, 64, 93, 8, 91⟩⟩,
  ⟨29, 16, 145, ⟨.minusOne, 24, 2, 0, 0, 139⟩, ⟨.minusFive, 161, 88, 130, 5, 128⟩⟩,
  ⟨29, 17, 145, ⟨.minusOne, 25, 2, 0, 0, 139⟩, ⟨.minusFive, 162, 88, 130, 5, 128⟩⟩,
  ⟨31, 17, 126, ⟨.minusSeventeen, 32, 9, 116, 7, 113⟩, ⟨.minusSeventeen, 143, 77, 115, 7, 112⟩⟩,
  ⟨31, 18, 126, ⟨.minusSeventeen, 33, 9, 116, 7, 113⟩, ⟨.minusSeventeen, 144, 77, 115, 7, 112⟩⟩,
  ⟨21, 18, 147, ⟨.minusSeventeen, 23, 3, 136, 8, 134⟩, ⟨.minusOne, 165, 88, 0, 0, 90⟩⟩,
  ⟨21, 19, 147, ⟨.minusSeventeen, 24, 3, 136, 8, 134⟩, ⟨.minusOne, 166, 88, 0, 0, 90⟩⟩,
  ⟨7, 19, 147, ⟨.minusFive, 24, 3, 143, 4, 140⟩, ⟨.minusOne, 166, 89, 0, 0, 91⟩⟩,
  ⟨7, 20, 147, ⟨.minusFive, 25, 3, 143, 4, 140⟩, ⟨.minusOne, 167, 89, 0, 0, 91⟩⟩,
  ⟨13, 20, 269, ⟨.minusFive, 26, 3, 264, 4, 261⟩, ⟨.minusSeventeen, 289, 168, 258, 7, 255⟩⟩,
  ⟨13, 21, 269, ⟨.minusFive, 27, 3, 264, 4, 261⟩, ⟨.minusSeventeen, 290, 168, 258, 7, 255⟩⟩,
  ⟨15, 21, 152, ⟨.minusOne, 28, 2, 0, 0, 147⟩, ⟨.minusFive, 173, 93, 139, 4, 136⟩⟩,
  ⟨15, 22, 152, ⟨.minusOne, 29, 2, 0, 0, 147⟩, ⟨.minusFive, 174, 93, 139, 4, 136⟩⟩,
  ⟨5, 22, 152, ⟨.minusFive, 28, 4, 147, 5, 145⟩, ⟨.minusFive, 174, 94, 139, 5, 137⟩⟩,
  ⟨5, 23, 152, ⟨.minusFive, 29, 4, 147, 5, 145⟩, ⟨.minusFive, 175, 94, 139, 5, 137⟩⟩,
  ⟨23, 23, 357, ⟨.minusSeventeen, 36, 8, 349, 6, 345⟩, ⟨.minusSeventeen, 380, 223, 346, 6, 342⟩⟩,
  ⟨23, 24, 357, ⟨.minusSeventeen, 37, 8, 349, 6, 345⟩, ⟨.minusSeventeen, 381, 223, 346, 6, 342⟩⟩,
  ⟨29, 24, 176, ⟨.minusOne, 32, 2, 0, 0, 170⟩, ⟨.minusOne, 200, 106, 0, 0, 108⟩⟩,
  ⟨29, 25, 176, ⟨.minusOne, 33, 2, 0, 0, 170⟩, ⟨.minusOne, 201, 106, 0, 0, 108⟩⟩,
  ⟨31, 25, 237, ⟨.minusSeventeen, 40, 9, 227, 7, 224⟩, ⟨.minusSeventeen, 262, 147, 225, 7, 222⟩⟩,
  ⟨31, 26, 237, ⟨.minusSeventeen, 41, 9, 227, 7, 224⟩, ⟨.minusSeventeen, 263, 147, 225, 7, 222⟩⟩,
  ⟨21, 26, 246, ⟨.minusSeventeen, 31, 3, 235, 8, 233⟩, ⟨.minusFive, 272, 152, 226, 5, 224⟩⟩,
  ⟨21, 27, 246, ⟨.minusSeventeen, 32, 3, 235, 8, 233⟩, ⟨.minusFive, 273, 152, 226, 5, 224⟩⟩,
  ⟨7, 27, 246, ⟨.minusFive, 32, 3, 242, 4, 239⟩, ⟨.minusFive, 273, 153, 229, 4, 226⟩⟩,
  ⟨7, 28, 246, ⟨.minusFive, 33, 3, 242, 4, 239⟩, ⟨.minusFive, 274, 153, 229, 4, 226⟩⟩,
  ⟨13, 28, 185, ⟨.minusFive, 34, 3, 180, 4, 177⟩, ⟨.minusSeventeen, 213, 115, 170, 10, 170⟩⟩,
  ⟨13, 29, 185, ⟨.minusFive, 35, 3, 180, 4, 177⟩, ⟨.minusSeventeen, 214, 115, 170, 10, 170⟩⟩,
  ⟨15, 29, 228, ⟨.minusOne, 36, 2, 0, 0, 223⟩, ⟨.minusSeventeen, 257, 142, 214, 9, 213⟩⟩,
  ⟨15, 30, 228, ⟨.minusOne, 37, 2, 0, 0, 223⟩, ⟨.minusSeventeen, 258, 142, 214, 9, 213⟩⟩,
  ⟨5, 30, 228, ⟨.minusFive, 36, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 258, 143, 214, 10, 214⟩⟩,
  ⟨5, 31, 228, ⟨.minusFive, 37, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 259, 143, 214, 10, 214⟩⟩,
  ⟨23, 31, 273, ⟨.minusSeventeen, 44, 8, 265, 6, 261⟩, ⟨.minusSeventeen, 304, 170, 258, 9, 257⟩⟩,
  ⟨23, 32, 273, ⟨.minusSeventeen, 45, 8, 265, 6, 261⟩, ⟨.minusSeventeen, 305, 170, 258, 9, 257⟩⟩,
  ⟨29, 32, 183, ⟨.minusOne, 40, 2, 0, 0, 177⟩, ⟨.minusSeventeen, 215, 113, 170, 8, 168⟩⟩,
  ⟨29, 33, 183, ⟨.minusOne, 41, 2, 0, 0, 177⟩, ⟨.minusSeventeen, 216, 113, 170, 8, 168⟩⟩,
  ⟨31, 33, 237, ⟨.minusSeventeen, 48, 9, 227, 7, 224⟩, ⟨.minusSeventeen, 270, 147, 225, 7, 222⟩⟩,
  ⟨31, 34, 237, ⟨.minusSeventeen, 49, 9, 227, 7, 224⟩, ⟨.minusSeventeen, 271, 147, 225, 7, 222⟩⟩,
  ⟨21, 34, 250, ⟨.minusSeventeen, 39, 3, 239, 8, 237⟩, ⟨.minusOne, 284, 153, 0, 0, 155⟩⟩,
  ⟨21, 35, 250, ⟨.minusSeventeen, 40, 3, 239, 8, 237⟩, ⟨.minusOne, 285, 153, 0, 0, 155⟩⟩,
  ⟨7, 35, 250, ⟨.minusFive, 40, 3, 246, 4, 243⟩, ⟨.minusOne, 285, 154, 0, 0, 156⟩⟩,
  ⟨7, 36, 250, ⟨.minusFive, 41, 3, 246, 4, 243⟩, ⟨.minusOne, 286, 154, 0, 0, 156⟩⟩,
  ⟨13, 36, 269, ⟨.minusFive, 42, 3, 264, 4, 261⟩, ⟨.minusSeventeen, 305, 168, 258, 7, 255⟩⟩,
  ⟨13, 37, 269, ⟨.minusFive, 43, 3, 264, 4, 261⟩, ⟨.minusSeventeen, 306, 168, 258, 7, 255⟩⟩,
  ⟨15, 37, 228, ⟨.minusOne, 44, 2, 0, 0, 223⟩, ⟨.minusSeventeen, 265, 142, 214, 9, 213⟩⟩,
  ⟨15, 38, 228, ⟨.minusOne, 45, 2, 0, 0, 223⟩, ⟨.minusSeventeen, 266, 142, 214, 9, 213⟩⟩,
  ⟨5, 38, 228, ⟨.minusFive, 44, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 266, 143, 214, 10, 214⟩⟩,
  ⟨5, 39, 228, ⟨.minusFive, 45, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 267, 143, 214, 10, 214⟩⟩,
  ⟨23, 39, 357, ⟨.minusSeventeen, 52, 8, 349, 6, 345⟩, ⟨.minusSeventeen, 396, 223, 346, 6, 342⟩⟩
]

private theorem triplingClocksThreeFourRows_checked :
    triplingClocksThreeFourRows.all (fun r => decide r.certified) = true := by decide

def TriplingClocksThreeFourTailCovered (b : ℕ) : Prop :=
  ∃ r ∈ triplingClocksThreeFourRows, ∃ t, 0 < t ∧ r.target.value t = b

theorem triplingAgreement_of_clocksThreeFourTailCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClocksThreeFourTailCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨r, hr, t, ht, rfl⟩ := h
  have hcert := of_decide_eq_true ((List.all_eq_true.mp triplingClocksThreeFourRows_checked) r hr)
  exact triplingAgreement_of_dyadicCycleBudget hp hW r.left r.right ht hcert.1 hcert.2.1 hcert.2.2 hbelow

private theorem triplingClocksThreeFourRows_lookup :
    ∀ (d : Fin 40) (i j : Fin 2), 10 ≤ d.val →
      ∃ r ∈ triplingClocksThreeFourRows, r.depth = d.val ∧
        r.anchor = triplingCanonicalLowAnchor (d.val + 2 + i.val) (3 + j.val) ∧
        0 < r.anchor ∧ r.lift ≤ 389 := by decide

private theorem triplingLowAnchor_two {D : ℕ} (hD : D ≤ 42) :
    triplingCanonicalLowAnchor D 2 = triplingClockTwoAnchor D := by
  have h : ∀ d : Fin 43, triplingCanonicalLowAnchor d.val 2 = triplingClockTwoAnchor d.val := by decide
  exact h ⟨D, by omega⟩

/-- For each of the three smallest clocks, both phases at depths 10–39 have
a canonical signed return from precision 389 onward. -/
theorem triplingAgreement_of_lowCanonicalLongTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D g u : ℕ} (hd : 10 ≤ d) (hmax : d < 40)
    (hD : D = d + 2 ∨ D = d + 3) (hlo : 2 ≤ g) (hhi : g ≤ 4)
    (hu : 2 ^ 389 ∣ u + triplingCanonicalLowAnchor D g)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases hg : g = 2
  · have hD' : D ≤ 42 := by rcases hD with h | h <;> omega
    rw [hg, triplingLowAnchor_two hD'] at hu
    exact triplingAgreement_of_clockTwoCanonicalLongTail hp hW hd hmax hu hbelow
  let i : Fin 2 := ⟨D - (d + 2), by rcases hD with h | h <;> omega⟩
  let j : Fin 2 := ⟨g - 3, by omega⟩
  have hi : d + 2 + i.val = D := by dsimp only [i]; rcases hD with h | h <;> omega
  have hj : 3 + j.val = g := by dsimp only [j]; omega
  obtain ⟨r, hr, hrd, hra, hpos, hlift⟩ := triplingClocksThreeFourRows_lookup ⟨d, hmax⟩ i j hd
  change r.anchor = triplingCanonicalLowAnchor (d + 2 + i.val) (3 + j.val) at hra
  rw [hi, hj] at hra
  rw [← hra] at hu
  obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow 2 hlift).trans hu
  have ht0 : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
    omega
  have hvalue : r.target.value t = 2 ^ d * u := by
    dsimp [TriplingDyadicCycleRow.target, TriplingSignedLift.value, TriplingSignedLift.stride]
    rw [hrd, pow_add, mul_one, mul_assoc, ← ht, ← Nat.mul_sub]
    congr 1
    omega
  exact triplingAgreement_of_clocksThreeFourTailCovered hp hW ⟨r, hr, t, ht0, hvalue⟩ hbelow

#print axioms triplingAgreement_of_clocksThreeFourTailCovered
#print axioms triplingAgreement_of_lowCanonicalLongTail

end CollatzConjecture
