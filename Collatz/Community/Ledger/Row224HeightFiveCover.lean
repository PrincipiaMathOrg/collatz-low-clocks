import Collatz.Community.Ledger.LowRowAffineCover

namespace CollatzConjecture.Row224HeightFiveCover

open ThreeHeightSixGateCertificates (value)
open LowRowAffineCover

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

/-- Row 224 helpers have height three or four. Row 314 keeps the plain Cheap7 guard. -/
def deny : List (ℕ × ℕ) := [(128,20)]

def cap : ℕ := 2^28

private def book : List Leaf := [
  ⟨0, 9, 8, [
    ⟨⟨574804, 7077888⟩, 18, false⟩,
    ⟨⟨55180756, 679477248⟩, 23, false⟩,
    ⟨⟨4364884, 53747712⟩, 13, true⟩,
    ⟨⟨1765809010, 21743271936⟩, 28, true⟩,
    ⟨⟨82772308, 1019215872⟩, 22, true⟩
  ]⟩,
  ⟨1, 9, 8, [
    ⟨⟨226900, 1179648⟩, 17, false⟩,
    ⟨⟨929383858, 4831838208⟩, 29, true⟩,
    ⟨⟨21780820, 113246208⟩, 22, false⟩,
    ⟨⟨535285482292, 2783138807808⟩, 35, true⟩,
    ⟨⟨5575891060, 28991029248⟩, 30, true⟩
  ]⟩,
  ⟨2, 9, 8, [
    ⟨⟨357940, 1179648⟩, 17, false⟩,
    ⟨⟨6597554644, 21743271936⟩, 28, true⟩,
    ⟨⟨68724532, 226492416⟩, 23, true⟩,
    ⟨⟨6442930, 21233664⟩, 18, true⟩
  ]⟩,
  ⟨3, 9, 8, [
    ⟨⟨1956052, 4718592⟩, 19, false⟩,
    ⟨⟨1502247124, 3623878656⟩, 27, false⟩,
    ⟨⟨8802226, 21233664⟩, 18, true⟩
  ]⟩,
  ⟨4, 9, 8, [
    ⟨⟨19378, 36864⟩, 12, false⟩,
    ⟨⟨22323412, 42467328⟩, 19, false⟩,
    ⟨⟨1462987222228, 2783138807808⟩, 35, true⟩,
    ⟨⟨81277429042, 154618822656⟩, 34, false⟩,
    ⟨⟨121916143828, 231928233984⟩, 33, true⟩,
    ⟨⟨487665580852, 927712935936⟩, 35, false⟩,
    ⟨⟨162555193396, 309237645312⟩, 35, true⟩
  ]⟩,
  ⟨5, 9, 8, [
    ⟨⟨48074068, 75497472⟩, 23, false⟩,
    ⟨⟨2595999700, 4076863488⟩, 24, true⟩,
    ⟨⟨12306962260, 19327352832⟩, 31, true⟩,
    ⟨⟨196911545842, 309237645312⟩, 35, false⟩,
    ⟨⟨384592852, 603979776⟩, 26, true⟩
  ]⟩,
  ⟨6, 9, 8, [
    ⟨⟨5293396, 7077888⟩, 18, false⟩,
    ⟨⟨56462770, 75497472⟩, 23, false⟩,
    ⟨⟨16261323634, 21743271936⟩, 28, true⟩,
    ⟨⟨762249556, 1019215872⟩, 22, true⟩
  ]⟩,
  ⟨7, 9, 8, [
    ⟨⟨32425300, 37748736⟩, 22, false⟩,
    ⟨⟨18676975924, 21743271936⟩, 28, true⟩,
    ⟨⟨49805269300, 57982058496⟩, 31, true⟩
  ]⟩,
  ⟨8, 9, 8, [
    ⟨⟨9154900, 9437184⟩, 20, false⟩,
    ⟨⟨41197042, 42467328⟩, 19, false⟩,
    ⟨⟨74996824276, 77309411328⟩, 33, false⟩,
    ⟨⟨6866164, 7077888⟩, 18, true⟩
  ]⟩
]

private def leaf (r : Fin 9) : Leaf :=
  book[r.val]'(by simpa only [book, List.length_cons, List.length_nil] using r.isLt)

private theorem checked : ∀ r : Fin 9,
    (leaf r).seed = r.val ∧ (leaf r).period = 9 ∧ (leaf r).Valid 1684 2304 cap deny := by
  decide +kernel

/-- Every coefficient of the literal row-224 height-five family has a positive
affine purchase using only eligible lower-height row-224 or plain row-314 gates. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (buy : Buy cap deny P (1684 + 2304*t)) :
    P (1684+2304*t) ↔ P (9*(1684+2304*t)-1) := by
  let addr : Fin 9 := ⟨t % 9, Nat.mod_lt _ (by decide)⟩
  obtain ⟨seed, period, valid⟩ := checked addr
  have formula : value ((leaf addr).source 1684 2304) (t/9) = 1684+2304*t := by
    change 1684 + 2304*(leaf addr).seed + (2304*(leaf addr).period)*(t/9) = _
    rw [seed, period]
    change 1684 + 2304*(t % 9) + (2304*9)*(t/9) = _
    have split := Nat.mod_add_div t 9
    omega
  rw [← formula] at buy ⊢
  exact Leaf.pay inv valid (t/9) buy

#print axioms pay
end CollatzConjecture.Row224HeightFiveCover
