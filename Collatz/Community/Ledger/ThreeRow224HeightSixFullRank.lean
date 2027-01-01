import Collatz.Community.Ledger.ThreeRow224HeightSixExtraA
import Collatz.Community.Ledger.ThreeRow224HeightSixExtraB

/-! # Complete 318-leaf closure of Row 224 exact height 6 at `ThreeRow224HeightSixRank.W`

Combines the 105 verified leaves of `ThreeRow224HeightSixRank` (893/1024 of height 6) with the
213 new leaves of `ThreeRow224HeightSixExtraA` and `ThreeRow224HeightSixExtraB` via an explicit
633-node binary/ternary `Partition` tree (0 uncovered residues, 0 overlaps mod `3 * 2^18 = 786432`),
closing **100% of row 224 exact height 6** (`2^6 ∥ 56 + 72 * k`, every cofactor `t : ℕ`) at the
**exact same rank** `ThreeRow224HeightSixRank.W` (zero additional `K`-lift, zero row-303 h5–6
helpers, zero row-224 h6 helpers).

## Main results
* `allLeaves_valid`: every one of the 318 leaves satisfies `Leaf.Valid'` (with `Safe'` helpers).
* `h224six_all_paid`: for every `t : ℕ`, `P (2836 + 4608 * t) ↔ P (9 * (2836 + 4608 * t) - 1)`
  from shortcut-invariance and `TriplingAgreementBelowWith ThreeRow224HeightSixRank.W P`.
* `residue_agreement_iff_remaining`: global residue agreement at `ThreeRow224HeightSixRank.W`
  reduces strictly to the remaining callbacks with **all of row 224 exact height 6 removed**
  (row 224 retains only heights 3, 4, 5, 7).
-/

namespace CollatzConjecture.ThreeRow224HeightSixFullRank
open TriplingNineStackedThree
open ThreeHeightFourNineRank (Nine)
open ThreeHeightSixGateCertificates (Height6 Leaf value)
open ThreeRow224HeightSixCertificates (H224six leaf_valid)
open ThreeRow224HeightSixExtraA (extraA extraA_valid)
open ThreeRow224HeightSixExtraB (extraB extraB_valid)
open ThreeRow224HeightSixRank (W)
open private new_receipt from Collatz.Community.Ledger.ThreeRow224HeightSixRank

set_option maxRecDepth 60000
set_option maxHeartbeats 8000000

def allLeaves : List Leaf :=
  ThreeRow224HeightSixCertificates.leaves ++ extraA ++ extraB

theorem allLeaves_valid {l : Leaf} (mem : l ∈ allLeaves) :
    ThreeRow224HeightSixCertificates.Leaf.Valid' l ∧ l.seed < l.period := by
  unfold allLeaves at mem
  simp only [List.mem_append] at mem
  rcases mem with (h | h) | h
  · exact ⟨(leaf_valid h).1, (leaf_valid h).2.1⟩
  · exact extraA_valid h
  · exact extraB_valid h

private inductive Partition where
  | leaf (index : ℕ)
  | split2 (even odd : Partition)
  | split3 (r0 r1 r2 : Partition)

private def Partition.valid : Partition → ℕ → ℕ → Bool
  | .leaf i, a, p =>
    match allLeaves[i]? with
    | some l => decide (l.seed = a ∧ l.period = p)
    | none => false
  | .split2 e o, a, p =>
    e.valid a (2 * p) && o.valid (a + p) (2 * p)
  | .split3 r0 r1 r2, a, p =>
    r0.valid a (3 * p) && r1.valid (a + p) (3 * p) && r2.valid (a + 2 * p) (3 * p)

private def partition : Partition :=
  (.split2 (.split2 (.split2 (.split2 (.split2 (.leaf 3) (.split2 (.split2 (.split2 (.split2 (.leaf 50) (.leaf 114)) (.split2 (.split2 (.leaf 80) (.leaf 128)) (.split2 (.split2 (.split2 (.leaf 171) (.leaf 172)) (.split2 (.leaf 173) (.split2 (.leaf 206) (.leaf 207)))) (.leaf 81)))) (.leaf 15)) (.leaf 9))) (.split2 (.leaf 4) (.split2 (.split2 (.leaf 16) (.leaf 17)) (.split2 (.leaf 18) (.split2 (.leaf 30) (.split2 (.leaf 51) (.split2 (.split2 (.split2 (.split2 (.split2 (.leaf 258) (.leaf 281)) (.split2 (.split2 (.split2 (.leaf 298) (.leaf 299)) (.leaf 290)) (.leaf 259))) (.leaf 202)) (.split2 (.split2 (.split2 (.leaf 260) (.leaf 282)) (.split2 (.leaf 283) (.leaf 284))) (.split2 (.split2 (.leaf 285) (.leaf 261)) (.split2 (.leaf 262) (.split2 (.leaf 291) (.leaf 292)))))) (.split2 (.split2 (.leaf 203) (.leaf 204)) (.split2 (.split2 (.leaf 232) (.leaf 233)) (.leaf 205)))))))))) (.leaf 0)) (.split2 (.split2 (.split2 (.split2 (.split2 (.split2 (.leaf 31) (.split2 (.leaf 52) (.leaf 53))) (.split2 (.split2 (.leaf 110) (.split2 (.leaf 82) (.leaf 83))) (.leaf 108))) (.split2 (.split2 (.leaf 32) (.leaf 33)) (.leaf 19))) (.split2 (.split2 (.split2 (.split2 (.leaf 54) (.split2 (.leaf 84) (.leaf 131))) (.split2 (.split2 (.leaf 85) (.leaf 129)) (.leaf 116))) (.split2 (.split2 (.leaf 55) (.split2 (.leaf 86) (.leaf 87))) (.leaf 34))) (.split2 (.split2 (.split2 (.split2 (.split2 (.split2 (.split2 (.leaf 214) (.leaf 215)) (.split2 (.leaf 216) (.leaf 217))) (.split2 (.leaf 188) (.leaf 189))) (.split2 (.split2 (.split2 (.leaf 218) (.leaf 219)) (.leaf 190)) (.split2 (.leaf 191) (.split2 (.leaf 220) (.leaf 221))))) (.split2 (.leaf 124) (.leaf 88))) (.split2 (.split2 (.leaf 89) (.leaf 130)) (.leaf 119))) (.split2 (.split2 (.leaf 111) (.leaf 56)) (.split2 (.split2 (.leaf 90) (.leaf 91)) (.leaf 121)))))) (.split2 (.split2 (.split2 (.leaf 20) (.split2 (.split2 (.split2 (.leaf 92) (.leaf 127)) (.split2 (.split2 (.split2 (.leaf 193) (.leaf 194)) (.leaf 165)) (.split2 (.leaf 166) (.leaf 167)))) (.split2 (.leaf 113) (.leaf 57)))) (.split2 (.split2 (.split2 (.split2 (.leaf 141) (.split2 (.leaf 158) (.leaf 159))) (.split2 (.leaf 93) (.leaf 132))) (.split2 (.leaf 58) (.split2 (.split2 (.split2 (.leaf 197) (.split2 (.leaf 228) (.leaf 229))) (.split2 (.leaf 198) (.leaf 199))) (.split2 (.leaf 169) (.split2 (.split2 (.leaf 230) (.split2 (.leaf 254) (.leaf 255))) (.leaf 200)))))) (.split2 (.split2 (.leaf 139) (.split2 (.split2 (.leaf 186) (.leaf 187)) (.leaf 155))) (.split2 (.split2 (.leaf 123) (.leaf 94)) (.split2 (.leaf 147) (.split2 (.split2 (.leaf 201) (.split2 (.split2 (.leaf 256) (.leaf 257)) (.leaf 231))) (.leaf 170))))))) (.split2 (.split2 (.split2 (.leaf 35) (.split2 (.leaf 59) (.split2 (.leaf 95) (.split2 (.leaf 149) (.split2 (.split2 (.split2 (.leaf 236) (.leaf 237)) (.leaf 209)) (.leaf 174)))))) (.split2 (.leaf 36) (.split2 (.leaf 60) (.leaf 61)))) (.split2 (.split2 (.split2 (.split2 (.split2 (.leaf 182) (.split2 (.split2 (.leaf 246) (.leaf 247)) (.leaf 213))) (.leaf 152)) (.split2 (.split2 (.leaf 183) (.leaf 184)) (.leaf 153))) (.split2 (.split2 (.leaf 122) (.leaf 96)) (.split2 (.leaf 97) (.leaf 135)))) (.split2 (.split2 (.split2 (.leaf 98) (.leaf 99)) (.leaf 62)) (.split2 (.leaf 63) (.split2 (.split2 (.leaf 148) (.split2 (.split2 (.leaf 208) (.split2 (.leaf 234) (.split2 (.leaf 288) (.split2 (.leaf 294) (.split2 (.leaf 300) (.split3 (.leaf 301) (.leaf 302) (.leaf 303))))))) (.split2 (.split2 (.leaf 274) (.leaf 275)) (.split2 (.leaf 235) (.leaf 276))))) (.leaf 100)))))))) (.split2 (.split2 (.split2 (.leaf 10) (.split2 (.split2 (.split2 (.split2 (.leaf 101) (.leaf 126)) (.split2 (.leaf 146) (.split2 (.leaf 163) (.leaf 164)))) (.split2 (.leaf 64) (.split2 (.leaf 102) (.leaf 134)))) (.leaf 21))) (.split2 (.split2 (.split2 (.split2 (.split2 (.leaf 103) (.leaf 125)) (.split2 (.split2 (.split2 (.leaf 192) (.split2 (.leaf 222) (.leaf 223))) (.leaf 162)) (.leaf 145))) (.split2 (.split2 (.leaf 142) (.split2 (.leaf 160) (.leaf 161))) (.split2 (.leaf 104) (.leaf 133)))) (.split2 (.leaf 136) (.leaf 137))) (.split2 (.split2 (.leaf 150) (.split2 (.leaf 175) (.leaf 176))) (.split2 (.leaf 151) (.split2 (.leaf 177) (.split2 (.leaf 210) (.split2 (.split2 (.leaf 263) (.leaf 264)) (.split2 (.leaf 265) (.leaf 266))))))))) (.split2 (.leaf 5) (.split2 (.split2 (.split2 (.split2 (.split2 (.split2 (.leaf 211) (.split2 (.leaf 238) (.leaf 239))) (.split2 (.leaf 212) (.split2 (.split2 (.leaf 267) (.leaf 268)) (.split2 (.split2 (.split2 (.split2 (.split2 (.split3 (.leaf 307) (.leaf 308) (.leaf 309)) (.leaf 310)) (.split2 (.leaf 311) (.leaf 312))) (.leaf 293)) (.leaf 286)) (.leaf 269))))) (.split2 (.leaf 178) (.split2 (.split2 (.split2 (.leaf 270) (.leaf 271)) (.leaf 240)) (.split2 (.split2 (.split2 (.leaf 273) (.leaf 287)) (.leaf 272)) (.leaf 241))))) (.split2 (.split2 (.leaf 179) (.split2 (.split2 (.leaf 242) (.leaf 243)) (.split2 (.leaf 244) (.leaf 245)))) (.split2 (.leaf 180) (.leaf 181)))) (.split2 (.split2 (.leaf 138) (.split2 (.leaf 154) (.split2 (.split2 (.split2 (.leaf 248) (.leaf 249)) (.split2 (.leaf 250) (.leaf 251))) (.leaf 185)))) (.split2 (.leaf 65) (.leaf 120)))) (.split2 (.split2 (.split2 (.leaf 66) (.leaf 67)) (.leaf 37)) (.split2 (.split2 (.leaf 140) (.split2 (.leaf 156) (.leaf 157))) (.leaf 38)))))))) (.split2 (.split2 (.split2 (.split2 (.split2 (.split2 (.leaf 22) (.split2 (.split2 (.leaf 68) (.leaf 115)) (.split2 (.split2 (.leaf 143) (.leaf 144)) (.leaf 69)))) (.leaf 11)) (.split2 (.split2 (.split2 (.leaf 39) (.leaf 106)) (.split2 (.split2 (.leaf 70) (.leaf 71)) (.leaf 40))) (.split2 (.leaf 23) (.leaf 24)))) (.split2 (.split2 (.leaf 12) (.split2 (.split2 (.leaf 41) (.split2 (.leaf 72) (.leaf 118))) (.leaf 25))) (.split2 (.split2 (.split2 (.leaf 105) (.split2 (.leaf 73) (.split2 (.split2 (.leaf 168) (.split2 (.split2 (.leaf 224) (.split2 (.leaf 252) (.leaf 277))) (.leaf 195))) (.split2 (.split2 (.leaf 196) (.split2 (.leaf 225) (.split2 (.leaf 278) (.leaf 253)))) (.split2 (.split2 (.leaf 226) (.leaf 227)) (.split2 (.split2 (.leaf 279) (.leaf 280)) (.split2 (.split2 (.split2 (.leaf 295) (.leaf 296)) (.leaf 289)) (.split2 (.split2 (.split2 (.leaf 304) (.split2 (.leaf 314) (.leaf 315))) (.split2 (.split2 (.leaf 316) (.leaf 317)) (.leaf 313))) (.split2 (.split2 (.leaf 305) (.leaf 306)) (.leaf 297)))))))))) (.split2 (.leaf 42) (.leaf 43))) (.leaf 13)))) (.leaf 1)) (.split2 (.split2 (.split2 (.leaf 6) (.split2 (.split2 (.split2 (.split2 (.leaf 74) (.leaf 75)) (.leaf 107)) (.leaf 26)) (.split2 (.leaf 27) (.split2 (.leaf 44) (.split2 (.leaf 76) (.leaf 77)))))) (.leaf 2)) (.split2 (.split2 (.split2 (.split2 (.split2 (.leaf 45) (.leaf 46)) (.split2 (.leaf 47) (.leaf 48))) (.leaf 14)) (.split2 (.split2 (.split2 (.leaf 49) (.split2 (.leaf 78) (.leaf 117))) (.leaf 28)) (.split2 (.leaf 29) (.split2 (.split2 (.leaf 112) (.leaf 79)) (.leaf 109))))) (.split2 (.leaf 7) (.leaf 8))))))

private theorem checkedPartition : partition.valid 0 1 = true := by
  decide +kernel

private theorem Partition.sound {tree : Partition} {a p t : ℕ}
    (ok : tree.valid a p = true) :
    ∃ l ∈ allLeaves, ∃ v : ℕ, a + p * t = l.seed + l.period * v := by
  induction tree generalizing a p t with
  | leaf i =>
    unfold Partition.valid at ok
    cases h : allLeaves[i]? with
    | none => simp [h] at ok
    | some l =>
      rw [h] at ok
      obtain ⟨hs, hq⟩ := of_decide_eq_true ok
      exact ⟨l, List.mem_of_getElem? h, t, by rw [hs, hq]⟩
  | split2 e o ihE ihO =>
    obtain ⟨okE, okO⟩ := Bool.and_eq_true_iff.mp ok
    by_cases hev : t % 2 = 0
    · obtain ⟨l, mem, v, eq⟩ := ihE (t := t / 2) okE
      have ht : t = 2 * (t / 2) := by omega
      refine ⟨l, mem, v, ?_⟩
      calc a + p * t = a + p * (2 * (t / 2)) := congrArg (fun u : ℕ => a + p * u) ht
        _ = a + (2 * p) * (t / 2) := by ring
        _ = l.seed + l.period * v := eq
    · obtain ⟨l, mem, v, eq⟩ := ihO (t := t / 2) okO
      have ht : t = 2 * (t / 2) + 1 := by omega
      refine ⟨l, mem, v, ?_⟩
      calc a + p * t = a + p * (2 * (t / 2) + 1) := congrArg (fun u : ℕ => a + p * u) ht
        _ = (a + p) + (2 * p) * (t / 2) := by ring
        _ = l.seed + l.period * v := eq
  | split3 r0 r1 r2 ih0 ih1 ih2 =>
    obtain ⟨ok01, ok2⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok0, ok1⟩ := Bool.and_eq_true_iff.mp ok01
    rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with h0 | h1 | h2
    · obtain ⟨l, mem, v, eq⟩ := ih0 (t := t / 3) ok0
      have ht : t = 3 * (t / 3) := by omega
      refine ⟨l, mem, v, ?_⟩
      calc a + p * t = a + p * (3 * (t / 3)) := congrArg (fun u : ℕ => a + p * u) ht
        _ = a + (3 * p) * (t / 3) := by ring
        _ = l.seed + l.period * v := eq
    · obtain ⟨l, mem, v, eq⟩ := ih1 (t := t / 3) ok1
      have ht : t = 3 * (t / 3) + 1 := by omega
      refine ⟨l, mem, v, ?_⟩
      calc a + p * t = a + p * (3 * (t / 3) + 1) := congrArg (fun u : ℕ => a + p * u) ht
        _ = (a + p) + (3 * p) * (t / 3) := by ring
        _ = l.seed + l.period * v := eq
    · obtain ⟨l, mem, v, eq⟩ := ih2 (t := t / 3) ok2
      have ht : t = 3 * (t / 3) + 2 := by omega
      refine ⟨l, mem, v, ?_⟩
      calc a + p * t = a + p * (3 * (t / 3) + 2) := congrArg (fun u : ℕ => a + p * u) ht
        _ = (a + 2 * p) + (3 * p) * (t / 3) := by ring
        _ = l.seed + l.period * v := eq

/-- Every cofactor `t : ℕ` of row 224 exact height 6 (`B = 2836 + 4608 * t`) is paid at `W`. -/
theorem h224six_all_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (below : TriplingAgreementBelowWith W P (2836 + 4608 * t)) :
    P (2836 + 4608 * t) ↔ P (9 * (2836 + 4608 * t) - 1) := by
  obtain ⟨l, mem, v, ht⟩ := Partition.sound (t := t) checkedPartition
  have tEq : t = l.seed + l.period * v := by simpa only [zero_add, one_mul] using ht
  have bEq : 2836 + 4608 * t = value (ThreeRow224HeightSixCertificates.Leaf.source' l) v := by
    unfold value ThreeRow224HeightSixCertificates.Leaf.source'; dsimp only
    rw [tEq]; ring
  have hH : H224six (2836 + 4608 * t) := by
    have hquot : (2836 + 4608 * t) / 288 = 9 + 16 * t := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hquot]
      refine ⟨11 + 18 * t, ?_⟩
      change 56 + 72 * (9 + 16 * t) = 64 * (11 + 18 * t)
      omega
    · rw [hquot]
      rintro ⟨u, hu⟩
      change 56 + 72 * (9 + 16 * t) = 128 * u at hu
      omega
  have hbot : Bottom (2836 + 4608 * t) := Or.inl (by omega)
  rw [bEq] at below ⊢
  apply ThreeRow224HeightSixCertificates.Leaf.sound' inv (allLeaves_valid mem).1 v
  intro n cheap no224 no6 npos n9 nle
  apply below n npos n9
  rw [← bEq] at nle ⊢
  exact new_receipt hbot (by omega) hH cheap no6 no224 nle

/-- Global residue agreement at `ThreeRow224HeightSixRank.W` reduces strictly to the three
remaining callbacks with **all of row 224 exact height 6 removed** (row 224 retains only heights
3, 4, 5, and 7). -/
theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ, ¬ 2 ^ 8 ∣ 56 + 72 * k →
        ¬ (2 ^ 6 ∣ 56 + 72 * k ∧ ¬ 2 ^ 7 ∣ 56 + 72 * k) →
        TriplingAgreementBelowWith W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ, ¬ 2 ^ 6 ∣ 272 + 432 * i → i % 576 ≠ 76 → ¬ Nine (91 + 144 * i) →
        TriplingAgreementBelowWith W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ, ¬ ((2 ^ 6 ∣ 46 + 162 * h) ∨ (2 ^ 7 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
        TriplingAgreementBelowWith W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  rw [ThreeRow224HeightSixRank.residue_agreement_iff_remaining inv]
  constructor
  · rintro ⟨r224, r303, r314⟩
    refine ⟨fun k h8 h6 below => ?_, r303, r314⟩
    apply r224 k h8 ?_ below
    rintro ⟨t, rfl, _⟩
    apply h6
    refine ⟨⟨11 + 18 * t, by change 56 + 72 * (9 + 16 * t) = 64 * (11 + 18 * t); omega⟩, ?_⟩
    rintro ⟨u, hu⟩
    change 56 + 72 * (9 + 16 * t) = 128 * u at hu
    omega
  · rintro ⟨r224, r303, r314⟩
    refine ⟨fun k h8 _ below => ?_, r303, r314⟩
    by_cases h6 : 2 ^ 6 ∣ 56 + 72 * k ∧ ¬ 2 ^ 7 ∣ 56 + 72 * k
    · have hk16 : k % 16 = 9 := by
        obtain ⟨u, hu⟩ := h6.1
        change 56 + 72 * k = 64 * u at hu
        have hnot128 : ¬ 128 ∣ 56 + 72 * k := h6.2
        have huOdd : u % 2 = 1 := by
          by_contra hev
          apply hnot128
          exact ⟨u / 2, by omega⟩
        omega
      let t := k / 16
      have hb : 244 + 288 * k = 2836 + 4608 * t := by dsimp [t]; omega
      rw [hb] at below ⊢
      exact h224six_all_paid inv t below
    · exact r224 k h8 h6 below

#print axioms allLeaves_valid
#print axioms h224six_all_paid
#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeRow224HeightSixFullRank
