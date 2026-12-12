import Collatz.Community.Ledger.ThreeSaturated303ResidueRank
import Collatz.Community.Ledger.ThreeRow314Height38Residue
import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at exact own heights 35, 33, at the saturated W303 caller

Row-303 parent `B = 91 + 144 i` with `272 + 432 i = 2^a n`, `n` odd. `W303` is the rank of
@kolpakovalexander's `ThreeSaturated303ResidueRank`: `384 * TriplingNineStackedThree.rank` on the
marked row-224 sources and on the row-303 sources with `2^8 ∣ 3b - 1`, and
`TriplingNineStackedThree.residueRank` elsewhere. Its `residue_agreement_iff_remaining` pays exact
height 37 and every height `≥ 39`, and `ThreeExact38SameCaller` (@kelvinleung) pays height 38; the
row-303 heights `≤ 36` stay in the remaining clause. This file pays the exact heights listed below
from `TriplingAgreementBelowWith W303 P (91 + 144 i)` at that same caller.

## Method

For every exact height `a ≥ 8` the caller is marked, so `W303 B = 384 B` (`W303_caller`), while a
helper whose shape fixes it unmarked is priced at its residue tariff (81, 122, 128, 243 or 384 times
its value: `tariff`, `tariff_spec` of `ThreeRow314Height38Residue`). This is a price lever of up to
about `4.7` at every height. A helper is `c + 2^S 3^E m` with multiplier `wW c S E`:

* row 303 (`c ≡ 91 mod 144`): unmarked when `2^min(S,8) ∤ 3c - 1`, since
  `3b - 1 ≡ 3c - 1 (mod 2^S)`;
* row 224 (`c ≡ 244 mod 288`): unmarked when `2^min(S-2,20) ∤ 56 + 72 (c/288)`, since the index
  term `56 + 72 (b/288)` moves by multiples of `2^(S-2)`;
* row 314 (`c ≡ 82 mod 288`): never marked;
* any other admitted bottom helper is priced at `384` times its value (`W_le`).

A helper is bought when `w c < 384 b0` and `w 2^S 3^E ≤ 384 Bc` (`okW`), for every `m` at once,
where the cofactor class `n = r + 27·2^t m` gives `B = b0 + Bc m`, `3 b0 = 1 + 2^a r`,
`Bc = 9·2^(a+t)`. After their forced affine runs (`ThreeGradeLadder.affine_run`) the two arms of
each helper join the node of `B` to the node of `9B - 1` (`walk`, `checkW`). A dyadic tree `CovW`
splits the odd cofactors `n ≡ r1 (mod 54)` into classes, one certificate per leaf (empty when the
two nodes coincide); `covW_sound` is the soundness of the tree, and each tree is checked by
`decide +kernel`.

| height | classes | max depth `t` | helpers |
|---|---|---|---|
| 35 | 7 | 5 | 22 |
| 33 | 44 | 14 | 127 |

Certificates were found by a bidirectional search over the forced-affine graph and replayed with
an independent Python port of `checkW` before the kernel check.

## Exports

`q303_height<a>_W303` for each height above: from `TriplingAgreementBelowWith W303 P (91 + 144 i)`
at the same caller, for every odd cofactor `n`.

Connection to Collatz: `TriplingNineStackedThree.collatz_of` gives convergence of every positive
start, hence `noDivergentOrbit` and `noNontrivialCycle`, once the comparisons `P b ↔ P (9b - 1)`
hold, and the W303 consolidation reduces those comparisons to the remaining bottom callbacks at the
W303 rank. This file proves the row-303 callback at the exact heights listed above at that rank.
The other lower row-303 heights, and the remaining row-224 and row-314 callbacks, are not proved
here, so neither `noDivergentOrbit` nor `noNontrivialCycle` follows from this file.

Credits: @kolpakovalexander (W303, residue repricing), @erichou and wmid (off-label meeting chains,
`ThreeChain303`).
-/

namespace CollatzConjecture.ThreeRow303LowW303H35H33
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices CollatzConjecture.ThreeRow314Height38Residue
  CollatzConjecture.ThreeSaturated303ResidueRank

/-- `W303 b ≤ 384 b` as soon as `residueRank b ≤ 384 b`: a marked source is a bottom parent. -/
theorem W_le (b : ℕ) (h : residueRank b ≤ 384*b) : W303 b ≤ 384*b := by
  unfold W303
  split_ifs with hc
  · rcases hc with ⟨hm, -⟩ | ⟨hm, -⟩
    · rw [rank_bottom _ (Or.inl hm)]
    · rw [rank_bottom _ (Or.inr (Or.inl hm))]
  · exact h

theorem tariff_le (c S E : ℕ) : tariff c S E ≤ 384 := by
  unfold tariff; split_ifs <;> norm_num

theorem four_le_of_91 {c S E : ℕ} (hw : tariff c S E ≠ 0) (hc : c % 144 = 91) : 4 ≤ S := by
  by_contra hS
  apply hw
  unfold tariff
  have h1 : ¬ (5 ≤ S ∧ c % 288 = 244) := by omega
  have h2 : ¬ (4 ≤ S ∧ c % 144 = 91) := by omega
  have h3 : ¬ (5 ≤ S ∧ c % 288 = 82) := by omega
  split_ifs <;> rfl

theorem five_le_of_288 {c S E : ℕ} (hw : tariff c S E ≠ 0) (hc : c % 288 = 244 ∨ c % 288 = 82) :
    5 ≤ S := by
  by_contra hS
  apply hw
  unfold tariff
  have h1 : ¬ (5 ≤ S ∧ c % 288 = 244) := by omega
  have h2 : ¬ (4 ≤ S ∧ c % 144 = 91) := by omega
  have h3 : ¬ (5 ≤ S ∧ c % 288 = 82) := by omega
  split_ifs <;> rfl

theorem two_le_E {c S E : ℕ} (hw : tariff c S E ≠ 0) : 2 ≤ E := by
  by_contra hE
  exact hw (by rw [tariff, if_pos (by omega)])

/-- Price multiplier of a helper `c + 2^S 3^E m` at `W303` (`0`: not admitted): its residue tariff
when the helper shape fixes it unmarked, else `384`. -/
def wW (c S E : ℕ) : ℕ :=
  if tariff c S E = 0 then 0
  else if c % 144 = 91 ∧ (3*c - 1) % 2^(min S 8) ≠ 0 then tariff c S E
  else if c % 288 = 244 ∧ (56 + 72*(c/288)) % 2^(min (S-2) 20) ≠ 0 then tariff c S E
  else if c % 288 = 82 then tariff c S E
  else 384

/-- An admitted helper is positive, `1 mod 9`, and costs at most `wW` times its value at `W303`. -/
theorem wW_spec (c S E m : ℕ) (hw : wW c S E ≠ 0) :
    0 < c + 2^S*3^E*m ∧ (c + 2^S*3^E*m) % 9 = 1 ∧
      W303 (c + 2^S*3^E*m) ≤ wW c S E * (c + 2^S*3^E*m) := by
  have ht : tariff c S E ≠ 0 := by
    intro h0; apply hw; unfold wW; rw [if_pos h0]
  obtain ⟨pos, m9, cap⟩ := tariff_spec c S E m ht
  refine ⟨pos, m9, ?_⟩
  have c1 : 1 ≤ c := by
    have := (tariff_spec c S E 0 ht).2.1
    simp only [Nat.mul_zero, Nat.add_zero] at this
    omega
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by have := two_le_E ht; omega⟩
  unfold wW
  rw [if_neg ht]
  split_ifs with h1 h2 h3
  · -- row 303, fixed unmarked
    obtain ⟨u, rfl⟩ : ∃ u, S = u + 4 := ⟨S - 4, by have := four_le_of_91 ht h1.1; omega⟩
    obtain ⟨X, hX⟩ : ∃ X, 2^u*3^v*m = X := ⟨_, rfl⟩
    have hb : c + 2^(u+4)*3^(v+2)*m = c + 144*X := by rw [← hX]; ring
    have hd : 2^(min (u+4) 8) ∣ 3*(144*X) := by
      have : 3*(144*X) = 2^(u+4)*(27*3^v*m) := by rw [← hX]; ring
      rw [this]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (min_le_left _ _)) _
    rw [hb] at cap ⊢
    have hW : W303 (c + 144*X) = residueRank (c + 144*X) := by
      unfold W303
      rw [if_neg]
      rintro (⟨hm, -⟩ | ⟨-, h8⟩)
      · omega
      · apply h1.2
        apply Nat.mod_eq_zero_of_dvd
        have h8' : 2^(min (u+4) 8) ∣ 3*(c + 144*X) - 1 :=
          dvd_trans (pow_dvd_pow 2 (min_le_right _ _)) h8
        rw [show 3*(c + 144*X) - 1 = 3*(144*X) + (3*c - 1) by omega] at h8'
        exact (Nat.dvd_add_right hd).mp h8'
    rw [hW]; exact cap
  · -- row 224, fixed unmarked
    obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by have := five_le_of_288 ht (Or.inl h2.1); omega⟩
    obtain ⟨X, hX⟩ : ∃ X, 2^u*3^v*m = X := ⟨_, rfl⟩
    have hb : c + 2^(u+5)*3^(v+2)*m = c + 288*X := by rw [← hX]; ring
    have hq : (c + 288*X)/288 = c/288 + X := by omega
    have hd : 2^(min (u+5-2) 20) ∣ 72*X := by
      have : 72*X = 2^(u+5-2)*(9*3^v*m) := by
        rw [← hX, show u+5-2 = u+3 by omega]; ring
      rw [this]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (min_le_left _ _)) _
    rw [hb] at cap ⊢
    have hW : W303 (c + 288*X) = residueRank (c + 288*X) := by
      unfold W303
      rw [if_neg]
      rintro (⟨-, ⟨h20, -⟩ | ⟨h22, -⟩⟩ | ⟨hm, -⟩)
      · apply h2.2
        apply Nat.mod_eq_zero_of_dvd
        have h' : 2^(min (u+5-2) 20) ∣ 56 + 72*((c + 288*X)/288) :=
          dvd_trans (pow_dvd_pow 2 (min_le_right _ _)) h20
        rw [hq, show 56 + 72*(c/288 + X) = 72*X + (56 + 72*(c/288)) by ring] at h'
        exact (Nat.dvd_add_right hd).mp h'
      · apply h2.2
        apply Nat.mod_eq_zero_of_dvd
        have h' : 2^(min (u+5-2) 20) ∣ 56 + 72*((c + 288*X)/288) :=
          dvd_trans (pow_dvd_pow 2 (le_trans (min_le_right _ _) (by norm_num))) h22
        rw [hq, show 56 + 72*(c/288 + X) = 72*X + (56 + 72*(c/288)) by ring] at h'
        exact (Nat.dvd_add_right hd).mp h'
      · omega
    rw [hW]; exact cap
  · -- row 314, never marked
    obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by have := five_le_of_288 ht (Or.inr h3); omega⟩
    obtain ⟨X, hX⟩ : ∃ X, 2^u*3^v*m = X := ⟨_, rfl⟩
    have hb : c + 2^(u+5)*3^(v+2)*m = c + 288*X := by rw [← hX]; ring
    rw [hb] at cap ⊢
    have hW : W303 (c + 288*X) = residueRank (c + 288*X) := by
      unfold W303
      rw [if_neg]
      rintro (⟨hm, -⟩ | ⟨hm, -⟩) <;> omega
    rw [hW]; exact cap
  · -- possibly marked: the 384 bound
    apply W_le
    exact le_trans cap (Nat.mul_le_mul_right _ (tariff_le c (S) (v+2)))

/-- At an exact row-303 height `a ≥ 8` the caller is marked and costs `384 B`. -/
theorem W303_caller (i a n : ℕ) (ha : 8 ≤ a) (h : 272 + 432*i = 2^a*n) :
    W303 (91 + 144*i) = 384 * (91 + 144*i) := by
  have hd : 2^8 ∣ 3 * (91 + 144*i) - 1 := by
    rw [show 3 * (91 + 144*i) - 1 = 272 + 432*i by omega, h]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 ha) n
  unfold W303
  split_ifs with hc
  · rw [rank_bottom _ (Or.inr (Or.inl (by omega)))]
  · exact absurd (Or.inr ⟨by omega, hd⟩) hc

/-- A helper `(c, S, E)` is purchasable below `b0 + Bc m` at the W303 caller price `384`. -/
def okW (b0 Bc : ℕ) (h : ℕ × ℕ × ℕ) : Bool :=
  decide (wW h.1 h.2.1 h.2.2 ≠ 0) && decide (wW h.1 h.2.1 h.2.2 * h.1 < 384*b0) &&
    decide (wW h.1 h.2.1 h.2.2 * (2^h.2.1*3^h.2.2) ≤ 384*Bc)

/-- The class check at height `a`, dyadic depth `t`, cofactor residue `r` (mod `27·2^t`). -/
def checkW (a t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) : Bool :=
  let b0 := (1 + 2^a*r)/3
  decide ((1 + 2^a*r) % 3 = 0) && cert.all (okW b0 (9*2^(a+t))) &&
    decide (walk (arm b0 (a+t) 2) cert = some (arm (9*b0-1) (a+t) 4))

/-- A dyadic cover of the cofactor classes `n = r + 27·2^t m`: a certificate per leaf. -/
inductive CovW
  | leaf (L : List (ℕ × ℕ × ℕ))
  | split (l q : CovW)

def covW (a : ℕ) : ℕ → ℕ → CovW → Bool
  | r, t, .leaf L => checkW a t r L
  | r, t, .split l q => covW a r (t+1) l && covW a (r + 27*2^t) (t+1) q

section Sound
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

theorem helperW_iff (b0 Bc m : ℕ) (h : ℕ × ℕ × ℕ) (hok : okW b0 Bc h = true)
    (cap : W303 (b0 + Bc*m) = 384*(b0 + Bc*m))
    (below : TriplingAgreementBelowWith W303 P (b0 + Bc*m)) :
    P ((arm h.1 h.2.1 h.2.2).1 + 3^(arm h.1 h.2.1 h.2.2).2*m) ↔
      P ((arm (9*h.1-1) h.2.1 (h.2.2+2)).1 + 3^(arm (9*h.1-1) h.2.1 (h.2.2+2)).2*m) := by
  obtain ⟨c, S, E⟩ := h
  dsimp only at hok ⊢
  simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hw, hc⟩, hS⟩ := hok
  obtain ⟨pos, m9, hcost⟩ := wW_spec c S E m hw
  have q : P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
    apply below _ pos m9
    rw [cap]
    have e1 : wW c S E * (c + 2^S*3^E*m) =
        wW c S E * c + wW c S E * (2^S*3^E) * m := by ring
    have h3 : wW c S E * (2^S*3^E) * m ≤ 384*Bc*m := Nat.mul_le_mul_right m hS
    have e2 : 384*(b0 + Bc*m) = 384*b0 + 384*Bc*m := by ring
    omega
  have c1 : 1 ≤ c := by
    have := (wW_spec c S E 0 hw).2.1
    simp only [Nat.mul_zero, Nat.add_zero] at this
    omega
  have e9 : 9*(c + 2^S*3^E*m) - 1 = (9*c - 1) + 2^S*3^(E+2)*m := by
    have : 9*(2^S*3^E*m) = 2^S*3^(E+2)*m := by ring
    omega
  rw [e9] at q
  rw [← arm_iff hp, ← arm_iff hp]
  exact q

theorem walkW_sound (b0 Bc m : ℕ) (cap : W303 (b0 + Bc*m) = 384*(b0 + Bc*m))
    (below : TriplingAgreementBelowWith W303 P (b0 + Bc*m)) :
    ∀ (cert : List (ℕ × ℕ × ℕ)) (cur fin : ℕ × ℕ), cert.all (okW b0 Bc) = true →
      walk cur cert = some fin → (P (cur.1 + 3^cur.2*m) ↔ P (fin.1 + 3^fin.2*m)) := by
  intro cert
  induction cert with
  | nil => intro cur fin _ hw; simp only [walk, Option.some.injEq] at hw; rw [hw]
  | cons h rest ih =>
    intro cur fin hall hw
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hh := helperW_iff hp b0 Bc m h hall.1 cap below
    simp only [walk] at hw
    by_cases h1 : cur = arm h.1 h.2.1 h.2.2
    · rw [if_pos h1] at hw
      rw [h1]; exact hh.trans (ih _ _ hall.2 hw)
    · rw [if_neg h1] at hw
      by_cases h2 : cur = arm (9*h.1-1) h.2.1 (h.2.2+2)
      · rw [if_pos h2] at hw
        rw [h2]; exact hh.symm.trans (ih _ _ hall.2 hw)
      · rw [if_neg h2] at hw
        exact absurd hw (by simp)

/-- **Soundness of one checked class at the W303 caller.** -/
theorem classW_sound (a t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) (hc : checkW a t r cert = true)
    (ha : 8 ≤ a) (i n m : ℕ) (hh : 272 + 432*i = 2^a*n) (hm : n = r + 27*2^t*m)
    (below : TriplingAgreementBelowWith W303 P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have cap := W303_caller i a n ha hh
  simp only [checkW, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h3, hall⟩, hw⟩ := hc
  set b0 := (1 + 2^a*r)/3 with hb0
  have e3 : 3*b0 = 1 + 2^a*r := by omega
  have hb : 91 + 144*i = b0 + 9*2^(a+t)*m := by
    have h1 : 3*(91 + 144*i) = 1 + (272 + 432*i) := by ring
    rw [hh, hm] at h1
    have h2 : 1 + 2^a*(r + 27*2^t*m) = 3*(b0 + 9*2^(a+t)*m) := by
      rw [mul_add 3, e3, pow_add]; ring
    omega
  rw [hb] at below cap ⊢
  have lo : P (b0 + 9*2^(a+t)*m) ↔ P ((arm b0 (a+t) 2).1 + 3^(arm b0 (a+t) 2).2*m) := by
    rw [show b0 + 9*2^(a+t)*m = b0 + 2^(a+t)*3^2*m by ring]
    exact arm_iff hp _ _ _ _
  have b1 : 1 ≤ b0 := by
    have : 1 ≤ 2^a*r ∨ 2^a*r = 0 := by omega
    omega
  have up : P (9*(b0 + 9*2^(a+t)*m) - 1) ↔
      P ((arm (9*b0-1) (a+t) 4).1 + 3^(arm (9*b0-1) (a+t) 4).2*m) := by
    have : 9*(b0 + 9*2^(a+t)*m) - 1 = (9*b0 - 1) + 2^(a+t)*3^4*m := by
      have : 9*(9*2^(a+t)*m) = 2^(a+t)*3^4*m := by ring
      omega
    rw [this]
    exact arm_iff hp _ _ _ _
  rw [lo, up]
  exact walkW_sound hp b0 _ m cap below cert _ _ hall hw

/-- **Soundness of a checked dyadic cover.** -/
theorem covW_sound (a : ℕ) (ha : 8 ≤ a) :
    ∀ (cv : CovW) (r t : ℕ), covW a r t cv = true → ∀ i n m,
      272 + 432*i = 2^a*n → n = r + 27*2^t*m →
      TriplingAgreementBelowWith W303 P (91 + 144*i) →
      (P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1)) := by
  intro cv
  induction cv with
  | leaf L =>
    intro r t hcov i n m h hm below
    simp only [covW] at hcov
    exact classW_sound hp a t r L hcov ha i n m h hm below
  | split l q ihl ihq =>
    intro r t hcov i n m h hm below
    simp only [covW, Bool.and_eq_true] at hcov
    obtain ⟨hl, hq⟩ := hcov
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ihl r (t+1) hl i n k h (by rw [hm, hk, pow_succ]; ring) below
    · exact ihq (r + 27*2^t) (t+1) hq i n k h (by rw [hm, hk, pow_succ]; ring) below

end Sound

/-- Height 35: cofactor classes below `n ≡ 31 (mod 54)`. -/
def T35 : CovW := (.split (.split (.leaf [(1597727834443,37,4), (674041433131,31,7), (833089483,15,11), (658243540,21,7)]) (.leaf [(7164005450059,37,4), (1194000908338,36,3), (2151628406875,21,13)])) (.split (.split (.leaf [(4380866642251,38,4), (730144440370,37,3), (1169550213202,25,11), (1248928865371,14,18)]) (.split (.leaf [(15513421873483,39,4), (2585570312242,38,3), (4659281657947,23,13)]) (.leaf [(897514566868,13,17), (9444633083380,37,4)]))) (.split (.leaf [(3315714752692,38,3), (15559962571,16,12), (14571012043,27,5)]) (.leaf [(21079699489099,38,4), (3513283248178,37,3), (6331050491995,22,13)]))))

theorem ok35 : covW 35 31 1 T35 = true := by decide +kernel

/-- **Row 303 at exact own height 35, at the W303 caller.** With `272 + 432 i = 2^35 n`, `n` odd,
the callback at `91 + 144 i` follows from `TriplingAgreementBelowWith W303 P (91 + 144 i)`. -/
theorem q303_height35_W303 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ)
    (hn : n % 2 = 1) (h : 272 + 432*i = 2^35*n)
    (below : TriplingAgreementBelowWith W303 P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have h27 : n % 27 = 4 := by
    have e : (2^35*n) % 27 = 2 := by rw [← h]; clear h below; omega
    rw [Nat.mul_mod, show (2:ℕ)^35 % 27 = 14 by norm_num] at e
    clear h below; omega
  obtain ⟨m, hm⟩ : ∃ m, n = 31 + 54*m := ⟨n / 54, by clear h below; omega⟩
  exact covW_sound hp 35 (by norm_num) T35 31 1 ok35 i n m h (by rw [hm]; ring) below

/-- Height 33: cofactor classes below `n ≡ 43 (mod 54)`. -/
def T33 : CovW := (.split (.split (.split (.split (.split (.leaf [(246244791700,40,2), (277025390740,37,4)]) (.split (.split (.leaf [(438742573012,21,13)]) (.leaf [(41174433748,28,5), (56216826937675,40,4)])) (.leaf [(15089651766676,41,2), (33951716475355,39,4)]))) (.leaf [(2720145954196,39,2), (1020054732850,36,3), (1838171750491,21,13)])) (.leaf [(1112396529844,36,3), (6960328651,16,11), (2502892172116,34,5)])) (.split (.split (.leaf [(24347713483,18,12), (102601064242,28,7)]) (.split (.split (.split (.leaf [(5007931867387,41,3), (1782608560219,30,9), (7130434240891,32,9)]) (.split (.leaf [(34694745817339,42,3)]) (.leaf [(4469614380244,17,16), (5959485840331,19,15)]))) (.leaf [(19851338842363,40,3), (7949501595739,26,11)])) (.leaf [(16572847139659,41,2), (3107408838706,37,3)]))) (.split (.split (.split (.split (.leaf [(4203341327179,43,2), (788126498866,39,3), (1420229541979,24,13)]) (.leaf [(12314744979499,38,4), (24965516611675,20,16), (18724137458779,18,17)])) (.leaf [(15184051567435,35,6), (21619479675124,26,12)])) (.leaf [(6534660052,22,7), (55074007252,33,2)])) (.split (.split (.leaf [(2895479044651,34,6)]) (.split (.split (.split (.leaf [(120729305044,26,9), (21706764714235,43,3), (30906702102772,34,9), (29337221136619,26,14), (11590013288539,31,10), (33004373778676,23,16), (14868738306100,6,26), (12376640167003,20,17)]) (.leaf [(6249449521243,29,9), (28122522845554,28,11), (199982384677108,34,9), (21379654402804,7,24), (90093687689179,17,19), (8017370401051,4,25), (101355398650324,14,21)])) (.split (.leaf [(100212277204,27,7), (20270098153522,41,3)]) (.leaf [(8891257061467,29,9), (284520225964276,34,9), (270071933239531,26,14), (106695084736603,31,10), (126453433761883,36,7), (128178671439835,17,19), (30417399570196,7,24)]))) (.split (.leaf [(5420416498219,34,6), (12848394666034,40,3)]) (.leaf [(4928545751131,28,9), (22178455880050,27,11), (157713464033524,33,9), (149704577188075,25,14), (159865190581195,14,21), (63156618501211,19,17)])))) (.split (.split (.leaf [(6026510203435,35,6)]) (.split (.split (.leaf [(7826049073675,31,9), (62608392585460,34,9), (20869464195154,34,8), (63462575462347,15,21), (25071634750555,20,17)]) (.leaf [(12741156811,4,19), (195483438416116,29,12)])) (.split (.split (.split (.leaf [(43598884108843,39,6), (55932670837972,14,22), (93115976122459,29,13), (12429482408443,15,20)]) (.split (.split (.leaf [(7624527445972,36,6), (650626342060123,44,5)]) (.leaf [(13783827677140,30,9), (1341300872422612,16,22), (2232980083703899,31,13)])) (.leaf [(19125478342603,27,11), (2176054424764660,37,9), (735247637145586,18,20), (183811909286395,16,20)]))) (.leaf [(6397966393291,24,12), (1138700561707,12,18), (409469849174260,30,12)])) (.leaf [(2779294187467,24,11), (316221916446964,34,9), (105407305482322,34,8), (112561414594651,23,15), (50709831011956,6,25), (126631591418971,20,17)])))) (.leaf [(12288572521003,34,6), (42039772102603,12,21), (16608305028187,17,17)])))))) (.split (.split (.split (.leaf [(416611827892,37,3), (1249835483476,37,4)]) (.split (.leaf [(3408056549515,37,4), (3408056549659,37,4)]) (.split (.leaf []) (.leaf [(3180972736603,29,8), (397621592011,26,8)])))) (.split (.split (.leaf [(239260926034,26,9), (2016487146187,37,4), (4032974291284,38,4)]) (.leaf [(189783171028,19,12), (168696152020,22,10)])) (.split (.split (.leaf [(4266334180756,41,2), (4799625953428,38,4), (6074526597355,32,8)]) (.leaf [(14161938830740,41,2), (31864362369355,39,4), (851636328274,10,19), (20164166811883,32,8)])) (.split (.leaf [(2591475892372,36,4), (20731807138132,39,4)]) (.leaf [(538068344788,20,12), (478282973140,23,10)]))))) (.leaf [(2641404887659,35,4), (2228685373963,30,7), (49582264267,15,13), (1981053662932,33,5)])))

theorem ok33 : covW 33 43 1 T33 = true := by decide +kernel

/-- **Row 303 at exact own height 33, at the W303 caller.** With `272 + 432 i = 2^33 n`, `n` odd,
the callback at `91 + 144 i` follows from `TriplingAgreementBelowWith W303 P (91 + 144 i)`. -/
theorem q303_height33_W303 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ)
    (hn : n % 2 = 1) (h : 272 + 432*i = 2^33*n)
    (below : TriplingAgreementBelowWith W303 P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have h27 : n % 27 = 16 := by
    have e : (2^33*n) % 27 = 2 := by rw [← h]; clear h below; omega
    rw [Nat.mul_mod, show (2:ℕ)^33 % 27 = 17 by norm_num] at e
    clear h below; omega
  obtain ⟨m, hm⟩ : ∃ m, n = 43 + 54*m := ⟨n / 54, by clear h below; omega⟩
  exact covW_sound hp 33 (by norm_num) T33 43 1 ok33 i n m h (by rw [hm]; ring) below

#print axioms q303_height35_W303
#print axioms q303_height33_W303

end CollatzConjecture.ThreeRow303LowW303H35H33
