import Collatz.Community.Ledger.ThreeSaturated303ResidueRank
import Collatz.Community.Ledger.ThreeRow314Height38Residue
import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at exact own height 38, at the saturated W303 caller

Row-303 parent `B = 91 + 144 i` with `272 + 432 i = 2^38 n`, `n` odd (so `n = 41 + 54 m`).
`W303` is the rank of @kolpakovalexander's `ThreeSaturated303ResidueRank`:
`384 * TriplingNineStackedThree.rank` on the marked row-224 sources and on the row-303 sources with
`2^8 ∣ 3b - 1`, and `TriplingNineStackedThree.residueRank` elsewhere. Its
`residue_agreement_iff_remaining` pays exact height 37 and every height `≥ 39`; exact height 38 is
the one row-303 height above 36 that it leaves in the remaining clause. This file pays it from
`TriplingAgreementBelowWith W303 P (91 + 144 i)` at that same caller.

## The certificate

At this caller `W303 B = 384 B` (`W303_caller`). Six bottom helpers `c + 2^S 3^E m`, all unmarked,
so each is priced at its residue tariff (`tariff`, `tariff_spec` of `ThreeRow314Height38Residue`):

| `c` | `S` | `E` | row | tariff |
|---|---|---|---|---|
| 16904991277387 | 38 | 4 | 303 | 81 |
| 1056561955147 | 34 | 4 | 303 | 81 |
| 939166182100 | 37 | 2 | 224 | 128 |
| 16046534689012 | 30 | 9 | 224 | 81 |
| 5348844896338 | 30 | 8 | 314 | 243 |
| 5711876849755 | 19 | 15 | 303 | 81 |

Each is bought when `w c < 384 b0` and `w 2^S 3^E ≤ 384 · 9 · 2^39` (`okW`), for every `m` at
once. The first helper is about `4.5 B`, so the original rank (helpers below `B`) does not buy it.
After their forced affine runs (`ThreeGradeLadder.affine_run`) the two arms of each helper join the
node of `B` to the node of `9B - 1` (`walk`). One class, `n ≡ 41 (mod 54)`, covers every odd
cofactor, so there is no cofactor split. The check is `decide +kernel` (`cert_ok`).

Unmarkedness is proved from the helper shape: a row-303 helper with `S ≥ 8` has
`3b - 1 ≡ 3c - 1 (mod 2^8)`, and a row-224 helper with `S ≥ 22` has
`56 + 72 (b / 288) ≡ 56 + 72 (c / 288) (mod 2^20)`; both residues are nonzero for the helpers above.

For the original rank the same height is wall-like: a dyadic class search over `n` leaves open
classes growing by a factor of about 1.45 per level from depth 5 to 13, with the class of the 2-adic
point `n* = -3^(-19)` open at every level (there `9B - 1` runs to `2 + 3^20 n = -1`).

The chain avoids the parent `667 + 3·2^37 n = (9B + 1331)/2` of the height-`≥ 40` even chain
read at height 38: that parent is `139 mod 144` and `4 mod 9`, so no `Below` buys it. None of the six
helpers above is of that form; each is a bottom parent, `1 mod 9`.

## Export

`q303_height38_W303`: from `TriplingAgreementBelowWith W303 P (91 + 144 i)` at the same caller.

Connection to Collatz: `TriplingNineStackedThree.collatz_of` gives convergence of every positive
start, hence `noDivergentOrbit` and `noNontrivialCycle`, once the comparisons `P b ↔ P (9b - 1)`
hold, and the W303 consolidation reduces those comparisons to the remaining bottom callbacks at
the W303 rank. This file proves the row-303 callback at exact own height 38 at that rank. The
row-303 callback at heights `≤ 36`, and the remaining row-224 and row-314 callbacks, are not proved
here, so neither `noDivergentOrbit` nor `noNontrivialCycle` follows from this file.

Credits: @kolpakovalexander (W303, the four-gate reduction of height 38, residue repricing),
@kelvinleung (independent affine replay of the same gate path at W303, part
"Find a legal same-caller transfer for the unbounded303 residual pair"),
@erichou and wmid (off-label meeting chains, `ThreeChain303`).
-/

namespace CollatzConjecture.ThreeRow303Height38Residue
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices CollatzConjecture.ThreeRow314Height38Residue
  CollatzConjecture.ThreeSaturated303ResidueRank

/-- Price multiplier of an unmarked helper `c + 2^S 3^E m` at `W303` (`0`: not admitted). -/
def wW (c S E : ℕ) : ℕ :=
  if 8 ≤ S ∧ c % 144 = 91 ∧ (3 * c - 1) % 256 ≠ 0 then tariff c S E
  else if 22 ≤ S ∧ c % 288 = 244 ∧ (56 + 72 * (c / 288)) % 1048576 ≠ 0 then tariff c S E
  else if c % 288 = 82 then tariff c S E
  else 0

theorem E_two {c S E : ℕ} (hw : tariff c S E ≠ 0) : 2 ≤ E := by
  by_contra hE
  exact hw (by rw [tariff, if_pos (by omega)])

theorem S_five_of_82 {c S E : ℕ} (hw : tariff c S E ≠ 0) (hc : c % 288 = 82) : 5 ≤ S := by
  by_contra hS
  apply hw
  have h1 : ¬ (5 ≤ S ∧ c % 288 = 244) := by omega
  have h2 : ¬ (4 ≤ S ∧ c % 144 = 91) := by omega
  have h3 : ¬ (5 ≤ S ∧ c % 288 = 82) := by omega
  unfold tariff
  split_ifs <;> rfl

/-- An admitted helper is positive, `1 mod 9`, and costs at most `wW` times its value at `W303`. -/
theorem wW_spec (c S E m : ℕ) (hw : wW c S E ≠ 0) :
    0 < c + 2^S*3^E*m ∧ (c + 2^S*3^E*m) % 9 = 1 ∧
      W303 (c + 2^S*3^E*m) ≤ wW c S E * (c + 2^S*3^E*m) := by
  unfold wW at hw ⊢
  split_ifs at hw ⊢ with h1 h2 h3
  · obtain ⟨pos, m9, cap⟩ := tariff_spec c S E m hw
    refine ⟨pos, m9, ?_⟩
    obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by have := E_two hw; omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, S = u + 8 := ⟨S - 8, by omega⟩
    obtain ⟨X, hX⟩ : ∃ X, 2^u*3^v*m = X := ⟨_, rfl⟩
    have hb : c + 2^(u+8)*3^(v+2)*m = c + 2304*X := by
      rw [← hX]; ring
    rw [hb] at cap ⊢
    have hW : W303 (c + 2304*X) = residueRank (c + 2304*X) := by
      unfold W303
      rw [if_neg]
      rintro (⟨hm, -⟩ | ⟨-, hd⟩)
      · omega
      · rw [show (2:ℕ)^8 = 256 by norm_num] at hd
        omega
    rw [hW]; exact cap
  · obtain ⟨pos, m9, cap⟩ := tariff_spec c S E m hw
    refine ⟨pos, m9, ?_⟩
    obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by have := E_two hw; omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, S = u + 22 := ⟨S - 22, by omega⟩
    obtain ⟨X, hX⟩ : ∃ X, 2^u*3^v*m = X := ⟨_, rfl⟩
    have hb : c + 2^(u+22)*3^(v+2)*m = c + 37748736*X := by
      rw [← hX]; ring
    rw [hb] at cap ⊢
    have hW : W303 (c + 37748736*X) = residueRank (c + 37748736*X) := by
      unfold W303
      rw [if_neg]
      rintro (⟨-, ⟨hd, -⟩ | ⟨hd, -⟩⟩ | ⟨hm, -⟩)
      · rw [show (2:ℕ)^20 = 1048576 by norm_num] at hd
        omega
      · have hd' : 2^20 ∣ 56 + 72 * ((c + 37748736*X) / 288) :=
          dvd_trans (pow_dvd_pow 2 (by norm_num)) hd
        rw [show (2:ℕ)^20 = 1048576 by norm_num] at hd'
        omega
      · omega
    rw [hW]; exact cap
  · obtain ⟨pos, m9, cap⟩ := tariff_spec c S E m hw
    refine ⟨pos, m9, ?_⟩
    obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by have := E_two hw; omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by have := S_five_of_82 hw h3; omega⟩
    obtain ⟨X, hX⟩ : ∃ X, 2^u*3^v*m = X := ⟨_, rfl⟩
    have hb : c + 2^(u+5)*3^(v+2)*m = c + 288*X := by
      rw [← hX]; ring
    rw [hb] at cap ⊢
    have hW : W303 (c + 288*X) = residueRank (c + 288*X) := by
      unfold W303
      rw [if_neg]
      rintro (⟨hm, -⟩ | ⟨hm, -⟩) <;> omega
    rw [hW]; exact cap
  · exact absurd rfl hw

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

end Sound

/-- The height-38 certificate: one class `n ≡ 41 (mod 54)`, six helpers. -/
def cert38 : List (ℕ × ℕ × ℕ) :=
  [(16904991277387,38,4), (1056561955147,34,4), (939166182100,37,2),
   (16046534689012,30,9), (5348844896338,30,8), (5711876849755,19,15)]

theorem cert_ok : checkW 38 1 41 cert38 = true := by decide +kernel

/-- **Row 303 at exact own height 38, at the W303 caller.** With `272 + 432 i = 2^38 n`, `n` odd,
the callback at `91 + 144 i` follows from `TriplingAgreementBelowWith W303 P (91 + 144 i)`. -/
theorem q303_height38_W303 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ)
    (hn : n % 2 = 1) (h : 272 + 432*i = 2^38*n)
    (below : TriplingAgreementBelowWith W303 P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have h27 : n % 27 = 14 := by
    have e : (2^38*n) % 27 = 2 := by rw [← h]; clear h below; omega
    rw [Nat.mul_mod, show (2:ℕ)^38 % 27 = 4 by norm_num] at e
    clear h below; omega
  obtain ⟨m, hm⟩ : ∃ m, n = 41 + 54*m := ⟨n / 54, by clear h below; omega⟩
  exact classW_sound hp 38 1 41 cert38 cert_ok (by norm_num) i n m h (by rw [hm]; ring) below

#print axioms q303_height38_W303

end CollatzConjecture.ThreeRow303Height38Residue
