import Collatz.Community.Ledger.ThreeCentre314ResidueRank

/-! # Row 314 at the residue rank: every height `a ≥ 38`, and the odd cofactors of height 36

Row-314 parent `b = 82 + 288h` with `46 + 162h = 2^a n`. @kolpakovalexander's
`ThreeCentre314ResidueRank.q314_from49_residue` gives the callback `P b ↔ P (9b - 1)` for every
`a ≥ 49` from the same-caller `TriplingAgreementBelowWith residueRank P b`, with @erichou's centre
ladders 6004 and 532 (`ThreeCentre314`). That pair stops at 49: the 532 gate needs `E = F + 2 ≥ 2`,
and at `F = -1` both price bases fail (`3^4 + 1 > 2^3` and `3^2 + 1 > 2^1`).

This file proves heights `38..48` at the same caller and budget with finite certificates, and
exports `q314_from38_residue` for every `a ≥ 38` with no parity premise (an even cofactor moves
the source to height `a + 1`; heights `≥ 49` are `q314_from49_residue`). It also exports
`q314_h36_odd_residue`, the exact height 36 (odd `n`).

## Method

A cofactor class `n = r + 2^t·81·m` gives `b = b0 + Bc m`, `9 b0 = 2^(a+4) r + 2`,
`Bc = 2^(a+4+t)·9`. A certificate is a list of bottom helpers `c + 2^S 3^E m`. Each helper's two
arms run `S` forced shortcut steps (`ThreeGradeLadder.affine_run`) to nodes `v + 3^y m`, and
`walk` joins the node of `b` to the node of `9b - 1`. The checker is the one of
`ThreeRow314Height41Classes` with the price changed to `residueRank`:

* the caller costs at least `243 b` (`residueRank_314`);
* a helper costs at most `w` times its value, `w = tariff c S E`: `81` on row 224 (row 303) when
  the helper index is fixed modulo 12 (modulo 8) away from the class `9` (`5`), else `128` (`122`);
  `243` on row 314 when the index is fixed modulo 4 away from `3`, else `384`
  (`residueRank_224`, `residueRank_303`, `residueRank_314`);
* a helper is bought when `w c < 243 b0` and `w 2^S 3^E ≤ 243 Bc`, for every `m` at once.

So a row-224 or row-303 helper may be up to three times the caller, where the original rank allows
only helpers below the caller. Heights 39..48 each need one class (`t = 1`, every odd cofactor),
height 38 needs seven classes (`t ≤ 5`) and height 36 three (`t ≤ 3`). `covers` checks that the
classes of a table exhaust the odd cofactors allowed by the equation. Certificates were found by
a bidirectional search over the forced-affine graph and replayed independently with the literal
`residueRank` on actual values.

## Scope

Not claimed: row 314 at `residueRank` for `a ≤ 37`, except odd `n` at `a = 36`. At this price the
same search with dyadic depth up to 11 leaves 2 classes open at each of `a = 32, 34, 37` and more
at `a = 30, 31, 33, 35`; lower heights were not searched to that depth. Original-rank results
(`ThreeRowsOriginalStatus`, funded heights 38, 40, `≥ 42`) are for a different caller and are not
used; the original-rank walls at `a ≤ 37` and at `a = 41` are for the original price and say
nothing at this one.

Connection to Collatz: `TriplingNineStackedThree.residue_agreement` derives every tripling
comparison `P b ↔ P (9b - 1)` from the three bottom callbacks (rows 224, 303, 314) at
`residueRank`, and the accepted Three reduction turns those comparisons into convergence of every
positive start, hence `noDivergentOrbit` and `noNontrivialCycle`. This file extends the row-314
bottom callback at `residueRank` from `a ≥ 49` to `a ≥ 38` (and odd `n` at `a = 36`). Row 314 at
`a ≤ 37`, and the whole row-224 and row-303 callbacks at this rank, remain open, so neither
`noDivergentOrbit` nor `noNontrivialCycle` is proved here.

Credits: @kolpakovalexander (`q314_from49_residue`, residue repricing), @erichou (`ThreeCentre314`
ladders, `ThreeMeetingChain` chains), the rank change `TriplingNineStackedThreeRankChange`
(@kolpakovalexander), the class checker of `ThreeRow314Height41Classes` (@DreamingOfClouds). -/

namespace CollatzConjecture.ThreeRow314Height38Residue
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder

/-- Node reached by `k` forced steps from `c + 2^k 3^e m`: `(T^k c, e + #odd)`. -/
def arm (c k e : ℕ) : ℕ × ℕ := (shortcutStep^[k] c, e + oddc k c)

/-- Residue tariff bound of the helper `c + 2^S 3^E m` (`0`: not an admitted bottom helper). -/
def tariff (c S E : ℕ) : ℕ :=
  if E < 2 then 0
  else if 5 ≤ S ∧ c % 288 = 244 then
    (if (c / 288) % 12 ≠ 9 ∧ (2^(S-5)*3^(E-2)) % 12 = 0 then 81 else 128)
  else if 4 ≤ S ∧ c % 144 = 91 then
    (if (c / 144) % 8 ≠ 5 ∧ (2^(S-4)*3^(E-2)) % 8 = 0 then 81 else 122)
  else if 5 ≤ S ∧ c % 288 = 82 then
    (if (c / 288) % 4 ≠ 3 ∧ (2^(S-5)*3^(E-2)) % 4 = 0 then 243 else 384)
  else 0

/-- A helper `(c, S, E)` is purchasable below `b0 + Bc m` at the residue rank. -/
def okH (b0 Bc : ℕ) (h : ℕ × ℕ × ℕ) : Bool :=
  decide (tariff h.1 h.2.1 h.2.2 ≠ 0) && decide (tariff h.1 h.2.1 h.2.2 * h.1 < 243*b0) &&
    decide (tariff h.1 h.2.1 h.2.2 * (2^h.2.1*3^h.2.2) ≤ 243*Bc)

/-- Walk along the helpers; each helper must touch the current node with one arm. -/
def walk : ℕ × ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ)
  | cur, [] => some cur
  | cur, h :: rest =>
    if cur = arm h.1 h.2.1 h.2.2 then walk (arm (9*h.1-1) h.2.1 (h.2.2+2)) rest
    else if cur = arm (9*h.1-1) h.2.1 (h.2.2+2) then walk (arm h.1 h.2.1 h.2.2) rest
    else none

/-- The class check for height `a`, dyadic depth `t`, residue `r`. -/
def check (a t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) : Bool :=
  let b0 := (2^(a+4)*r + 2)/9
  decide ((2^(a+4)*r + 2) % 9 = 0) && cert.all (okH b0 (2^(a+4+t)*9)) &&
    decide (walk (arm b0 (a+4+t) 2) cert = some (arm (9*b0-1) (a+4+t) 4))

/-- The classes of a table exhaust the odd cofactors `s` with `2^a s ≡ 46 (mod 162)`. -/
def covers (a tmax : ℕ) (tab : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  (List.range (2^tmax*81)).all (fun s => s % 2 == 0 || (2^a*s) % 162 != 46 ||
    tab.any (fun e => decide (e.1 ≤ tmax) && s % (2^e.1*81) == e.2.1))

theorem covers_sound (a tmax : ℕ) (tab : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)))
    (hc : covers a tmax tab = true) (ht : 1 ≤ tmax) (ha : 1 ≤ a) (h n : ℕ) (hn : n % 2 = 1)
    (eq : 46 + 162*h = 2^a*n) : ∃ e ∈ tab, n % (2^e.1*81) = e.2.1 := by
  have hM : 0 < 2^tmax*81 := by positivity
  have hs : n % (2^tmax*81) < 2^tmax*81 := Nat.mod_lt _ hM
  have key := List.all_eq_true.mp hc (n % (2^tmax*81)) (List.mem_range.mpr hs)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at key
  have d2 : 2 ∣ 2^tmax*81 := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) 81
  rcases key with (h1 | h2) | ⟨e, he, het, hr⟩
  · exfalso
    have := Nat.mod_mod_of_dvd n d2
    omega
  · exfalso
    apply h2
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have split := Nat.mod_add_div n (2^tmax*81)
    have e1 : 2^(a'+1)*n = 2^(a'+1)*(n % (2^tmax*81)) + 162*(2^a'*2^tmax*(n / (2^tmax*81))) := by
      conv_lhs => rw [← split]
      ring
    omega
  · refine ⟨e, he, ?_⟩
    rw [← hr]
    exact (Nat.mod_mod_of_dvd n (mul_dvd_mul_right (pow_dvd_pow 2 het) 81)).symm

private theorem spec224 (c u v m : ℕ) (hc : c % 288 = 244) :
    0 < c + 2^(u+5)*3^(v+2)*m ∧ (c + 2^(u+5)*3^(v+2)*m) % 9 = 1 ∧
      residueRank (c + 2^(u+5)*3^(v+2)*m) ≤
        (if (c / 288) % 12 ≠ 9 ∧ (2^u*3^v) % 12 = 0 then 81 else 128) *
          (c + 2^(u+5)*3^(v+2)*m) := by
  have hV : c + 2^(u+5)*3^(v+2)*m = 244 + 288*(c / 288 + 2^u*3^v*m) := by
    have : 2^(u+5)*3^(v+2)*m = 288*(2^u*3^v*m) := by ring
    rw [this]; omega
  rw [hV, residueRank_224]
  refine ⟨by omega, by omega, Nat.mul_le_mul_right _ ?_⟩
  by_cases hk : (c / 288 + 2^u*3^v*m) % 12 = 9
  · rw [if_pos hk]
    split_ifs with hq
    · exfalso
      obtain ⟨Q, hQ⟩ := Nat.dvd_of_mod_eq_zero hq.2
      rw [hQ, show 12*Q*m = 12*(Q*m) by ring] at hk
      exact hq.1 (by omega)
    · exact le_refl _
  · rw [if_neg hk]; split_ifs <;> norm_num

private theorem spec303 (c u v m : ℕ) (hc : c % 144 = 91) :
    0 < c + 2^(u+4)*3^(v+2)*m ∧ (c + 2^(u+4)*3^(v+2)*m) % 9 = 1 ∧
      residueRank (c + 2^(u+4)*3^(v+2)*m) ≤
        (if (c / 144) % 8 ≠ 5 ∧ (2^u*3^v) % 8 = 0 then 81 else 122) *
          (c + 2^(u+4)*3^(v+2)*m) := by
  have hV : c + 2^(u+4)*3^(v+2)*m = 91 + 144*(c / 144 + 2^u*3^v*m) := by
    have : 2^(u+4)*3^(v+2)*m = 144*(2^u*3^v*m) := by ring
    rw [this]; omega
  rw [hV, residueRank_303]
  refine ⟨by omega, by omega, Nat.mul_le_mul_right _ ?_⟩
  by_cases hk : (c / 144 + 2^u*3^v*m) % 8 = 5
  · rw [if_pos hk]
    split_ifs with hq
    · exfalso
      obtain ⟨Q, hQ⟩ := Nat.dvd_of_mod_eq_zero hq.2
      rw [hQ, show 8*Q*m = 8*(Q*m) by ring] at hk
      exact hq.1 (by omega)
    · exact le_refl _
  · rw [if_neg hk]; split_ifs <;> norm_num

private theorem spec314 (c u v m : ℕ) (hc : c % 288 = 82) :
    0 < c + 2^(u+5)*3^(v+2)*m ∧ (c + 2^(u+5)*3^(v+2)*m) % 9 = 1 ∧
      residueRank (c + 2^(u+5)*3^(v+2)*m) ≤
        (if (c / 288) % 4 ≠ 3 ∧ (2^u*3^v) % 4 = 0 then 243 else 384) *
          (c + 2^(u+5)*3^(v+2)*m) := by
  have hV : c + 2^(u+5)*3^(v+2)*m = 82 + 288*(c / 288 + 2^u*3^v*m) := by
    have : 2^(u+5)*3^(v+2)*m = 288*(2^u*3^v*m) := by ring
    rw [this]; omega
  rw [hV, residueRank_314]
  refine ⟨by omega, by omega, Nat.mul_le_mul_right _ ?_⟩
  by_cases hk : (c / 288 + 2^u*3^v*m) % 4 = 3
  · rw [if_pos hk]
    split_ifs with hq
    · exfalso
      obtain ⟨Q, hQ⟩ := Nat.dvd_of_mod_eq_zero hq.2
      rw [hQ, show 4*Q*m = 4*(Q*m) by ring] at hk
      exact hq.1 (by omega)
    · exact le_refl _
  · rw [if_neg hk]; split_ifs <;> norm_num

/-- An admitted helper is a positive bottom parent, `1 mod 9`, priced at most `tariff` times its
value at the residue rank, for every `m`. -/
theorem tariff_spec (c S E m : ℕ) (hw : tariff c S E ≠ 0) :
    0 < c + 2^S*3^E*m ∧ (c + 2^S*3^E*m) % 9 = 1 ∧
      residueRank (c + 2^S*3^E*m) ≤ tariff c S E * (c + 2^S*3^E*m) := by
  by_cases hE : E < 2
  · exact (hw (by rw [tariff, if_pos hE])).elim
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by omega⟩
  by_cases h1 : 5 ≤ S ∧ c % 288 = 244
  · obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by omega⟩
    rw [tariff, if_neg hE, if_pos h1, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact spec224 c u v m h1.2
  by_cases h2 : 4 ≤ S ∧ c % 144 = 91
  · obtain ⟨u, rfl⟩ : ∃ u, S = u + 4 := ⟨S - 4, by omega⟩
    rw [tariff, if_neg hE, if_neg h1, if_pos h2, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact spec303 c u v m h2.2
  by_cases h3 : 5 ≤ S ∧ c % 288 = 82
  · obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by omega⟩
    rw [tariff, if_neg hE, if_neg h1, if_neg h2, if_pos h3, Nat.add_sub_cancel,
      Nat.add_sub_cancel]
    exact spec314 c u v m h3.2
  · exact (hw (by rw [tariff, if_neg hE, if_neg h1, if_neg h2, if_neg h3])).elim

section Sound
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

theorem arm_iff (c k e m : ℕ) :
    P (c + 2^k*3^e*m) ↔ P ((arm c k e).1 + 3^(arm c k e).2*m) := by
  have e1 : c + 2^k*3^e*m = c + 2^k*(3^e*m) := by ring
  rw [e1, affine_run hp k]
  simp only [arm]
  rw [show 3^(e + oddc k c)*m = 3^(oddc k c)*(3^e*m) by rw [pow_add]; ring]

theorem helper_iff (b0 Bc m : ℕ) (h : ℕ × ℕ × ℕ) (hok : okH b0 Bc h = true)
    (floor : 243*(b0 + Bc*m) ≤ residueRank (b0 + Bc*m))
    (below : TriplingAgreementBelowWith residueRank P (b0 + Bc*m)) :
    P ((arm h.1 h.2.1 h.2.2).1 + 3^(arm h.1 h.2.1 h.2.2).2*m) ↔
      P ((arm (9*h.1-1) h.2.1 (h.2.2+2)).1 + 3^(arm (9*h.1-1) h.2.1 (h.2.2+2)).2*m) := by
  obtain ⟨c, S, E⟩ := h
  dsimp only at hok ⊢
  simp only [okH, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hw, hc⟩, hS⟩ := hok
  obtain ⟨pos, m9, cap⟩ := tariff_spec c S E m hw
  have c1 : 1 ≤ c := by
    have := (tariff_spec c S E 0 hw).2.1
    simp only [Nat.mul_zero, Nat.add_zero] at this
    omega
  have q : P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
    apply below _ pos m9
    have e1 : tariff c S E * (c + 2^S*3^E*m) =
        tariff c S E * c + tariff c S E * (2^S*3^E) * m := by ring
    have h3 : tariff c S E * (2^S*3^E) * m ≤ 243*Bc*m := Nat.mul_le_mul_right m hS
    have e2 : 243*(b0 + Bc*m) = 243*b0 + 243*Bc*m := by ring
    omega
  have e9 : 9*(c + 2^S*3^E*m) - 1 = (9*c - 1) + 2^S*3^(E+2)*m := by
    have : 9*(2^S*3^E*m) = 2^S*3^(E+2)*m := by ring
    omega
  rw [e9] at q
  rw [← arm_iff hp, ← arm_iff hp]
  exact q

theorem walk_sound (b0 Bc m : ℕ) (floor : 243*(b0 + Bc*m) ≤ residueRank (b0 + Bc*m))
    (below : TriplingAgreementBelowWith residueRank P (b0 + Bc*m)) :
    ∀ (cert : List (ℕ × ℕ × ℕ)) (cur fin : ℕ × ℕ), cert.all (okH b0 Bc) = true →
      walk cur cert = some fin → (P (cur.1 + 3^cur.2*m) ↔ P (fin.1 + 3^fin.2*m)) := by
  intro cert
  induction cert with
  | nil => intro cur fin _ hw; simp only [walk, Option.some.injEq] at hw; rw [hw]
  | cons h rest ih =>
    intro cur fin hall hw
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hh := helper_iff hp b0 Bc m h hall.1 floor below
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

/-- **Soundness of one checked class at the residue rank.** -/
theorem class_sound (a t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) (hc : check a t r cert = true)
    (h n m : ℕ) (hh : 46 + 162*h = 2^a*n) (hm : n = r + 2^t*81*m)
    (below : TriplingAgreementBelowWith residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  have floor : 243*(82 + 288*h) ≤ residueRank (82 + 288*h) := by
    rw [residueRank_314]; split <;> omega
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h9, hall⟩, hw⟩ := hc
  set b0 := (2^(a+4)*r + 2)/9 with hb0
  have e9 : 9*b0 = 2^(a+4)*r + 2 := by omega
  have hb : 82 + 288*h = b0 + 2^(a+4+t)*9*m := by
    have h1 : 9*(82 + 288*h) = 2 + 16*(46 + 162*h) := by ring
    rw [hh, hm] at h1
    have h2 : 2 + 16*(2^a*(r + 2^t*81*m)) = 9*(b0 + 2^(a+4+t)*9*m) := by
      rw [mul_add 9, e9]; ring
    omega
  rw [hb] at below floor ⊢
  have lo : P (b0 + 2^(a+4+t)*9*m) ↔ P ((arm b0 (a+4+t) 2).1 + 3^(arm b0 (a+4+t) 2).2*m) := by
    rw [show b0 + 2^(a+4+t)*9*m = b0 + 2^(a+4+t)*3^2*m by norm_num]
    exact arm_iff hp _ _ _ _
  have b1 : 1 ≤ b0 := by omega
  have up : P (9*(b0 + 2^(a+4+t)*9*m) - 1) ↔
      P ((arm (9*b0-1) (a+4+t) 4).1 + 3^(arm (9*b0-1) (a+4+t) 4).2*m) := by
    have : 9*(b0 + 2^(a+4+t)*9*m) - 1 = (9*b0 - 1) + 2^(a+4+t)*3^4*m := by
      have : 9*(2^(a+4+t)*9*m) = 2^(a+4+t)*3^4*m := by ring
      omega
    rw [this]
    exact arm_iff hp _ _ _ _
  rw [lo, up]
  exact walk_sound hp b0 _ m floor below cert _ _ hall hw

/-- One table at one height: odd cofactors are covered, every class is certified. -/
theorem table_sound (a tmax : ℕ) (tab : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)))
    (hok : tab.all (fun e => check a e.1 e.2.1 e.2.2) = true)
    (hcov : covers a tmax tab = true) (ht : 1 ≤ tmax) (ha : 1 ≤ a)
    (h n : ℕ) (hn : n % 2 = 1) (hh : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  obtain ⟨e, he, hr⟩ := covers_sound a tmax tab hcov ht ha h n hn hh
  have hc : check a e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp hok e he
  have hm : n = e.2.1 + 2^e.1*81*(n / (2^e.1*81)) := by
    have := Nat.mod_add_div n (2^e.1*81); rw [hr] at this; omega
  exact class_sound hp a e.1 e.2.1 e.2.2 hc h n _ hh hm below

end Sound

/-! ## Certificate tables `(t, r, helpers)`: cofactor `n ≡ r (mod 2^t·81)` -/

def tab36 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (2,73,[(13377391471675,41,3),(8035497935092,26,12),(25396141621492,34,8),(24106493804779,26,13),(9523553108059,31,9),(16930761080923,35,7),(5016521801755,38,4),(16070995869787,27,12)]),
  (3,235,[(43064205421627,42,3),(25867698831604,27,12),(16149077032978,39,4),(81754702479451,35,8)]),
  (3,559,[(2700997543252,32,6),(1067060757844,37,2)])]
theorem tab36_ok : tab36.all (fun e => check 36 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab36_cov : covers 36 3 tab36 = true := by
  decide +kernel

def tab38 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (3,241,[(198736726720843,41,5),(99368363360404,40,5),(176654868196123,44,3)]),
  (3,565,[(15996026836,23,7),(8425890676,30,2)]),
  (4,79,[(77210149861819,47,2),(82450487181547,36,9),(31340767878235,14,22)]),
  (4,403,[(332327389495627,42,5),(98467374660724,45,2)]),
  (4,1051,[(866690040594763,42,5),(1155586720792843,44,4),(770391147195163,45,3)]),
  (5,727,[(599508715045195,43,5),(199836238348306,43,4),(1011670956638299,39,8)]),
  (5,2023,[(1668234017243467,43,5),(988583121329851,47,2),(5792479226290,38,3)])]
theorem tab38_ok : tab38.all (fun e => check 38 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab38_cov : covers 38 5 tab38 = true := by
  decide +kernel

def tab39 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (1,161,[(265532058108235,40,5),(354042744144139,42,4),(298723565371483,37,7),(88510686035995,40,4),(283554009317467,29,12)])]
theorem tab39_ok : tab39.all (fun e => check 39 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab39_cov : covers 39 1 tab39 = true := by
  decide +kernel

def tab40 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (1,121,[(399122720883019,41,5),(532163627843851,43,4),(449013060993115,38,7),(133040906960923,41,4),(426211616489563,30,12)])]
theorem tab40_ok : tab40.all (fun e => check 40 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab40_cov : covers 40 1 tab40 = true := by
  decide +kernel

def tab41 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (1,101,[(1067290246250740,30,13),(355763415416914,30,12),(379909467537499,19,19)])]
theorem tab41_ok : tab41.all (fun e => check 41 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab41_cov : covers 41 1 tab41 = true := by
  decide +kernel

def tab42 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (1,91,[(1200666697531723,43,5),(1600888930042123,45,4),(1350750034722907,40,7),(400222232510491,43,4),(1282157259522139,32,12)])]
theorem tab42_ok : tab42.all (fun e => check 42 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab42_cov : covers 42 1 tab42 = true := by
  decide +kernel

def tab43 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (1,5,[(211344603218164,32,13),(200612260085995,24,18),(79254226206811,29,14)])]
theorem tab43_ok : tab43.all (fun e => check 43 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab43_cov : covers 43 1 tab43 = true := by
  decide +kernel

def tab44 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (1,43,[(3635127175348468,33,13),(3450530873475307,25,18),(1363172690755675,30,14)])]
theorem tab44_ok : tab44.all (fun e => check 44 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab44_cov : covers 44 1 tab44 = true := by
  decide +kernel

def tab45 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (1,143,[(24177822608130292,34,13),(22950042553811179,26,18),(9066683478048859,31,14)])]
theorem tab45_ok : tab45.all (fun e => check 45 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab45_cov : covers 45 1 tab45 = true := by
  decide +kernel

def tab46 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (1,31,[(10482692319609076,35,13),(9950368100253931,27,18),(3931009619853403,32,14)])]
theorem tab46_ok : tab46.all (fun e => check 46 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab46_cov : covers 46 1 tab46 = true := by
  decide +kernel

def tab47 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (1,137,[(92653474050740539,36,13),(82358643600654868,39,11)])]
theorem tab47_ok : tab47.all (fun e => check 47 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab47_cov : covers 47 1 tab47 = true := by
  decide +kernel

def tab48 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (1,109,[(147433995204821236,37,13),(139947112635826411,29,18),(55287748201807963,34,14)])]
theorem tab48_ok : tab48.all (fun e => check 48 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab48_cov : covers 48 1 tab48 = true := by
  decide +kernel

section Heights
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- Height 36, odd cofactor, at the residue rank. -/
theorem q314_h36_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^36*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 36 3 tab36 tab36_ok tab36_cov (by norm_num) (by norm_num) h n hn equation below

/-- Height 38, odd cofactor, at the residue rank. -/
theorem q314_h38_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^38*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 38 5 tab38 tab38_ok tab38_cov (by norm_num) (by norm_num) h n hn equation below

/-- Height 39, odd cofactor, at the residue rank. -/
theorem q314_h39_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^39*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 39 1 tab39 tab39_ok tab39_cov (by norm_num) (by norm_num) h n hn equation below

/-- Height 40, odd cofactor, at the residue rank. -/
theorem q314_h40_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^40*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 40 1 tab40 tab40_ok tab40_cov (by norm_num) (by norm_num) h n hn equation below

/-- Height 41, odd cofactor, at the residue rank. -/
theorem q314_h41_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^41*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 41 1 tab41 tab41_ok tab41_cov (by norm_num) (by norm_num) h n hn equation below

/-- Height 42, odd cofactor, at the residue rank. -/
theorem q314_h42_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^42*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 42 1 tab42 tab42_ok tab42_cov (by norm_num) (by norm_num) h n hn equation below

/-- Height 43, odd cofactor, at the residue rank. -/
theorem q314_h43_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^43*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 43 1 tab43 tab43_ok tab43_cov (by norm_num) (by norm_num) h n hn equation below

/-- Height 44, odd cofactor, at the residue rank. -/
theorem q314_h44_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^44*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 44 1 tab44 tab44_ok tab44_cov (by norm_num) (by norm_num) h n hn equation below

/-- Height 45, odd cofactor, at the residue rank. -/
theorem q314_h45_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^45*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 45 1 tab45 tab45_ok tab45_cov (by norm_num) (by norm_num) h n hn equation below

/-- Height 46, odd cofactor, at the residue rank. -/
theorem q314_h46_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^46*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 46 1 tab46 tab46_ok tab46_cov (by norm_num) (by norm_num) h n hn equation below

/-- Height 47, odd cofactor, at the residue rank. -/
theorem q314_h47_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^47*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 47 1 tab47 tab47_ok tab47_cov (by norm_num) (by norm_num) h n hn equation below

/-- Height 48, odd cofactor, at the residue rank. -/
theorem q314_h48_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^48*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  table_sound hp 48 1 tab48 tab48_ok tab48_cov (by norm_num) (by norm_num) h n hn equation below

private theorem descend : ∀ d h a n, a + d = 49 → 38 ≤ a → 46 + 162*h = 2^a*n →
    TriplingAgreementBelowWith residueRank P (82 + 288*h) →
    (P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1)) := by
  intro d
  induction d with
  | zero =>
    intro h a n hd _ hh below
    exact ThreeCentre314ResidueRank.q314_from49_residue hp h a n (by omega) hh below
  | succ d ih =>
    intro h a n hd ha hh below
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · apply ih h (a+1) k (by omega) (by omega) _ below
      rw [hh, pow_succ]; ring
    · have hn : (2*k+1) % 2 = 1 := by omega
      have ha' : a ≤ 48 := by omega
      interval_cases a
      · exact q314_h38_odd_residue hp h _ hn hh below
      · exact q314_h39_odd_residue hp h _ hn hh below
      · exact q314_h40_odd_residue hp h _ hn hh below
      · exact q314_h41_odd_residue hp h _ hn hh below
      · exact q314_h42_odd_residue hp h _ hn hh below
      · exact q314_h43_odd_residue hp h _ hn hh below
      · exact q314_h44_odd_residue hp h _ hn hh below
      · exact q314_h45_odd_residue hp h _ hn hh below
      · exact q314_h46_odd_residue hp h _ hn hh below
      · exact q314_h47_odd_residue hp h _ hn hh below
      · exact q314_h48_odd_residue hp h _ hn hh below

/-- **Row 314 at the residue rank, every height `a ≥ 38`.** With `46 + 162h = 2^a n` and no parity
premise, the same-caller `TriplingAgreementBelowWith residueRank P (82 + 288h)` gives the callback
at `82 + 288h`. Heights `≥ 49` are `ThreeCentre314ResidueRank.q314_from49_residue`. -/
theorem q314_from38_residue (h a n : ℕ) (ha : 38 ≤ a) (equation : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  by_cases hi : 49 ≤ a
  · exact ThreeCentre314ResidueRank.q314_from49_residue hp h a n hi equation below
  · exact descend hp (49 - a) h a n (by omega) ha equation below

end Heights

#print axioms q314_from38_residue
#print axioms q314_h36_odd_residue

end CollatzConjecture.ThreeRow314Height38Residue
