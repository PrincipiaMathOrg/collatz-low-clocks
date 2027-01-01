set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4106.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4106, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4106 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4106.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4106

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 4106: u = 0 + 4106*2 = 8212, B = 4730194, arrivals 84/146. -/
theorem cell0_arrivals :
    iter 84 4730194 = 1 ∧ iter 146 42571745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4730194 ↔ P 42571745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4730194 = iter 145 42571745 := by
  decide +kernel
/-- Cell 1 at j = 4106: u = 1 + 4106*4 = 16425, B = 9460882, arrivals 85/155. -/
theorem cell1_arrivals :
    iter 85 9460882 = 1 ∧ iter 155 85147937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9460882 ↔ P 85147937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 9460882 = iter 154 85147937 := by
  decide +kernel
/-- Cell 2 at j = 4106: u = 7 + 4106*8 = 32855, B = 18924562, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 18924562 = 1 ∧ iter 86 170321057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18924562 ↔ P 170321057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 72, value 602. -/
theorem cell2_meet : iter 72 18924562 = iter 72 170321057 := by
  decide +kernel
/-- Cell 3 at j = 4106: u = 11 + 4106*16 = 65707, B = 37847314, arrivals 87/130. -/
theorem cell3_arrivals :
    iter 87 37847314 = 1 ∧ iter 130 340625825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37847314 ↔ P 340625825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37847314 ≠ iter k 340625825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4106: u = 19 + 4106*32 = 131411, B = 75692818, arrivals 93/120. -/
theorem cell4_arrivals :
    iter 93 75692818 = 1 ∧ iter 120 681235361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75692818 ↔ P 681235361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75692818 ≠ iter k 681235361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4106: u = 3 + 4106*64 = 262787, B = 151365394, arrivals 121/121. -/
theorem cell5_arrivals :
    iter 121 151365394 = 1 ∧ iter 121 1362288545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151365394 ↔ P 1362288545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 243281. -/
theorem cell5_meet : iter 60 151365394 = iter 60 1362288545 := by
  decide +kernel
/-- Cell 6 at j = 4106: u = 99 + 4106*128 = 525667, B = 302784274, arrivals 90/133. -/
theorem cell6_arrivals :
    iter 90 302784274 = 1 ∧ iter 133 2725058465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302784274 ↔ P 2725058465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 302784274 ≠ iter k 2725058465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4106: u = 35 + 4106*256 = 1051171, B = 605474578, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 605474578 = 1 ∧ iter 126 5449271201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605474578 ↔ P 5449271201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 19179227. -/
theorem cell7_meet : iter 24 605474578 = iter 24 5449271201 := by
  decide +kernel
/-- Cell 8 at j = 4106: u = 419 + 4106*512 = 2102691, B = 1211150098, arrivals 135/108. -/
theorem cell8_arrivals :
    iter 135 1211150098 = 1 ∧ iter 108 10900350881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211150098 ↔ P 10900350881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1211150098 ≠ iter k 10900350881 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4106: u = 675 + 4106*1024 = 4205219, B = 2422206226, arrivals 201/201. -/
theorem cell9_arrivals :
    iter 201 2422206226 = 1 ∧ iter 201 21799856033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2422206226 ↔ P 21799856033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 86317490. -/
theorem cell9_meet : iter 27 2422206226 = iter 27 21799856033 := by
  decide +kernel
/-- Cell 10 at j = 4106: u = 163 + 4106*2048 = 8409251, B = 4843728658, arrivals 94/175. -/
theorem cell10_arrivals :
    iter 94 4843728658 = 1 ∧ iter 175 43593557921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4843728658 ↔ P 43593557921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4843728658 ≠ iter k 43593557921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4106: u = 1187 + 4106*4096 = 16819363, B = 9687953170, arrivals 222/157. -/
theorem cell11_arrivals :
    iter 222 9687953170 = 1 ∧ iter 157 87191578529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9687953170 ↔ P 87191578529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9687953170 ≠ iter k 87191578529 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4106: u = 7331 + 4106*8192 = 33643683, B = 19378761490, arrivals 112/180. -/
theorem cell12_arrivals :
    iter 112 19378761490 = 1 ∧ iter 180 174408853409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19378761490 ↔ P 174408853409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 19378761490 = iter 179 174408853409 := by
  decide +kernel
/-- Cell 13 at j = 4106: u = 3235 + 4106*16384 = 67275939, B = 38750940946, arrivals 113/113. -/
theorem cell13_arrivals :
    iter 113 38750940946 = 1 ∧ iter 113 348758468513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38750940946 ↔ P 348758468513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 68, value 243290. -/
theorem cell13_meet : iter 68 38750940946 = iter 68 348758468513 := by
  decide +kernel
/-- Cell 14 at j = 4106: u = 11427 + 4106*32768 = 134556835, B = 77504737042, arrivals 114/114. -/
theorem cell14_arrivals :
    iter 114 77504737042 = 1 ∧ iter 114 697542633377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77504737042 ↔ P 697542633377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 73, value 136856. -/
theorem cell14_meet : iter 73 77504737042 = iter 73 697542633377 := by
  decide +kernel
/-- Cell 16 at j = 4106: u = 27811 + 4106*131072 = 538209443, B = 310008639250, arrivals 100/184. -/
theorem cell16_arrivals :
    iter 100 310008639250 = 1 ∧ iter 184 2790077753249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310008639250 ↔ P 2790077753249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 310008639250 = iter 183 2790077753249 := by
  decide +kernel
/-- Cell 17 at j = 4106: u = 224419 + 4106*262144 = 1076587683, B = 620114505490, arrivals 201/133. -/
theorem cell17_arrivals :
    iter 201 620114505490 = 1 ∧ iter 133 5581030549409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620114505490 ↔ P 5581030549409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 620114505490 = iter 200 5581030549409 := by
  decide +kernel
/-- Cell 18 at j = 4106: u = 93347 + 4106*524288 = 2152819875, B = 1240024248082, arrivals 102/102. -/
theorem cell18_arrivals :
    iter 102 1240024248082 = 1 ∧ iter 102 11160218232737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1240024248082 ↔ P 11160218232737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 58323260. -/
theorem cell18_meet : iter 54 1240024248082 = iter 54 11160218232737 := by
  decide +kernel
/-- Cell 28 at j = 4106: u = 409824419 + 4106*452984832 = 1860365544611, B = 1071570553696018, arrivals 107/215. -/
theorem cell28_arrivals :
    iter 107 1071570553696018 = 1 ∧ iter 215 9644134983264161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071570553696018 ↔ P 9644134983264161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 1071570553696018 = iter 214 9644134983264161 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4106: [3, 4, 6, 8, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37847314 ≠ iter k 340625825 ∧
    iter k 75692818 ≠ iter k 681235361 ∧
    iter k 302784274 ≠ iter k 2725058465 ∧
    iter k 1211150098 ≠ iter k 10900350881 ∧
    iter k 4843728658 ≠ iter k 43593557921 ∧
    iter k 9687953170 ≠ iter k 87191578529 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ4106
