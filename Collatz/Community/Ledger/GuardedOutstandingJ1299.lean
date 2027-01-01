set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1299.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1299, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1299 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1299.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1299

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










/-- Cell 0 at j = 1299: u = 0 + 1299*2 = 2598, B = 1496530, arrivals 76/92. -/
theorem cell0_arrivals :
    iter 76 1496530 = 1 ∧ iter 92 13468769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1496530 ↔ P 13468769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 91, value 2. -/
theorem cell0_meet : iter 91 1496530 = iter 91 13468769 := by
  decide +kernel
/-- Cell 1 at j = 1299: u = 1 + 1299*4 = 5197, B = 2993554, arrivals 109/139. -/
theorem cell1_arrivals :
    iter 109 2993554 = 1 ∧ iter 139 26941985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2993554 ↔ P 26941985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 2993554 = iter 138 26941985 := by
  decide +kernel
/-- Cell 2 at j = 1299: u = 7 + 1299*8 = 10399, B = 5989906, arrivals 78/94. -/
theorem cell2_arrivals :
    iter 78 5989906 = 1 ∧ iter 94 53909153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5989906 ↔ P 53909153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 2. -/
theorem cell2_meet : iter 93 5989906 = iter 93 53909153 := by
  decide +kernel
/-- Cell 3 at j = 1299: u = 11 + 1299*16 = 20795, B = 11978002, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 11978002 = 1 ∧ iter 111 107802017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11978002 ↔ P 107802017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 18029. -/
theorem cell3_meet : iter 49 11978002 = iter 49 107802017 := by
  decide +kernel
/-- Cell 4 at j = 1299: u = 19 + 1299*32 = 41587, B = 23954194, arrivals 169/112. -/
theorem cell4_arrivals :
    iter 169 23954194 = 1 ∧ iter 112 215587745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23954194 ↔ P 215587745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23954194 ≠ iter k 215587745 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1299: u = 3 + 1299*64 = 83139, B = 47888146, arrivals 162/208. -/
theorem cell5_arrivals :
    iter 162 47888146 = 1 ∧ iter 208 430993313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47888146 ↔ P 430993313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 207, value 2. -/
theorem cell5_meet : iter 207 47888146 = iter 207 430993313 := by
  decide +kernel
/-- Cell 6 at j = 1299: u = 99 + 1299*128 = 166371, B = 95829778, arrivals 114/152. -/
theorem cell6_arrivals :
    iter 114 95829778 = 1 ∧ iter 152 862468001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95829778 ↔ P 862468001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 95829778 = iter 151 862468001 := by
  decide +kernel
/-- Cell 7 at j = 1299: u = 35 + 1299*256 = 332579, B = 191565586, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 191565586 = 1 ∧ iter 164 1724090273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191565586 ↔ P 1724090273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 64726391. -/
theorem cell7_meet : iter 19 191565586 = iter 19 1724090273 := by
  decide +kernel
/-- Cell 8 at j = 1299: u = 419 + 1299*512 = 665507, B = 383332114, arrivals 116/184. -/
theorem cell8_arrivals :
    iter 116 383332114 = 1 ∧ iter 184 3449989025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383332114 ↔ P 3449989025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 183, value 2. -/
theorem cell8_meet : iter 183 383332114 = iter 183 3449989025 := by
  decide +kernel
/-- Cell 9 at j = 1299: u = 675 + 1299*1024 = 1330851, B = 766570258, arrivals 63/101. -/
theorem cell9_arrivals :
    iter 63 766570258 = 1 ∧ iter 101 6899132321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766570258 ↔ P 6899132321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 2. -/
theorem cell9_meet : iter 100 766570258 = iter 100 6899132321 := by
  decide +kernel
/-- Cell 10 at j = 1299: u = 163 + 1299*2048 = 2660515, B = 1532456722, arrivals 167/259. -/
theorem cell10_arrivals :
    iter 167 1532456722 = 1 ∧ iter 259 13792110497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1532456722 ↔ P 13792110497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 258, value 2. -/
theorem cell10_meet : iter 258 1532456722 = iter 258 13792110497 := by
  decide +kernel
/-- Cell 11 at j = 1299: u = 1187 + 1299*4096 = 5321891, B = 3065409298, arrivals 149/103. -/
theorem cell11_arrivals :
    iter 149 3065409298 = 1 ∧ iter 103 27588683681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3065409298 ↔ P 27588683681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 3065409298 = iter 148 27588683681 := by
  decide +kernel
/-- Cell 12 at j = 1299: u = 7331 + 1299*8192 = 10648739, B = 6133673746, arrivals 104/158. -/
theorem cell12_arrivals :
    iter 104 6133673746 = 1 ∧ iter 158 55203063713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6133673746 ↔ P 55203063713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 6133673746 = iter 157 55203063713 := by
  decide +kernel
/-- Cell 13 at j = 1299: u = 3235 + 1299*16384 = 21286051, B = 12260765458, arrivals 121/121. -/
theorem cell13_arrivals :
    iter 121 12260765458 = 1 ∧ iter 121 110346889121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12260765458 ↔ P 110346889121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 98, value 344. -/
theorem cell13_meet : iter 98 12260765458 = iter 98 110346889121 := by
  decide +kernel
/-- Cell 14 at j = 1299: u = 11427 + 1299*32768 = 42577059, B = 24524386066, arrivals 179/174. -/
theorem cell14_arrivals :
    iter 179 24524386066 = 1 ∧ iter 174 220719474593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24524386066 ↔ P 220719474593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24524386066 ≠ iter k 220719474593 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1299: u = 27811 + 1299*131072 = 170290339, B = 98087235346, arrivals 265/124. -/
theorem cell16_arrivals :
    iter 265 98087235346 = 1 ∧ iter 124 882785118113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98087235346 ↔ P 882785118113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 98087235346 ≠ iter k 882785118113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1299: u = 224419 + 1299*262144 = 340749475, B = 196271697682, arrivals 125/193. -/
theorem cell17_arrivals :
    iter 125 196271697682 = 1 ∧ iter 193 1766445279137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196271697682 ↔ P 1766445279137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 196271697682 = iter 192 1766445279137 := by
  decide +kernel
/-- Cell 18 at j = 1299: u = 93347 + 1299*524288 = 681143459, B = 392338632466, arrivals 126/178. -/
theorem cell18_arrivals :
    iter 126 392338632466 = 1 ∧ iter 178 3531047692193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392338632466 ↔ P 3531047692193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 392338632466 = iter 177 3531047692193 := by
  decide +kernel
/-- Cell 28 at j = 1299: u = 409824419 + 1299*452984832 = 588837121187, B = 339170181803794, arrivals 188/237. -/
theorem cell28_arrivals :
    iter 188 339170181803794 = 1 ∧ iter 237 3052531636234145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339170181803794 ↔ P 3052531636234145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 339170181803794 ≠ iter k 3052531636234145 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1299: [4, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 23954194 ≠ iter k 215587745 ∧
    iter k 24524386066 ≠ iter k 220719474593 ∧
    iter k 98087235346 ≠ iter k 882785118113 ∧
    iter k 339170181803794 ≠ iter k 3052531636234145 :=
  ⟨cell4_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1299
