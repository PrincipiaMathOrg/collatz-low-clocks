set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3683.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3683, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3683 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3683.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3683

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










/-- Cell 0 at j = 3683: u = 0 + 3683*2 = 7366, B = 4242898, arrivals 84/138. -/
theorem cell0_arrivals :
    iter 84 4242898 = 1 ∧ iter 138 38186081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4242898 ↔ P 38186081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4242898 = iter 137 38186081 := by
  decide +kernel
/-- Cell 1 at j = 3683: u = 1 + 3683*4 = 14733, B = 8486290, arrivals 77/112. -/
theorem cell1_arrivals :
    iter 77 8486290 = 1 ∧ iter 112 76376609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8486290 ↔ P 76376609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8486290 ≠ iter k 76376609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3683: u = 7 + 3683*8 = 29471, B = 16975378, arrivals 56/105. -/
theorem cell2_arrivals :
    iter 56 16975378 = 1 ∧ iter 105 152778401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16975378 ↔ P 152778401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16975378 ≠ iter k 152778401 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3683: u = 11 + 3683*16 = 58939, B = 33948946, arrivals 79/114. -/
theorem cell3_arrivals :
    iter 79 33948946 = 1 ∧ iter 114 305540513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33948946 ↔ P 305540513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33948946 ≠ iter k 305540513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3683: u = 19 + 3683*32 = 117875, B = 67896082, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 67896082 = 1 ∧ iter 142 611064737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67896082 ↔ P 611064737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 2583758. -/
theorem cell4_meet : iter 38 67896082 = iter 38 611064737 := by
  decide +kernel
/-- Cell 5 at j = 3683: u = 3 + 3683*64 = 235715, B = 135771922, arrivals 154/116. -/
theorem cell5_arrivals :
    iter 154 135771922 = 1 ∧ iter 116 1221947297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135771922 ↔ P 1221947297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 135771922 = iter 153 1221947297 := by
  decide +kernel
/-- Cell 6 at j = 3683: u = 99 + 3683*128 = 471523, B = 271597330, arrivals 144/136. -/
theorem cell6_arrivals :
    iter 144 271597330 = 1 ∧ iter 136 2444375969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271597330 ↔ P 2444375969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 271597330 = iter 143 2444375969 := by
  decide +kernel
/-- Cell 7 at j = 3683: u = 35 + 3683*256 = 942883, B = 543100690, arrivals 156/118. -/
theorem cell7_arrivals :
    iter 156 543100690 = 1 ∧ iter 118 4887906209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543100690 ↔ P 4887906209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 155, value 2. -/
theorem cell7_meet : iter 155 543100690 = iter 155 4887906209 := by
  decide +kernel
/-- Cell 8 at j = 3683: u = 419 + 3683*512 = 1886115, B = 1086402322, arrivals 138/146. -/
theorem cell8_arrivals :
    iter 138 1086402322 = 1 ∧ iter 146 9777620897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086402322 ↔ P 9777620897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1086402322 = iter 145 9777620897 := by
  decide +kernel
/-- Cell 9 at j = 3683: u = 675 + 3683*1024 = 3772067, B = 2172710674, arrivals 139/112. -/
theorem cell9_arrivals :
    iter 139 2172710674 = 1 ∧ iter 112 19554396065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2172710674 ↔ P 19554396065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2172710674 ≠ iter k 19554396065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3683: u = 163 + 3683*2048 = 7542947, B = 4344737554, arrivals 121/121. -/
theorem cell10_arrivals :
    iter 121 4344737554 = 1 ∧ iter 121 39102637985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4344737554 ↔ P 39102637985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 82, value 32771. -/
theorem cell10_meet : iter 82 4344737554 = iter 82 39102637985 := by
  decide +kernel
/-- Cell 11 at j = 3683: u = 1187 + 3683*4096 = 15086755, B = 8689970962, arrivals 149/160. -/
theorem cell11_arrivals :
    iter 149 8689970962 = 1 ∧ iter 160 78209738657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8689970962 ↔ P 78209738657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8689970962 ≠ iter k 78209738657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3683: u = 7331 + 3683*8192 = 30178467, B = 17382797074, arrivals 134/253. -/
theorem cell12_arrivals :
    iter 134 17382797074 = 1 ∧ iter 253 156445173665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17382797074 ↔ P 156445173665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17382797074 ≠ iter k 156445173665 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3683: u = 3235 + 3683*16384 = 60345507, B = 34759012114, arrivals 162/151. -/
theorem cell13_arrivals :
    iter 162 34759012114 = 1 ∧ iter 151 312831109025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34759012114 ↔ P 312831109025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34759012114 ≠ iter k 312831109025 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3683: u = 11427 + 3683*32768 = 120695971, B = 69520879378, arrivals 163/190. -/
theorem cell14_arrivals :
    iter 163 69520879378 = 1 ∧ iter 190 625687914401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69520879378 ↔ P 625687914401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69520879378 ≠ iter k 625687914401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3683: u = 27811 + 3683*131072 = 482765987, B = 278073208594, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 278073208594 = 1 ∧ iter 127 2502658877345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278073208594 ↔ P 2502658877345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 825782330. -/
theorem cell16_meet : iter 29 278073208594 = iter 29 2502658877345 := by
  decide +kernel
/-- Cell 17 at j = 3683: u = 224419 + 3683*262144 = 965700771, B = 556243644178, arrivals 120/155. -/
theorem cell17_arrivals :
    iter 120 556243644178 = 1 ∧ iter 155 5006192797601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556243644178 ↔ P 5006192797601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 556243644178 ≠ iter k 5006192797601 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3683: u = 93347 + 3683*524288 = 1931046051, B = 1112282525458, arrivals 167/202. -/
theorem cell18_arrivals :
    iter 167 1112282525458 = 1 ∧ iter 202 10010542729121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1112282525458 ↔ P 10010542729121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1112282525458 ≠ iter k 10010542729121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3683: u = 409824419 + 3683*452984832 = 1668752960675, B = 961201705348882, arrivals 134/283. -/
theorem cell28_arrivals :
    iter 134 961201705348882 = 1 ∧ iter 283 8650815348139937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961201705348882 ↔ P 8650815348139937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 961201705348882 ≠ iter k 8650815348139937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3683: [1, 2, 3, 9, 11, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8486290 ≠ iter k 76376609 ∧
    iter k 16975378 ≠ iter k 152778401 ∧
    iter k 33948946 ≠ iter k 305540513 ∧
    iter k 2172710674 ≠ iter k 19554396065 ∧
    iter k 8689970962 ≠ iter k 78209738657 ∧
    iter k 17382797074 ≠ iter k 156445173665 ∧
    iter k 34759012114 ≠ iter k 312831109025 ∧
    iter k 69520879378 ≠ iter k 625687914401 ∧
    iter k 556243644178 ≠ iter k 5006192797601 ∧
    iter k 1112282525458 ≠ iter k 10010542729121 ∧
    iter k 961201705348882 ≠ iter k 8650815348139937 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3683
