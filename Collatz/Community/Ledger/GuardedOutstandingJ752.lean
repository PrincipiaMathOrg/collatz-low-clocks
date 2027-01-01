set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 752.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 752, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 752 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 752.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ752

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










/-- Cell 0 at j = 752: u = 0 + 752*2 = 1504, B = 866386, arrivals 50/104. -/
theorem cell0_arrivals :
    iter 50 866386 = 1 ∧ iter 104 7797473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866386 ↔ P 7797473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 866386 = iter 103 7797473 := by
  decide +kernel
/-- Cell 1 at j = 752: u = 1 + 752*4 = 3009, B = 1733266, arrivals 97/143. -/
theorem cell1_arrivals :
    iter 97 1733266 = 1 ∧ iter 143 15599393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1733266 ↔ P 15599393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 1733266 = iter 142 15599393 := by
  decide +kernel
/-- Cell 2 at j = 752: u = 7 + 752*8 = 6023, B = 3469330, arrivals 125/71. -/
theorem cell2_arrivals :
    iter 125 3469330 = 1 ∧ iter 71 31223969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3469330 ↔ P 31223969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 3469330 = iter 124 31223969 := by
  decide +kernel
/-- Cell 3 at j = 752: u = 11 + 752*16 = 12043, B = 6936850, arrivals 88/72. -/
theorem cell3_arrivals :
    iter 88 6936850 = 1 ∧ iter 72 62431649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6936850 ↔ P 62431649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 87, value 2. -/
theorem cell3_meet : iter 87 6936850 = iter 87 62431649 := by
  decide +kernel
/-- Cell 4 at j = 752: u = 19 + 752*32 = 24083, B = 13871890, arrivals 127/122. -/
theorem cell4_arrivals :
    iter 127 13871890 = 1 ∧ iter 122 124847009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13871890 ↔ P 124847009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13871890 ≠ iter k 124847009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 752: u = 3 + 752*64 = 48131, B = 27723538, arrivals 109/109. -/
theorem cell5_arrivals :
    iter 109 27723538 = 1 ∧ iter 109 249511841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27723538 ↔ P 249511841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 67, value 3134. -/
theorem cell5_meet : iter 67 27723538 = iter 67 249511841 := by
  decide +kernel
/-- Cell 6 at j = 752: u = 99 + 752*128 = 96355, B = 55500562, arrivals 167/167. -/
theorem cell6_arrivals :
    iter 167 55500562 = 1 ∧ iter 167 499505057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55500562 ↔ P 499505057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 445511. -/
theorem cell6_meet : iter 45 55500562 = iter 45 499505057 := by
  decide +kernel
/-- Cell 7 at j = 752: u = 35 + 752*256 = 192547, B = 110907154, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 110907154 = 1 ∧ iter 111 998164385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110907154 ↔ P 998164385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11103239. -/
theorem cell7_meet : iter 16 110907154 = iter 16 998164385 := by
  decide +kernel
/-- Cell 8 at j = 752: u = 419 + 752*512 = 385443, B = 222015250, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 222015250 = 1 ∧ iter 169 1998137249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222015250 ↔ P 1998137249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 16669946. -/
theorem cell8_meet : iter 18 222015250 = iter 18 1998137249 := by
  decide +kernel
/-- Cell 9 at j = 752: u = 675 + 752*1024 = 770723, B = 443936530, arrivals 78/78. -/
theorem cell9_arrivals :
    iter 78 443936530 = 1 ∧ iter 78 3995428769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443936530 ↔ P 3995428769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 3515573. -/
theorem cell9_meet : iter 26 443936530 = iter 26 3995428769 := by
  decide +kernel
/-- Cell 10 at j = 752: u = 163 + 752*2048 = 1540259, B = 887189266, arrivals 95/263. -/
theorem cell10_arrivals :
    iter 95 887189266 = 1 ∧ iter 263 7984703393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887189266 ↔ P 7984703393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 262, value 2. -/
theorem cell10_meet : iter 262 887189266 = iter 262 7984703393 := by
  decide +kernel
/-- Cell 11 at j = 752: u = 1187 + 752*4096 = 3081379, B = 1774874386, arrivals 153/129. -/
theorem cell11_arrivals :
    iter 153 1774874386 = 1 ∧ iter 129 15973869473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1774874386 ↔ P 15973869473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 152, value 2. -/
theorem cell11_meet : iter 152 1774874386 = iter 152 15973869473 := by
  decide +kernel
/-- Cell 12 at j = 752: u = 7331 + 752*8192 = 6167715, B = 3552603922, arrivals 100/284. -/
theorem cell12_arrivals :
    iter 100 3552603922 = 1 ∧ iter 284 31973435297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3552603922 ↔ P 31973435297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 283, value 2. -/
theorem cell12_meet : iter 283 3552603922 = iter 283 31973435297 := by
  decide +kernel
/-- Cell 13 at j = 752: u = 3235 + 752*16384 = 12324003, B = 7098625810, arrivals 163/193. -/
theorem cell13_arrivals :
    iter 163 7098625810 = 1 ∧ iter 193 63887632289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7098625810 ↔ P 63887632289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 7098625810 = iter 192 63887632289 := by
  decide +kernel
/-- Cell 14 at j = 752: u = 11427 + 752*32768 = 24652963, B = 14200106770, arrivals 156/118. -/
theorem cell14_arrivals :
    iter 156 14200106770 = 1 ∧ iter 118 127800960929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14200106770 ↔ P 127800960929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 14200106770 = iter 155 127800960929 := by
  decide +kernel
/-- Cell 16 at j = 752: u = 27811 + 752*131072 = 98593955, B = 56790118162, arrivals 166/307. -/
theorem cell16_arrivals :
    iter 166 56790118162 = 1 ∧ iter 307 511111063457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56790118162 ↔ P 511111063457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 56790118162 ≠ iter k 511111063457 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 752: u = 224419 + 752*262144 = 197356707, B = 113677463314, arrivals 205/135. -/
theorem cell17_arrivals :
    iter 205 113677463314 = 1 ∧ iter 135 1023097169825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113677463314 ↔ P 1023097169825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 204, value 2. -/
theorem cell17_meet : iter 204 113677463314 = iter 204 1023097169825 := by
  decide +kernel
/-- Cell 18 at j = 752: u = 93347 + 752*524288 = 394357923, B = 227150163730, arrivals 160/152. -/
theorem cell18_arrivals :
    iter 160 227150163730 = 1 ∧ iter 152 2044351473569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227150163730 ↔ P 2044351473569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 2. -/
theorem cell18_meet : iter 159 227150163730 = iter 159 2044351473569 := by
  decide +kernel
/-- Cell 28 at j = 752: u = 409824419 + 752*452984832 = 341054418083, B = 196447344815890, arrivals 268/268. -/
theorem cell28_arrivals :
    iter 268 196447344815890 = 1 ∧ iter 268 1768026103343009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196447344815890 ↔ P 1768026103343009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 87606023240. -/
theorem cell28_meet : iter 46 196447344815890 = iter 46 1768026103343009 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 752: [4, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13871890 ≠ iter k 124847009 ∧
    iter k 56790118162 ≠ iter k 511111063457 :=
  ⟨cell4_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ752
