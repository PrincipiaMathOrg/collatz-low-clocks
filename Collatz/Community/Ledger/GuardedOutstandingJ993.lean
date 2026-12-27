set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 993.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 993, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 993 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 993.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ993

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










/-- Cell 0 at j = 993: u = 0 + 993*2 = 1986, B = 1144018, arrivals 55/125. -/
theorem cell0_arrivals :
    iter 55 1144018 = 1 ∧ iter 125 10296161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1144018 ↔ P 10296161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 1144018 = iter 124 10296161 := by
  decide +kernel
/-- Cell 1 at j = 993: u = 1 + 993*4 = 3973, B = 2288530, arrivals 88/80. -/
theorem cell1_arrivals :
    iter 88 2288530 = 1 ∧ iter 80 20596769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2288530 ↔ P 20596769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 2288530 = iter 87 20596769 := by
  decide +kernel
/-- Cell 2 at j = 993: u = 7 + 993*8 = 7951, B = 4579858, arrivals 108/146. -/
theorem cell2_arrivals :
    iter 108 4579858 = 1 ∧ iter 146 41218721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4579858 ↔ P 41218721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 4579858 = iter 145 41218721 := by
  decide +kernel
/-- Cell 3 at j = 993: u = 11 + 993*16 = 15899, B = 9157906, arrivals 155/158. -/
theorem cell3_arrivals :
    iter 155 9157906 = 1 ∧ iter 158 82421153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9157906 ↔ P 82421153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9157906 ≠ iter k 82421153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 993: u = 19 + 993*32 = 31795, B = 18314002, arrivals 148/129. -/
theorem cell4_arrivals :
    iter 148 18314002 = 1 ∧ iter 129 164826017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18314002 ↔ P 164826017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18314002 ≠ iter k 164826017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 993: u = 3 + 993*64 = 63555, B = 36607762, arrivals 130/187. -/
theorem cell5_arrivals :
    iter 130 36607762 = 1 ∧ iter 187 329469857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36607762 ↔ P 329469857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 36607762 ≠ iter k 329469857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 993: u = 99 + 993*128 = 127203, B = 73269010, arrivals 93/169. -/
theorem cell6_arrivals :
    iter 93 73269010 = 1 ∧ iter 169 659421089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73269010 ↔ P 659421089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 73269010 = iter 168 659421089 := by
  decide +kernel
/-- Cell 7 at j = 993: u = 35 + 993*256 = 254243, B = 146444050, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 146444050 = 1 ∧ iter 132 1317996449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146444050 ↔ P 1317996449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 21991412. -/
theorem cell7_meet : iter 17 146444050 = iter 17 1317996449 := by
  decide +kernel
/-- Cell 8 at j = 993: u = 419 + 993*512 = 508835, B = 293089042, arrivals 171/114. -/
theorem cell8_arrivals :
    iter 171 293089042 = 1 ∧ iter 114 2637801377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293089042 ↔ P 2637801377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 293089042 ≠ iter k 2637801377 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 993: u = 675 + 993*1024 = 1017507, B = 586084114, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 586084114 = 1 ∧ iter 145 5274757025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586084114 ↔ P 5274757025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 37130015. -/
theorem cell9_meet : iter 23 586084114 = iter 23 5274757025 := by
  decide +kernel
/-- Cell 10 at j = 993: u = 163 + 993*2048 = 2033827, B = 1171484434, arrivals 146/146. -/
theorem cell10_arrivals :
    iter 146 1171484434 = 1 ∧ iter 146 10543359905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171484434 ↔ P 10543359905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 54, value 495902. -/
theorem cell10_meet : iter 54 1171484434 = iter 54 10543359905 := by
  decide +kernel
/-- Cell 11 at j = 993: u = 1187 + 993*4096 = 4068515, B = 2343464722, arrivals 150/136. -/
theorem cell11_arrivals :
    iter 150 2343464722 = 1 ∧ iter 136 21091182497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2343464722 ↔ P 21091182497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 2343464722 = iter 149 21091182497 := by
  decide +kernel
/-- Cell 12 at j = 993: u = 7331 + 993*8192 = 8141987, B = 4689784594, arrivals 137/240. -/
theorem cell12_arrivals :
    iter 137 4689784594 = 1 ∧ iter 240 42208061345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4689784594 ↔ P 42208061345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4689784594 ≠ iter k 42208061345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 993: u = 3235 + 993*16384 = 16272547, B = 9372987154, arrivals 168/138. -/
theorem cell13_arrivals :
    iter 168 9372987154 = 1 ∧ iter 138 84356884385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9372987154 ↔ P 84356884385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 9372987154 = iter 167 84356884385 := by
  decide +kernel
/-- Cell 14 at j = 993: u = 11427 + 993*32768 = 32550051, B = 18748829458, arrivals 139/101. -/
theorem cell14_arrivals :
    iter 139 18748829458 = 1 ∧ iter 101 168739465121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18748829458 ↔ P 168739465121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 138, value 2. -/
theorem cell14_meet : iter 138 18748829458 = iter 138 168739465121 := by
  decide +kernel
/-- Cell 16 at j = 993: u = 27811 + 993*131072 = 130182307, B = 74985008914, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 74985008914 = 1 ∧ iter 141 674865080225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74985008914 ↔ P 674865080225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 41752469. -/
theorem cell16_meet : iter 33 74985008914 = iter 33 674865080225 := by
  decide +kernel
/-- Cell 17 at j = 993: u = 224419 + 993*262144 = 260533411, B = 150067244818, arrivals 169/169. -/
theorem cell17_arrivals :
    iter 169 150067244818 = 1 ∧ iter 169 1350605203361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150067244818 ↔ P 1350605203361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 47643248. -/
theorem cell17_meet : iter 56 150067244818 = iter 56 1350605203361 := by
  decide +kernel
/-- Cell 18 at j = 993: u = 93347 + 993*524288 = 520711331, B = 299929726738, arrivals 105/143. -/
theorem cell18_arrivals :
    iter 105 299929726738 = 1 ∧ iter 143 2699367540641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299929726738 ↔ P 2699367540641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 142, value 2. -/
theorem cell18_meet : iter 142 299929726738 = iter 142 2699367540641 := by
  decide +kernel
/-- Cell 28 at j = 993: u = 409824419 + 993*452984832 = 450223762595, B = 259328887254802, arrivals 251/316. -/
theorem cell28_arrivals :
    iter 251 259328887254802 = 1 ∧ iter 316 2333959985293217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259328887254802 ↔ P 2333959985293217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 259328887254802 ≠ iter k 2333959985293217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 993: [3, 4, 5, 8, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9157906 ≠ iter k 82421153 ∧
    iter k 18314002 ≠ iter k 164826017 ∧
    iter k 36607762 ≠ iter k 329469857 ∧
    iter k 293089042 ≠ iter k 2637801377 ∧
    iter k 4689784594 ≠ iter k 42208061345 ∧
    iter k 259328887254802 ≠ iter k 2333959985293217 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ993
