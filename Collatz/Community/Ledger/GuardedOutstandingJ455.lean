set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 455.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 455, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 455 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 455.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ455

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










/-- Cell 0 at j = 455: u = 0 + 455*2 = 910, B = 524242, arrivals 89/127. -/
theorem cell0_arrivals :
    iter 89 524242 = 1 ∧ iter 127 4718177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524242 ↔ P 4718177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 524242 = iter 126 4718177 := by
  decide +kernel
/-- Cell 1 at j = 455: u = 1 + 455*4 = 1821, B = 1048978, arrivals 44/109. -/
theorem cell1_arrivals :
    iter 44 1048978 = 1 ∧ iter 109 9440801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048978 ↔ P 9440801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1048978 ≠ iter k 9440801 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 455: u = 7 + 455*8 = 3647, B = 2100754, arrivals 91/64. -/
theorem cell2_arrivals :
    iter 91 2100754 = 1 ∧ iter 64 18906785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2100754 ↔ P 18906785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2100754 ≠ iter k 18906785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 455: u = 11 + 455*16 = 7291, B = 4199698, arrivals 149/122. -/
theorem cell3_arrivals :
    iter 149 4199698 = 1 ∧ iter 122 37797281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4199698 ↔ P 37797281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4199698 ≠ iter k 37797281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 455: u = 19 + 455*32 = 14579, B = 8397586, arrivals 74/177. -/
theorem cell4_arrivals :
    iter 74 8397586 = 1 ∧ iter 177 75578273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8397586 ↔ P 75578273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8397586 ≠ iter k 75578273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 455: u = 3 + 455*64 = 29123, B = 16774930, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 16774930 = 1 ∧ iter 151 150974369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16774930 ↔ P 150974369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 2125475. -/
theorem cell5_meet : iter 22 16774930 = iter 22 150974369 := by
  decide +kernel
/-- Cell 6 at j = 455: u = 99 + 455*128 = 58339, B = 33603346, arrivals 171/90. -/
theorem cell6_arrivals :
    iter 171 33603346 = 1 ∧ iter 90 302430113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33603346 ↔ P 302430113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 33603346 ≠ iter k 302430113 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 455: u = 35 + 455*256 = 116515, B = 67112722, arrivals 191/96. -/
theorem cell7_arrivals :
    iter 191 67112722 = 1 ∧ iter 96 604014497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67112722 ↔ P 604014497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 67112722 ≠ iter k 604014497 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 455: u = 419 + 455*512 = 233379, B = 134426386, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 134426386 = 1 ∧ iter 162 1209837473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134426386 ↔ P 1209837473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 51, value 1874. -/
theorem cell8_meet : iter 51 134426386 = iter 51 1209837473 := by
  decide +kernel
/-- Cell 9 at j = 455: u = 675 + 455*1024 = 466595, B = 268758802, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 268758802 = 1 ∧ iter 136 2418829217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268758802 ↔ P 2418829217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 809012. -/
theorem cell9_meet : iter 48 268758802 = iter 48 2418829217 := by
  decide +kernel
/-- Cell 10 at j = 455: u = 163 + 455*2048 = 932003, B = 536833810, arrivals 118/183. -/
theorem cell10_arrivals :
    iter 118 536833810 = 1 ∧ iter 183 4831504289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536833810 ↔ P 4831504289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 536833810 ≠ iter k 4831504289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 455: u = 1187 + 455*4096 = 1864867, B = 1074163474, arrivals 179/184. -/
theorem cell11_arrivals :
    iter 179 1074163474 = 1 ∧ iter 184 9667471265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074163474 ↔ P 9667471265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1074163474 ≠ iter k 9667471265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 455: u = 7331 + 455*8192 = 3734691, B = 2151182098, arrivals 101/177. -/
theorem cell12_arrivals :
    iter 101 2151182098 = 1 ∧ iter 177 19360638881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2151182098 ↔ P 19360638881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 2151182098 = iter 176 19360638881 := by
  decide +kernel
/-- Cell 13 at j = 455: u = 3235 + 455*16384 = 7457955, B = 4295782162, arrivals 186/83. -/
theorem cell13_arrivals :
    iter 186 4295782162 = 1 ∧ iter 83 38662039457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4295782162 ↔ P 38662039457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4295782162 ≠ iter k 38662039457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 455: u = 11427 + 455*32768 = 14920867, B = 8594419474, arrivals 168/160. -/
theorem cell14_arrivals :
    iter 168 8594419474 = 1 ∧ iter 160 77349775265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8594419474 ↔ P 77349775265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 8594419474 = iter 167 77349775265 := by
  decide +kernel
/-- Cell 16 at j = 455: u = 27811 + 455*131072 = 59665571, B = 34367368978, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 34367368978 = 1 ∧ iter 189 309306320801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34367368978 ↔ P 309306320801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 5747321. -/
theorem cell16_meet : iter 49 34367368978 = iter 49 309306320801 := by
  decide +kernel
/-- Cell 17 at j = 455: u = 224419 + 455*262144 = 119499939, B = 68831964946, arrivals 125/171. -/
theorem cell17_arrivals :
    iter 125 68831964946 = 1 ∧ iter 171 619487684513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68831964946 ↔ P 619487684513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 68831964946 = iter 170 619487684513 := by
  decide +kernel
/-- Cell 18 at j = 455: u = 93347 + 455*524288 = 238644387, B = 137459166994, arrivals 107/107. -/
theorem cell18_arrivals :
    iter 107 137459166994 = 1 ∧ iter 107 1237132502945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137459166994 ↔ P 1237132502945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 38. -/
theorem cell18_meet : iter 92 137459166994 = iter 92 1237132502945 := by
  decide +kernel
/-- Cell 28 at j = 455: u = 409824419 + 455*452984832 = 206517922979, B = 118954323635986, arrivals 215/299. -/
theorem cell28_arrivals :
    iter 215 118954323635986 = 1 ∧ iter 299 1070588912723873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118954323635986 ↔ P 1070588912723873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 298, value 2. -/
theorem cell28_meet : iter 298 118954323635986 = iter 298 1070588912723873 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 455: [1, 2, 3, 4, 6, 7, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1048978 ≠ iter k 9440801 ∧
    iter k 2100754 ≠ iter k 18906785 ∧
    iter k 4199698 ≠ iter k 37797281 ∧
    iter k 8397586 ≠ iter k 75578273 ∧
    iter k 33603346 ≠ iter k 302430113 ∧
    iter k 67112722 ≠ iter k 604014497 ∧
    iter k 536833810 ≠ iter k 4831504289 ∧
    iter k 1074163474 ≠ iter k 9667471265 ∧
    iter k 4295782162 ≠ iter k 38662039457 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ455
