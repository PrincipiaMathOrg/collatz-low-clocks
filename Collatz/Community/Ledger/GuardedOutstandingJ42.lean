set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 42.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 42, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 42 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 42.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ42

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










/-- Cell 0 at j = 42: u = 0 + 42*2 = 84, B = 48466, arrivals 68/103. -/
theorem cell0_arrivals :
    iter 68 48466 = 1 ∧ iter 103 436193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48466 ↔ P 436193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 48466 ≠ iter k 436193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 42: u = 1 + 42*4 = 169, B = 97426, arrivals 58/99. -/
theorem cell1_arrivals :
    iter 58 97426 = 1 ∧ iter 99 876833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97426 ↔ P 876833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 97426 ≠ iter k 876833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 42: u = 7 + 42*8 = 343, B = 197650, arrivals 97/70. -/
theorem cell2_arrivals :
    iter 97 197650 = 1 ∧ iter 70 1778849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197650 ↔ P 1778849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 197650 ≠ iter k 1778849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 42: u = 11 + 42*16 = 683, B = 393490, arrivals 52/68. -/
theorem cell3_arrivals :
    iter 52 393490 = 1 ∧ iter 68 3541409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393490 ↔ P 3541409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 67, value 2. -/
theorem cell3_meet : iter 67 393490 = iter 67 3541409 := by
  decide +kernel
/-- Cell 4 at j = 42: u = 19 + 42*32 = 1363, B = 785170, arrivals 107/191. -/
theorem cell4_arrivals :
    iter 107 785170 = 1 ∧ iter 191 7066529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785170 ↔ P 7066529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 785170 = iter 190 7066529 := by
  decide +kernel
/-- Cell 5 at j = 42: u = 3 + 42*64 = 2691, B = 1550098, arrivals 146/108. -/
theorem cell5_arrivals :
    iter 146 1550098 = 1 ∧ iter 108 13950881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1550098 ↔ P 13950881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 1550098 = iter 145 13950881 := by
  decide +kernel
/-- Cell 6 at j = 42: u = 99 + 42*128 = 5475, B = 3153682, arrivals 63/63. -/
theorem cell6_arrivals :
    iter 63 3153682 = 1 ∧ iter 63 28383137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3153682 ↔ P 28383137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 266393. -/
theorem cell6_meet : iter 21 3153682 = iter 21 28383137 := by
  decide +kernel
/-- Cell 7 at j = 42: u = 35 + 42*256 = 10787, B = 6213394, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 6213394 = 1 ∧ iter 129 55920545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6213394 ↔ P 55920545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 49205. -/
theorem cell7_meet : iter 26 6213394 = iter 26 55920545 := by
  decide +kernel
/-- Cell 8 at j = 42: u = 419 + 42*512 = 21923, B = 12627730, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 12627730 = 1 ∧ iter 87 113649569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12627730 ↔ P 113649569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 3200006. -/
theorem cell8_meet : iter 21 12627730 = iter 21 113649569 := by
  decide +kernel
/-- Cell 9 at j = 42: u = 675 + 42*1024 = 43683, B = 25161490, arrivals 131/123. -/
theorem cell9_arrivals :
    iter 131 25161490 = 1 ∧ iter 123 226453409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25161490 ↔ P 226453409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 25161490 = iter 130 226453409 := by
  decide +kernel
/-- Cell 10 at j = 42: u = 163 + 42*2048 = 86179, B = 49639186, arrivals 75/140. -/
theorem cell10_arrivals :
    iter 75 49639186 = 1 ∧ iter 140 446752673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49639186 ↔ P 446752673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 49639186 ≠ iter k 446752673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 42: u = 1187 + 42*4096 = 173219, B = 99774226, arrivals 109/293. -/
theorem cell11_arrivals :
    iter 109 99774226 = 1 ∧ iter 293 897968033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99774226 ↔ P 897968033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 292, value 2. -/
theorem cell11_meet : iter 292 99774226 = iter 292 897968033 := by
  decide +kernel
/-- Cell 12 at j = 42: u = 7331 + 42*8192 = 351395, B = 202403602, arrivals 145/207. -/
theorem cell12_arrivals :
    iter 145 202403602 = 1 ∧ iter 207 1821632417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202403602 ↔ P 1821632417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 202403602 = iter 206 1821632417 := by
  decide +kernel
/-- Cell 13 at j = 42: u = 3235 + 42*16384 = 691363, B = 398225170, arrivals 127/111. -/
theorem cell13_arrivals :
    iter 127 398225170 = 1 ∧ iter 111 3584026529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398225170 ↔ P 3584026529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 2. -/
theorem cell13_meet : iter 126 398225170 = iter 126 3584026529 := by
  decide +kernel
/-- Cell 14 at j = 42: u = 11427 + 42*32768 = 1387683, B = 799305490, arrivals 201/136. -/
theorem cell14_arrivals :
    iter 201 799305490 = 1 ∧ iter 136 7193749409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799305490 ↔ P 7193749409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 799305490 ≠ iter k 7193749409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 42: u = 27811 + 42*131072 = 5532835, B = 3186913042, arrivals 100/100. -/
theorem cell16_arrivals :
    iter 100 3186913042 = 1 ∧ iter 100 28682217377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3186913042 ↔ P 28682217377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 66620. -/
theorem cell16_meet : iter 52 3186913042 = iter 52 28682217377 := by
  decide +kernel
/-- Cell 17 at j = 42: u = 224419 + 42*262144 = 11234467, B = 6471053074, arrivals 185/180. -/
theorem cell17_arrivals :
    iter 185 6471053074 = 1 ∧ iter 180 58239477665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6471053074 ↔ P 58239477665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 6471053074 ≠ iter k 58239477665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 42: u = 93347 + 42*524288 = 22113443, B = 12737343250, arrivals 94/224. -/
theorem cell18_arrivals :
    iter 94 12737343250 = 1 ∧ iter 224 114636089249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12737343250 ↔ P 114636089249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 12737343250 = iter 223 114636089249 := by
  decide +kernel
/-- Cell 28 at j = 42: u = 409824419 + 42*452984832 = 19435187363, B = 11194667921170, arrivals 275/275. -/
theorem cell28_arrivals :
    iter 275 11194667921170 = 1 ∧ iter 275 100752011290529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11194667921170 ↔ P 100752011290529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 106, value 891533. -/
theorem cell28_meet : iter 106 11194667921170 = iter 106 100752011290529 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 42: [0, 1, 2, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 48466 ≠ iter k 436193 ∧
    iter k 97426 ≠ iter k 876833 ∧
    iter k 197650 ≠ iter k 1778849 ∧
    iter k 49639186 ≠ iter k 446752673 ∧
    iter k 799305490 ≠ iter k 7193749409 ∧
    iter k 6471053074 ≠ iter k 58239477665 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ42
