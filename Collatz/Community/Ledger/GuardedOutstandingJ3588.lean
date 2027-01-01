set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3588.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3588, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3588 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3588.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3588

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










/-- Cell 0 at j = 3588: u = 0 + 3588*2 = 7176, B = 4133458, arrivals 149/149. -/
theorem cell0_arrivals :
    iter 149 4133458 = 1 ∧ iter 149 37201121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4133458 ↔ P 37201121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 63, value 2492. -/
theorem cell0_meet : iter 63 4133458 = iter 63 37201121 := by
  decide +kernel
/-- Cell 1 at j = 3588: u = 1 + 3588*4 = 14353, B = 8267410, arrivals 77/139. -/
theorem cell1_arrivals :
    iter 77 8267410 = 1 ∧ iter 139 74406689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8267410 ↔ P 74406689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8267410 = iter 138 74406689 := by
  decide +kernel
/-- Cell 2 at j = 3588: u = 7 + 3588*8 = 28711, B = 16537618, arrivals 224/140. -/
theorem cell2_arrivals :
    iter 224 16537618 = 1 ∧ iter 140 148838561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16537618 ↔ P 148838561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 223, value 2. -/
theorem cell2_meet : iter 223 16537618 = iter 223 148838561 := by
  decide +kernel
/-- Cell 3 at j = 3588: u = 11 + 3588*16 = 57419, B = 33073426, arrivals 141/141. -/
theorem cell3_arrivals :
    iter 141 33073426 = 1 ∧ iter 141 297660833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33073426 ↔ P 297660833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 4536056. -/
theorem cell3_meet : iter 52 33073426 = iter 52 297660833 := by
  decide +kernel
/-- Cell 4 at j = 3588: u = 19 + 3588*32 = 114835, B = 66145042, arrivals 80/77. -/
theorem cell4_arrivals :
    iter 80 66145042 = 1 ∧ iter 77 595305377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66145042 ↔ P 595305377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66145042 ≠ iter k 595305377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3588: u = 3 + 3588*64 = 229635, B = 132269842, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 132269842 = 1 ∧ iter 116 1190428577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132269842 ↔ P 1190428577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 241606496. -/
theorem cell5_meet : iter 34 132269842 = iter 34 1190428577 := by
  decide +kernel
/-- Cell 6 at j = 3588: u = 99 + 3588*128 = 459363, B = 264593170, arrivals 117/82. -/
theorem cell6_arrivals :
    iter 117 264593170 = 1 ∧ iter 82 2381338529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264593170 ↔ P 2381338529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 264593170 ≠ iter k 2381338529 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3588: u = 35 + 3588*256 = 918563, B = 529092370, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 529092370 = 1 ∧ iter 156 4761831329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529092370 ↔ P 4761831329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52968980. -/
theorem cell7_meet : iter 16 529092370 = iter 16 4761831329 := by
  decide +kernel
/-- Cell 8 at j = 3588: u = 419 + 3588*512 = 1837475, B = 1058385682, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 1058385682 = 1 ∧ iter 149 9525471137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058385682 ↔ P 9525471137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 72, value 100919. -/
theorem cell8_meet : iter 72 1058385682 = iter 72 9525471137 := by
  decide +kernel
/-- Cell 9 at j = 3588: u = 675 + 3588*1024 = 3674787, B = 2116677394, arrivals 85/120. -/
theorem cell9_arrivals :
    iter 85 2116677394 = 1 ∧ iter 120 19050096545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2116677394 ↔ P 19050096545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2116677394 ≠ iter k 19050096545 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3588: u = 163 + 3588*2048 = 7348387, B = 4232670994, arrivals 121/159. -/
theorem cell10_arrivals :
    iter 121 4232670994 = 1 ∧ iter 159 38094038945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4232670994 ↔ P 38094038945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4232670994 = iter 158 38094038945 := by
  decide +kernel
/-- Cell 11 at j = 3588: u = 1187 + 3588*4096 = 14697635, B = 8465837842, arrivals 149/84. -/
theorem cell11_arrivals :
    iter 149 8465837842 = 1 ∧ iter 84 76192540577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8465837842 ↔ P 76192540577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8465837842 ≠ iter k 76192540577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3588: u = 7331 + 3588*8192 = 29400227, B = 16934530834, arrivals 88/88. -/
theorem cell12_arrivals :
    iter 88 16934530834 = 1 ∧ iter 88 152410777505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16934530834 ↔ P 152410777505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 7877. -/
theorem cell12_meet : iter 67 16934530834 = iter 67 152410777505 := by
  decide +kernel
/-- Cell 13 at j = 3588: u = 3235 + 3588*16384 = 58789027, B = 33862479634, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 33862479634 = 1 ∧ iter 124 304762316705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33862479634 ↔ P 304762316705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 358760. -/
theorem cell13_meet : iter 72 33862479634 = iter 72 304762316705 := by
  decide +kernel
/-- Cell 14 at j = 3588: u = 11427 + 3588*32768 = 117583011, B = 67727814418, arrivals 266/266. -/
theorem cell14_arrivals :
    iter 266 67727814418 = 1 ∧ iter 266 609550329761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67727814418 ↔ P 609550329761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 100, value 9320447. -/
theorem cell14_meet : iter 100 67727814418 = iter 100 609550329761 := by
  decide +kernel
/-- Cell 16 at j = 3588: u = 27811 + 3588*131072 = 470314147, B = 270900948754, arrivals 295/127. -/
theorem cell16_arrivals :
    iter 295 270900948754 = 1 ∧ iter 127 2438108538785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270900948754 ↔ P 2438108538785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 294, value 2. -/
theorem cell16_meet : iter 294 270900948754 = iter 294 2438108538785 := by
  decide +kernel
/-- Cell 17 at j = 3588: u = 224419 + 3588*262144 = 940797091, B = 541899124498, arrivals 269/204. -/
theorem cell17_arrivals :
    iter 269 541899124498 = 1 ∧ iter 204 4877092120481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541899124498 ↔ P 4877092120481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 541899124498 ≠ iter k 4877092120481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3588: u = 93347 + 3588*524288 = 1881238691, B = 1083593486098, arrivals 232/270. -/
theorem cell18_arrivals :
    iter 232 1083593486098 = 1 ∧ iter 270 9752341374881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083593486098 ↔ P 9752341374881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 269, value 2. -/
theorem cell18_meet : iter 269 1083593486098 = iter 269 9752341374881 := by
  decide +kernel
/-- Cell 28 at j = 3588: u = 409824419 + 3588*452984832 = 1625719401635, B = 936414375341842, arrivals 164/245. -/
theorem cell28_arrivals :
    iter 164 936414375341842 = 1 ∧ iter 245 8427729378076577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936414375341842 ↔ P 8427729378076577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 936414375341842 ≠ iter k 8427729378076577 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3588: [4, 6, 9, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 66145042 ≠ iter k 595305377 ∧
    iter k 264593170 ≠ iter k 2381338529 ∧
    iter k 2116677394 ≠ iter k 19050096545 ∧
    iter k 8465837842 ≠ iter k 76192540577 ∧
    iter k 541899124498 ≠ iter k 4877092120481 ∧
    iter k 936414375341842 ≠ iter k 8427729378076577 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3588
