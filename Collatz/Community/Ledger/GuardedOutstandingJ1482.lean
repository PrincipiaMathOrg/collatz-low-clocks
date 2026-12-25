set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1482.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1482, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1482 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1482.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1482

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










/-- Cell 0 at j = 1482: u = 0 + 1482*2 = 2964, B = 1707346, arrivals 173/78. -/
theorem cell0_arrivals :
    iter 173 1707346 = 1 ∧ iter 78 15366113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1707346 ↔ P 15366113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1707346 ≠ iter k 15366113 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1482: u = 1 + 1482*4 = 5929, B = 3415186, arrivals 87/87. -/
theorem cell1_arrivals :
    iter 87 3415186 = 1 ∧ iter 87 30736673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3415186 ↔ P 30736673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 6419. -/
theorem cell1_meet : iter 36 3415186 = iter 36 30736673 := by
  decide +kernel
/-- Cell 2 at j = 1482: u = 7 + 1482*8 = 11863, B = 6833170, arrivals 126/107. -/
theorem cell2_arrivals :
    iter 126 6833170 = 1 ∧ iter 107 61498529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6833170 ↔ P 61498529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6833170 ≠ iter k 61498529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1482: u = 11 + 1482*16 = 23723, B = 13664530, arrivals 57/89. -/
theorem cell3_arrivals :
    iter 57 13664530 = 1 ∧ iter 89 122980769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13664530 ↔ P 122980769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 88, value 2. -/
theorem cell3_meet : iter 88 13664530 = iter 88 122980769 := by
  decide +kernel
/-- Cell 4 at j = 1482: u = 19 + 1482*32 = 47443, B = 27327250, arrivals 58/258. -/
theorem cell4_arrivals :
    iter 58 27327250 = 1 ∧ iter 258 245945249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27327250 ↔ P 245945249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 257, value 2. -/
theorem cell4_meet : iter 257 27327250 = iter 257 245945249 := by
  decide +kernel
/-- Cell 5 at j = 1482: u = 3 + 1482*64 = 94851, B = 54634258, arrivals 148/159. -/
theorem cell5_arrivals :
    iter 148 54634258 = 1 ∧ iter 159 491708321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54634258 ↔ P 491708321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 54634258 ≠ iter k 491708321 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1482: u = 99 + 1482*128 = 189795, B = 109322002, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 109322002 = 1 ∧ iter 141 983898017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109322002 ↔ P 983898017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 156188. -/
theorem cell6_meet : iter 57 109322002 = iter 57 983898017 := by
  decide +kernel
/-- Cell 7 at j = 1482: u = 35 + 1482*256 = 379427, B = 218550034, arrivals 150/85. -/
theorem cell7_arrivals :
    iter 150 218550034 = 1 ∧ iter 85 1966950305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218550034 ↔ P 1966950305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 218550034 ≠ iter k 1966950305 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1482: u = 419 + 1482*512 = 759203, B = 437301010, arrivals 97/94. -/
theorem cell8_arrivals :
    iter 97 437301010 = 1 ∧ iter 94 3935709089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437301010 ↔ P 3935709089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 437301010 ≠ iter k 3935709089 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1482: u = 675 + 1482*1024 = 1518243, B = 874508050, arrivals 98/263. -/
theorem cell9_arrivals :
    iter 98 874508050 = 1 ∧ iter 263 7870572449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874508050 ↔ P 7870572449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 874508050 ≠ iter k 7870572449 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1482: u = 163 + 1482*2048 = 3035299, B = 1748332306, arrivals 229/164. -/
theorem cell10_arrivals :
    iter 229 1748332306 = 1 ∧ iter 164 15734990753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1748332306 ↔ P 15734990753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1748332306 ≠ iter k 15734990753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1482: u = 1187 + 1482*4096 = 6071459, B = 3497160466, arrivals 173/184. -/
theorem cell11_arrivals :
    iter 173 3497160466 = 1 ∧ iter 184 31474444193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3497160466 ↔ P 31474444193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3497160466 ≠ iter k 31474444193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1482: u = 7331 + 1482*8192 = 12147875, B = 6997176082, arrivals 98/166. -/
theorem cell12_arrivals :
    iter 98 6997176082 = 1 ∧ iter 166 62974584737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6997176082 ↔ P 62974584737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 6997176082 = iter 165 62974584737 := by
  decide +kernel
/-- Cell 13 at j = 1482: u = 3235 + 1482*16384 = 24284323, B = 13987770130, arrivals 99/156. -/
theorem cell13_arrivals :
    iter 99 13987770130 = 1 ∧ iter 156 125889931169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13987770130 ↔ P 125889931169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13987770130 ≠ iter k 125889931169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1482: u = 11427 + 1482*32768 = 48573603, B = 27978395410, arrivals 138/138. -/
theorem cell14_arrivals :
    iter 138 27978395410 = 1 ∧ iter 138 251805558689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27978395410 ↔ P 251805558689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 66544067. -/
theorem cell14_meet : iter 42 27978395410 = iter 42 251805558689 := by
  decide +kernel
/-- Cell 16 at j = 1482: u = 27811 + 1482*131072 = 194276515, B = 111903272722, arrivals 170/170. -/
theorem cell16_arrivals :
    iter 170 111903272722 = 1 ∧ iter 170 1007129454497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111903272722 ↔ P 1007129454497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 4440872. -/
theorem cell16_meet : iter 59 111903272722 = iter 59 1007129454497 := by
  decide +kernel
/-- Cell 17 at j = 1482: u = 224419 + 1482*262144 = 388721827, B = 223903772434, arrivals 122/187. -/
theorem cell17_arrivals :
    iter 122 223903772434 = 1 ∧ iter 187 2015133951905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223903772434 ↔ P 2015133951905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 223903772434 ≠ iter k 2015133951905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1482: u = 93347 + 1482*524288 = 777088163, B = 447602781970, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 447602781970 = 1 ∧ iter 172 4028425037729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447602781970 ↔ P 4028425037729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 65864. -/
theorem cell18_meet : iter 75 447602781970 = iter 75 4028425037729 := by
  decide +kernel
/-- Cell 28 at j = 1482: u = 409824419 + 1482*452984832 = 671733345443, B = 386918406975250, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 386918406975250 = 1 ∧ iter 215 3482265662777249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386918406975250 ↔ P 3482265662777249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 168, value 37145. -/
theorem cell28_meet : iter 168 386918406975250 = iter 168 3482265662777249 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1482: [0, 2, 5, 7, 8, 9, 10, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1707346 ≠ iter k 15366113 ∧
    iter k 6833170 ≠ iter k 61498529 ∧
    iter k 54634258 ≠ iter k 491708321 ∧
    iter k 218550034 ≠ iter k 1966950305 ∧
    iter k 437301010 ≠ iter k 3935709089 ∧
    iter k 874508050 ≠ iter k 7870572449 ∧
    iter k 1748332306 ≠ iter k 15734990753 ∧
    iter k 3497160466 ≠ iter k 31474444193 ∧
    iter k 13987770130 ≠ iter k 125889931169 ∧
    iter k 223903772434 ≠ iter k 2015133951905 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1482
