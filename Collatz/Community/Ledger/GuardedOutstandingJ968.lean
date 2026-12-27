set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 968.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 968, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 968 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 968.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ968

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










/-- Cell 0 at j = 968: u = 0 + 968*2 = 1936, B = 1115218, arrivals 106/136. -/
theorem cell0_arrivals :
    iter 106 1115218 = 1 ∧ iter 136 10036961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115218 ↔ P 10036961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 1115218 = iter 135 10036961 := by
  decide +kernel
/-- Cell 1 at j = 968: u = 1 + 968*4 = 3873, B = 2230930, arrivals 80/80. -/
theorem cell1_arrivals :
    iter 80 2230930 = 1 ∧ iter 80 20078369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2230930 ↔ P 20078369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 38. -/
theorem cell1_meet : iter 65 2230930 = iter 65 20078369 := by
  decide +kernel
/-- Cell 2 at j = 968: u = 7 + 968*8 = 7751, B = 4464658, arrivals 203/203. -/
theorem cell2_arrivals :
    iter 203 4464658 = 1 ∧ iter 203 40181921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4464658 ↔ P 40181921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 67, value 40871. -/
theorem cell2_meet : iter 67 4464658 = iter 67 40181921 := by
  decide +kernel
/-- Cell 3 at j = 968: u = 11 + 968*16 = 15499, B = 8927506, arrivals 112/166. -/
theorem cell3_arrivals :
    iter 112 8927506 = 1 ∧ iter 166 80347553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8927506 ↔ P 80347553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 8927506 = iter 165 80347553 := by
  decide +kernel
/-- Cell 4 at j = 968: u = 19 + 968*32 = 30995, B = 17853202, arrivals 94/129. -/
theorem cell4_arrivals :
    iter 94 17853202 = 1 ∧ iter 129 160678817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17853202 ↔ P 160678817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17853202 ≠ iter k 160678817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 968: u = 3 + 968*64 = 61955, B = 35686162, arrivals 187/111. -/
theorem cell5_arrivals :
    iter 187 35686162 = 1 ∧ iter 111 321175457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35686162 ↔ P 321175457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 35686162 = iter 186 321175457 := by
  decide +kernel
/-- Cell 6 at j = 968: u = 99 + 968*128 = 124003, B = 71425810, arrivals 207/207. -/
theorem cell6_arrivals :
    iter 207 71425810 = 1 ∧ iter 207 642832289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71425810 ↔ P 642832289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 7635971. -/
theorem cell6_meet : iter 27 71425810 = iter 27 642832289 := by
  decide +kernel
/-- Cell 7 at j = 968: u = 35 + 968*256 = 247843, B = 142757650, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 142757650 = 1 ∧ iter 116 1284818849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142757650 ↔ P 1284818849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14291885. -/
theorem cell7_meet : iter 16 142757650 = iter 16 1284818849 := by
  decide +kernel
/-- Cell 8 at j = 968: u = 419 + 968*512 = 496035, B = 285716242, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 285716242 = 1 ∧ iter 114 2571446177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285716242 ↔ P 2571446177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 21452915. -/
theorem cell8_meet : iter 18 285716242 = iter 18 2571446177 := by
  decide +kernel
/-- Cell 9 at j = 968: u = 675 + 968*1024 = 991907, B = 571338514, arrivals 72/88. -/
theorem cell9_arrivals :
    iter 72 571338514 = 1 ∧ iter 88 5142046625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571338514 ↔ P 5142046625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 87, value 2. -/
theorem cell9_meet : iter 87 571338514 = iter 87 5142046625 := by
  decide +kernel
/-- Cell 10 at j = 968: u = 163 + 968*2048 = 1982627, B = 1141993234, arrivals 116/154. -/
theorem cell10_arrivals :
    iter 116 1141993234 = 1 ∧ iter 154 10277939105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141993234 ↔ P 10277939105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 1141993234 = iter 153 10277939105 := by
  decide +kernel
/-- Cell 11 at j = 968: u = 1187 + 968*4096 = 3966115, B = 2284482322, arrivals 120/117. -/
theorem cell11_arrivals :
    iter 120 2284482322 = 1 ∧ iter 117 20560340897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2284482322 ↔ P 20560340897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2284482322 ≠ iter k 20560340897 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 968: u = 7331 + 968*8192 = 7937187, B = 4571819794, arrivals 129/213. -/
theorem cell12_arrivals :
    iter 129 4571819794 = 1 ∧ iter 213 41146378145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4571819794 ↔ P 41146378145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 4571819794 = iter 212 41146378145 := by
  decide +kernel
/-- Cell 13 at j = 968: u = 3235 + 968*16384 = 15862947, B = 9137057554, arrivals 122/179. -/
theorem cell13_arrivals :
    iter 122 9137057554 = 1 ∧ iter 179 82233517985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9137057554 ↔ P 82233517985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9137057554 ≠ iter k 82233517985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 968: u = 11427 + 968*32768 = 31730851, B = 18276970258, arrivals 177/93. -/
theorem cell14_arrivals :
    iter 177 18276970258 = 1 ∧ iter 93 164492732321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18276970258 ↔ P 164492732321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 18276970258 = iter 176 164492732321 := by
  decide +kernel
/-- Cell 16 at j = 968: u = 27811 + 968*131072 = 126905507, B = 73097572114, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 73097572114 = 1 ∧ iter 141 657878149025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73097572114 ↔ P 657878149025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 117, value 692. -/
theorem cell16_meet : iter 117 73097572114 = iter 117 657878149025 := by
  decide +kernel
/-- Cell 17 at j = 968: u = 224419 + 968*262144 = 253979811, B = 146292371218, arrivals 207/218. -/
theorem cell17_arrivals :
    iter 207 146292371218 = 1 ∧ iter 218 1316631340961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146292371218 ↔ P 1316631340961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 146292371218 ≠ iter k 1316631340961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 968: u = 93347 + 968*524288 = 507604131, B = 292379979538, arrivals 127/146. -/
theorem cell18_arrivals :
    iter 127 292379979538 = 1 ∧ iter 146 2631419815841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292379979538 ↔ P 2631419815841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 292379979538 ≠ iter k 2631419815841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 968: u = 409824419 + 968*452984832 = 438899141795, B = 252805905674002, arrivals 300/300. -/
theorem cell28_arrivals :
    iter 300 252805905674002 = 1 ∧ iter 300 2275253151066017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252805905674002 ↔ P 2275253151066017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 79180356179. -/
theorem cell28_meet : iter 37 252805905674002 = iter 37 2275253151066017 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 968: [4, 11, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17853202 ≠ iter k 160678817 ∧
    iter k 2284482322 ≠ iter k 20560340897 ∧
    iter k 9137057554 ≠ iter k 82233517985 ∧
    iter k 146292371218 ≠ iter k 1316631340961 ∧
    iter k 292379979538 ≠ iter k 2631419815841 :=
  ⟨cell4_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ968
