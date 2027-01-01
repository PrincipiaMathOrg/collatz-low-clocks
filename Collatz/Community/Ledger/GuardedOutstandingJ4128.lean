set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4128.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4128, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4128 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4128.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4128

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










/-- Cell 0 at j = 4128: u = 0 + 4128*2 = 8256, B = 4755538, arrivals 84/116. -/
theorem cell0_arrivals :
    iter 84 4755538 = 1 ∧ iter 116 42799841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4755538 ↔ P 42799841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 4755538 = iter 115 42799841 := by
  decide +kernel
/-- Cell 1 at j = 4128: u = 1 + 4128*4 = 16513, B = 9511570, arrivals 55/101. -/
theorem cell1_arrivals :
    iter 55 9511570 = 1 ∧ iter 101 85604129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9511570 ↔ P 85604129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 9511570 = iter 100 85604129 := by
  decide +kernel
/-- Cell 2 at j = 4128: u = 7 + 4128*8 = 33031, B = 19025938, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 19025938 = 1 ∧ iter 86 171233441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19025938 ↔ P 171233441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 30, value 762758. -/
theorem cell2_meet : iter 30 19025938 = iter 30 171233441 := by
  decide +kernel
/-- Cell 3 at j = 4128: u = 11 + 4128*16 = 66059, B = 38050066, arrivals 103/214. -/
theorem cell3_arrivals :
    iter 103 38050066 = 1 ∧ iter 214 342450593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38050066 ↔ P 342450593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38050066 ≠ iter k 342450593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4128: u = 19 + 4128*32 = 132115, B = 76098322, arrivals 104/158. -/
theorem cell4_arrivals :
    iter 104 76098322 = 1 ∧ iter 158 684884897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76098322 ↔ P 684884897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 76098322 = iter 157 684884897 := by
  decide +kernel
/-- Cell 5 at j = 4128: u = 3 + 4128*64 = 264195, B = 152176402, arrivals 121/121. -/
theorem cell5_arrivals :
    iter 121 152176402 = 1 ∧ iter 121 1369587617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152176402 ↔ P 1369587617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 38563148. -/
theorem cell5_meet : iter 21 152176402 = iter 21 1369587617 := by
  decide +kernel
/-- Cell 6 at j = 4128: u = 99 + 4128*128 = 528483, B = 304406290, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 304406290 = 1 ∧ iter 106 2739656609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304406290 ↔ P 2739656609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 54, value 14318. -/
theorem cell6_meet : iter 54 304406290 = iter 54 2739656609 := by
  decide +kernel
/-- Cell 7 at j = 4128: u = 35 + 4128*256 = 1056803, B = 608718610, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 608718610 = 1 ∧ iter 91 5478467489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608718610 ↔ P 5478467489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60940595. -/
theorem cell7_meet : iter 16 608718610 = iter 16 5478467489 := by
  decide +kernel
/-- Cell 8 at j = 4128: u = 419 + 4128*512 = 2113955, B = 1217638162, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 1217638162 = 1 ∧ iter 92 10958743457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217638162 ↔ P 10958743457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 91425980. -/
theorem cell8_meet : iter 18 1217638162 = iter 18 10958743457 := by
  decide +kernel
/-- Cell 9 at j = 4128: u = 675 + 4128*1024 = 4227747, B = 2435182354, arrivals 117/266. -/
theorem cell9_arrivals :
    iter 117 2435182354 = 1 ∧ iter 266 21916641185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2435182354 ↔ P 21916641185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2435182354 ≠ iter k 21916641185 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4128: u = 163 + 4128*2048 = 8454307, B = 4869680914, arrivals 94/194. -/
theorem cell10_arrivals :
    iter 94 4869680914 = 1 ∧ iter 194 43827128225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4869680914 ↔ P 43827128225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4869680914 = iter 193 43827128225 := by
  decide +kernel
/-- Cell 11 at j = 4128: u = 1187 + 4128*4096 = 16909475, B = 9739857682, arrivals 111/165. -/
theorem cell11_arrivals :
    iter 111 9739857682 = 1 ∧ iter 165 87658719137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9739857682 ↔ P 87658719137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 9739857682 = iter 164 87658719137 := by
  decide +kernel
/-- Cell 12 at j = 4128: u = 7331 + 4128*8192 = 33823907, B = 19482570514, arrivals 82/120. -/
theorem cell12_arrivals :
    iter 82 19482570514 = 1 ∧ iter 120 175343134625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19482570514 ↔ P 175343134625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 119, value 2. -/
theorem cell12_meet : iter 119 19482570514 = iter 119 175343134625 := by
  decide +kernel
/-- Cell 13 at j = 4128: u = 3235 + 4128*16384 = 67636387, B = 38958558994, arrivals 270/167. -/
theorem cell13_arrivals :
    iter 270 38958558994 = 1 ∧ iter 167 350627030945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38958558994 ↔ P 350627030945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38958558994 ≠ iter k 350627030945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4128: u = 11427 + 4128*32768 = 135277731, B = 77919973138, arrivals 122/225. -/
theorem cell14_arrivals :
    iter 122 77919973138 = 1 ∧ iter 225 701279758241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77919973138 ↔ P 701279758241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77919973138 ≠ iter k 701279758241 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4128: u = 27811 + 4128*131072 = 541093027, B = 311669583634, arrivals 124/273. -/
theorem cell16_arrivals :
    iter 124 311669583634 = 1 ∧ iter 273 2805026252705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311669583634 ↔ P 2805026252705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 311669583634 ≠ iter k 2805026252705 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4128: u = 224419 + 4128*262144 = 1082354851, B = 623436394258, arrivals 101/201. -/
theorem cell17_arrivals :
    iter 101 623436394258 = 1 ∧ iter 201 5610927548321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623436394258 ↔ P 5610927548321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 623436394258 = iter 200 5610927548321 := by
  decide +kernel
/-- Cell 18 at j = 4128: u = 93347 + 4128*524288 = 2164354211, B = 1246668025618, arrivals 275/172. -/
theorem cell18_arrivals :
    iter 275 1246668025618 = 1 ∧ iter 172 11220012230561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1246668025618 ↔ P 11220012230561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1246668025618 ≠ iter k 11220012230561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4128: u = 409824419 + 4128*452984832 = 1870331210915, B = 1077310777487122, arrivals 188/226. -/
theorem cell28_arrivals :
    iter 188 1077310777487122 = 1 ∧ iter 226 9695796997384097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077310777487122 ↔ P 9695796997384097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 1077310777487122 = iter 225 9695796997384097 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4128: [3, 9, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 38050066 ≠ iter k 342450593 ∧
    iter k 2435182354 ≠ iter k 21916641185 ∧
    iter k 38958558994 ≠ iter k 350627030945 ∧
    iter k 77919973138 ≠ iter k 701279758241 ∧
    iter k 311669583634 ≠ iter k 2805026252705 ∧
    iter k 1246668025618 ≠ iter k 11220012230561 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4128
