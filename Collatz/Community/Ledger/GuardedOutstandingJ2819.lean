set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2819.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2819, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2819 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2819.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2819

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










/-- Cell 0 at j = 2819: u = 0 + 2819*2 = 5638, B = 3247570, arrivals 79/79. -/
theorem cell0_arrivals :
    iter 79 3247570 = 1 ∧ iter 79 29228129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3247570 ↔ P 29228129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 292943. -/
theorem cell0_meet : iter 32 3247570 = iter 32 29228129 := by
  decide +kernel
/-- Cell 1 at j = 2819: u = 1 + 2819*4 = 11277, B = 6495634, arrivals 137/118. -/
theorem cell1_arrivals :
    iter 137 6495634 = 1 ∧ iter 118 58460705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6495634 ↔ P 58460705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6495634 ≠ iter k 58460705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2819: u = 7 + 2819*8 = 22559, B = 12994066, arrivals 111/133. -/
theorem cell2_arrivals :
    iter 111 12994066 = 1 ∧ iter 133 116946593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12994066 ↔ P 116946593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 12994066 = iter 132 116946593 := by
  decide +kernel
/-- Cell 3 at j = 2819: u = 11 + 2819*16 = 45115, B = 25986322, arrivals 85/134. -/
theorem cell3_arrivals :
    iter 85 25986322 = 1 ∧ iter 134 233876897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25986322 ↔ P 233876897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25986322 ≠ iter k 233876897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2819: u = 19 + 2819*32 = 90227, B = 51970834, arrivals 167/167. -/
theorem cell4_arrivals :
    iter 167 51970834 = 1 ∧ iter 167 467737505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51970834 ↔ P 467737505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 137477. -/
theorem cell4_meet : iter 110 51970834 = iter 110 467737505 := by
  decide +kernel
/-- Cell 5 at j = 2819: u = 3 + 2819*64 = 180419, B = 103921426, arrivals 141/160. -/
theorem cell5_arrivals :
    iter 141 103921426 = 1 ∧ iter 160 935292833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103921426 ↔ P 935292833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103921426 ≠ iter k 935292833 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2819: u = 99 + 2819*128 = 360931, B = 207896338, arrivals 180/180. -/
theorem cell6_arrivals :
    iter 180 207896338 = 1 ∧ iter 180 1871067041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207896338 ↔ P 1871067041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 22225718. -/
theorem cell6_meet : iter 27 207896338 = iter 27 1871067041 := by
  decide +kernel
/-- Cell 7 at j = 2819: u = 35 + 2819*256 = 721699, B = 415698706, arrivals 124/154. -/
theorem cell7_arrivals :
    iter 124 415698706 = 1 ∧ iter 154 3741288353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415698706 ↔ P 3741288353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 415698706 = iter 153 3741288353 := by
  decide +kernel
/-- Cell 8 at j = 2819: u = 419 + 2819*512 = 1443747, B = 831598354, arrivals 90/90. -/
theorem cell8_arrivals :
    iter 90 831598354 = 1 ∧ iter 90 7484385185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831598354 ↔ P 7484385185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 61, value 24752. -/
theorem cell8_meet : iter 61 831598354 = iter 61 7484385185 := by
  decide +kernel
/-- Cell 9 at j = 2819: u = 675 + 2819*1024 = 2887331, B = 1663102738, arrivals 145/156. -/
theorem cell9_arrivals :
    iter 145 1663102738 = 1 ∧ iter 156 14967924641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1663102738 ↔ P 14967924641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1663102738 ≠ iter k 14967924641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2819: u = 163 + 2819*2048 = 5773475, B = 3325521682, arrivals 165/157. -/
theorem cell10_arrivals :
    iter 165 3325521682 = 1 ∧ iter 157 29929695137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3325521682 ↔ P 29929695137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3325521682 = iter 164 29929695137 := by
  decide +kernel
/-- Cell 11 at j = 2819: u = 1187 + 2819*4096 = 11547811, B = 6651539218, arrivals 128/128. -/
theorem cell11_arrivals :
    iter 128 6651539218 = 1 ∧ iter 128 59863852961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6651539218 ↔ P 59863852961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 236. -/
theorem cell11_meet : iter 104 6651539218 = iter 104 59863852961 := by
  decide +kernel
/-- Cell 12 at j = 2819: u = 7331 + 2819*8192 = 23100579, B = 13305933586, arrivals 143/143. -/
theorem cell12_arrivals :
    iter 143 13305933586 = 1 ∧ iter 143 119753402273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13305933586 ↔ P 119753402273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 34, value 100019996. -/
theorem cell12_meet : iter 34 13305933586 = iter 34 119753402273 := by
  decide +kernel
/-- Cell 13 at j = 2819: u = 3235 + 2819*16384 = 46189731, B = 26605285138, arrivals 160/160. -/
theorem cell13_arrivals :
    iter 160 26605285138 = 1 ∧ iter 160 239447566241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26605285138 ↔ P 239447566241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 101, value 7535. -/
theorem cell13_meet : iter 101 26605285138 = iter 101 239447566241 := by
  decide +kernel
/-- Cell 14 at j = 2819: u = 11427 + 2819*32768 = 92384419, B = 53213425426, arrivals 142/142. -/
theorem cell14_arrivals :
    iter 142 53213425426 = 1 ∧ iter 142 478920828833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53213425426 ↔ P 478920828833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 22222361. -/
theorem cell14_meet : iter 35 53213425426 = iter 35 478920828833 := by
  decide +kernel
/-- Cell 16 at j = 2819: u = 27811 + 2819*131072 = 369519779, B = 212843392786, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 212843392786 = 1 ∧ iter 163 1915590535073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212843392786 ↔ P 1915590535073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 7909823. -/
theorem cell16_meet : iter 48 212843392786 = iter 48 1915590535073 := by
  decide +kernel
/-- Cell 17 at j = 2819: u = 224419 + 2819*262144 = 739208355, B = 425784012562, arrivals 148/148. -/
theorem cell17_arrivals :
    iter 148 425784012562 = 1 ∧ iter 148 3832056113057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425784012562 ↔ P 3832056113057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 128. -/
theorem cell17_meet : iter 141 425784012562 = iter 141 3832056113057 := by
  decide +kernel
/-- Cell 18 at j = 2819: u = 93347 + 2819*524288 = 1478061219, B = 851363262226, arrivals 165/303. -/
theorem cell18_arrivals :
    iter 165 851363262226 = 1 ∧ iter 303 7662269360033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851363262226 ↔ P 7662269360033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 302, value 2. -/
theorem cell18_meet : iter 302 851363262226 = iter 302 7662269360033 := by
  decide +kernel
/-- Cell 28 at j = 2819: u = 409824419 + 2819*452984832 = 1277374065827, B = 735767461916434, arrivals 224/254. -/
theorem cell28_arrivals :
    iter 224 735767461916434 = 1 ∧ iter 254 6621907157247905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735767461916434 ↔ P 6621907157247905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 735767461916434 = iter 253 6621907157247905 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2819: [1, 3, 5, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6495634 ≠ iter k 58460705 ∧
    iter k 25986322 ≠ iter k 233876897 ∧
    iter k 103921426 ≠ iter k 935292833 ∧
    iter k 1663102738 ≠ iter k 14967924641 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ2819
