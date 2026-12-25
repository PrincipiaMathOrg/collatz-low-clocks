set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 631.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 631, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 631 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 631.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ631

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










/-- Cell 0 at j = 631: u = 0 + 631*2 = 1262, B = 726994, arrivals 145/110. -/
theorem cell0_arrivals :
    iter 145 726994 = 1 ∧ iter 110 6542945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726994 ↔ P 6542945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 726994 ≠ iter k 6542945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 631: u = 1 + 631*4 = 2525, B = 1454482, arrivals 138/100. -/
theorem cell1_arrivals :
    iter 138 1454482 = 1 ∧ iter 100 13090337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1454482 ↔ P 13090337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 1454482 = iter 137 13090337 := by
  decide +kernel
/-- Cell 2 at j = 631: u = 7 + 631*8 = 5055, B = 2911762, arrivals 223/66. -/
theorem cell2_arrivals :
    iter 223 2911762 = 1 ∧ iter 66 26205857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2911762 ↔ P 26205857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2911762 ≠ iter k 26205857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 631: u = 11 + 631*16 = 10107, B = 5821714, arrivals 140/140. -/
theorem cell3_arrivals :
    iter 140 5821714 = 1 ∧ iter 140 52395425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5821714 ↔ P 52395425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 134, value 20. -/
theorem cell3_meet : iter 134 5821714 = iter 134 52395425 := by
  decide +kernel
/-- Cell 4 at j = 631: u = 19 + 631*32 = 20211, B = 11641618, arrivals 133/95. -/
theorem cell4_arrivals :
    iter 133 11641618 = 1 ∧ iter 95 104774561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11641618 ↔ P 104774561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 11641618 = iter 132 104774561 := by
  decide +kernel
/-- Cell 5 at j = 631: u = 3 + 631*64 = 40387, B = 23262994, arrivals 104/142. -/
theorem cell5_arrivals :
    iter 104 23262994 = 1 ∧ iter 142 209366945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23262994 ↔ P 209366945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 23262994 = iter 141 209366945 := by
  decide +kernel
/-- Cell 6 at j = 631: u = 99 + 631*128 = 80867, B = 46579474, arrivals 59/246. -/
theorem cell6_arrivals :
    iter 59 46579474 = 1 ∧ iter 246 419215265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46579474 ↔ P 419215265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 46579474 ≠ iter k 419215265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 631: u = 35 + 631*256 = 161571, B = 93064978, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 93064978 = 1 ∧ iter 106 837584801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93064978 ↔ P 837584801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 74, value 740. -/
theorem cell7_meet : iter 74 93064978 = iter 74 837584801 := by
  decide +kernel
/-- Cell 8 at j = 631: u = 419 + 631*512 = 323491, B = 186330898, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 186330898 = 1 ∧ iter 88 1676978081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186330898 ↔ P 1676978081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 3934856. -/
theorem cell8_meet : iter 23 186330898 = iter 23 1676978081 := by
  decide +kernel
/-- Cell 9 at j = 631: u = 675 + 631*1024 = 646819, B = 372567826, arrivals 100/154. -/
theorem cell9_arrivals :
    iter 100 372567826 = 1 ∧ iter 154 3353110433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372567826 ↔ P 3353110433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 372567826 = iter 153 3353110433 := by
  decide +kernel
/-- Cell 10 at j = 631: u = 163 + 631*2048 = 1292451, B = 744451858, arrivals 166/166. -/
theorem cell10_arrivals :
    iter 166 744451858 = 1 ∧ iter 166 6700066721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744451858 ↔ P 6700066721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 64, value 673049. -/
theorem cell10_meet : iter 64 744451858 = iter 64 6700066721 := by
  decide +kernel
/-- Cell 11 at j = 631: u = 1187 + 631*4096 = 2585763, B = 1489399570, arrivals 213/148. -/
theorem cell11_arrivals :
    iter 213 1489399570 = 1 ∧ iter 148 13404596129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1489399570 ↔ P 13404596129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1489399570 ≠ iter k 13404596129 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 631: u = 7331 + 631*8192 = 5176483, B = 2981654290, arrivals 125/130. -/
theorem cell12_arrivals :
    iter 125 2981654290 = 1 ∧ iter 130 26834888609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2981654290 ↔ P 26834888609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2981654290 ≠ iter k 26834888609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 631: u = 3235 + 631*16384 = 10341539, B = 5956726546, arrivals 272/272. -/
theorem cell13_arrivals :
    iter 272 5956726546 = 1 ∧ iter 272 53610538913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5956726546 ↔ P 53610538913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 81, value 269570. -/
theorem cell13_meet : iter 81 5956726546 = iter 81 53610538913 := by
  decide +kernel
/-- Cell 14 at j = 631: u = 11427 + 631*32768 = 20688035, B = 11916308242, arrivals 113/216. -/
theorem cell14_arrivals :
    iter 113 11916308242 = 1 ∧ iter 216 107246774177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11916308242 ↔ P 107246774177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11916308242 ≠ iter k 107246774177 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 631: u = 27811 + 631*131072 = 82734243, B = 47654924050, arrivals 145/172. -/
theorem cell16_arrivals :
    iter 145 47654924050 = 1 ∧ iter 172 428894316449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47654924050 ↔ P 428894316449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 47654924050 ≠ iter k 428894316449 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 631: u = 224419 + 631*262144 = 165637283, B = 95407075090, arrivals 200/192. -/
theorem cell17_arrivals :
    iter 200 95407075090 = 1 ∧ iter 192 858663675809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95407075090 ↔ P 858663675809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 95407075090 = iter 199 858663675809 := by
  decide +kernel
/-- Cell 18 at j = 631: u = 93347 + 631*524288 = 330919075, B = 190609387282, arrivals 239/285. -/
theorem cell18_arrivals :
    iter 239 190609387282 = 1 ∧ iter 285 1715484485537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190609387282 ↔ P 1715484485537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 284, value 2. -/
theorem cell18_meet : iter 284 190609387282 = iter 284 1715484485537 := by
  decide +kernel
/-- Cell 28 at j = 631: u = 409824419 + 631*452984832 = 286243253411, B = 164876113964818, arrivals 206/244. -/
theorem cell28_arrivals :
    iter 206 164876113964818 = 1 ∧ iter 244 1483885025683361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164876113964818 ↔ P 1483885025683361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 243, value 2. -/
theorem cell28_meet : iter 243 164876113964818 = iter 243 1483885025683361 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 631: [0, 2, 6, 11, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 726994 ≠ iter k 6542945 ∧
    iter k 2911762 ≠ iter k 26205857 ∧
    iter k 46579474 ≠ iter k 419215265 ∧
    iter k 1489399570 ≠ iter k 13404596129 ∧
    iter k 2981654290 ≠ iter k 26834888609 ∧
    iter k 11916308242 ≠ iter k 107246774177 ∧
    iter k 47654924050 ≠ iter k 428894316449 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ631
