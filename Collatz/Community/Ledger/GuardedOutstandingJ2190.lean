set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2190.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2190, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2190 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2190.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2190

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










/-- Cell 0 at j = 2190: u = 0 + 2190*2 = 4380, B = 2522962, arrivals 153/134. -/
theorem cell0_arrivals :
    iter 153 2522962 = 1 ∧ iter 134 22706657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2522962 ↔ P 22706657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2522962 ≠ iter k 22706657 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2190: u = 1 + 2190*4 = 8761, B = 5046418, arrivals 135/143. -/
theorem cell1_arrivals :
    iter 135 5046418 = 1 ∧ iter 143 45417761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5046418 ↔ P 45417761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5046418 = iter 142 45417761 := by
  decide +kernel
/-- Cell 2 at j = 2190: u = 7 + 2190*8 = 17527, B = 10095634, arrivals 74/98. -/
theorem cell2_arrivals :
    iter 74 10095634 = 1 ∧ iter 98 90860705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10095634 ↔ P 90860705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 10095634 = iter 97 90860705 := by
  decide +kernel
/-- Cell 3 at j = 2190: u = 11 + 2190*16 = 35051, B = 20189458, arrivals 99/99. -/
theorem cell3_arrivals :
    iter 99 20189458 = 1 ∧ iter 99 181705121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20189458 ↔ P 181705121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 512201. -/
theorem cell3_meet : iter 37 20189458 = iter 37 181705121 := by
  decide +kernel
/-- Cell 4 at j = 2190: u = 19 + 2190*32 = 70099, B = 40377106, arrivals 100/160. -/
theorem cell4_arrivals :
    iter 100 40377106 = 1 ∧ iter 160 363393953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40377106 ↔ P 363393953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 40377106 = iter 159 363393953 := by
  decide +kernel
/-- Cell 5 at j = 2190: u = 3 + 2190*64 = 140163, B = 80733970, arrivals 109/223. -/
theorem cell5_arrivals :
    iter 109 80733970 = 1 ∧ iter 223 726605729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80733970 ↔ P 726605729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 222, value 2. -/
theorem cell5_meet : iter 222 80733970 = iter 222 726605729 := by
  decide +kernel
/-- Cell 6 at j = 2190: u = 99 + 2190*128 = 280419, B = 161521426, arrivals 148/162. -/
theorem cell6_arrivals :
    iter 148 161521426 = 1 ∧ iter 162 1453692833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161521426 ↔ P 1453692833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 161, value 2. -/
theorem cell6_meet : iter 161 161521426 = iter 161 1453692833 := by
  decide +kernel
/-- Cell 7 at j = 2190: u = 35 + 2190*256 = 560675, B = 322948882, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 322948882 = 1 ∧ iter 141 2906539937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322948882 ↔ P 2906539937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 6819896. -/
theorem cell7_meet : iter 23 322948882 = iter 23 2906539937 := by
  decide +kernel
/-- Cell 8 at j = 2190: u = 419 + 2190*512 = 1121699, B = 646098706, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 646098706 = 1 ∧ iter 104 5814888353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646098706 ↔ P 5814888353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 72768179. -/
theorem cell8_meet : iter 19 646098706 = iter 19 5814888353 := by
  decide +kernel
/-- Cell 9 at j = 2190: u = 675 + 2190*1024 = 2243235, B = 1292103442, arrivals 170/170. -/
theorem cell9_arrivals :
    iter 170 1292103442 = 1 ∧ iter 170 11628930977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1292103442 ↔ P 11628930977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 10926758. -/
theorem cell9_meet : iter 37 1292103442 = iter 37 11628930977 := by
  decide +kernel
/-- Cell 10 at j = 2190: u = 163 + 2190*2048 = 4485283, B = 2583523090, arrivals 190/190. -/
theorem cell10_arrivals :
    iter 190 2583523090 = 1 ∧ iter 190 23251707809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2583523090 ↔ P 23251707809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 72, value 82115. -/
theorem cell10_meet : iter 72 2583523090 = iter 72 23251707809 := by
  decide +kernel
/-- Cell 11 at j = 2190: u = 1187 + 2190*4096 = 8971427, B = 5167542034, arrivals 115/145. -/
theorem cell11_arrivals :
    iter 115 5167542034 = 1 ∧ iter 145 46507878305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5167542034 ↔ P 46507878305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 2. -/
theorem cell11_meet : iter 144 5167542034 = iter 144 46507878305 := by
  decide +kernel
/-- Cell 12 at j = 2190: u = 7331 + 2190*8192 = 17947811, B = 10337939218, arrivals 84/173. -/
theorem cell12_arrivals :
    iter 84 10337939218 = 1 ∧ iter 173 93041452961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10337939218 ↔ P 93041452961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10337939218 ≠ iter k 93041452961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2190: u = 3235 + 2190*16384 = 35884195, B = 20669296402, arrivals 212/277. -/
theorem cell13_arrivals :
    iter 212 20669296402 = 1 ∧ iter 277 186023667617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20669296402 ↔ P 186023667617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20669296402 ≠ iter k 186023667617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2190: u = 11427 + 2190*32768 = 71773347, B = 41341447954, arrivals 170/121. -/
theorem cell14_arrivals :
    iter 170 41341447954 = 1 ∧ iter 121 372073031585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41341447954 ↔ P 372073031585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41341447954 ≠ iter k 372073031585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2190: u = 27811 + 2190*131072 = 287075491, B = 165355482898, arrivals 345/234. -/
theorem cell16_arrivals :
    iter 345 165355482898 = 1 ∧ iter 234 1488199346081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165355482898 ↔ P 1488199346081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 165355482898 ≠ iter k 1488199346081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2190: u = 224419 + 2190*262144 = 574319779, B = 330808192786, arrivals 178/189. -/
theorem cell17_arrivals :
    iter 178 330808192786 = 1 ∧ iter 189 2977273735073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330808192786 ↔ P 2977273735073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 330808192786 ≠ iter k 2977273735073 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2190: u = 93347 + 2190*524288 = 1148284067, B = 661411622674, arrivals 122/152. -/
theorem cell18_arrivals :
    iter 122 661411622674 = 1 ∧ iter 152 5952704604065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661411622674 ↔ P 5952704604065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 151, value 2. -/
theorem cell18_meet : iter 151 661411622674 = iter 151 5952704604065 := by
  decide +kernel
/-- Cell 28 at j = 2190: u = 409824419 + 2190*452984832 = 992446606499, B = 571649245343506, arrivals 195/222. -/
theorem cell28_arrivals :
    iter 195 571649245343506 = 1 ∧ iter 222 5144843208091553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571649245343506 ↔ P 5144843208091553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 571649245343506 ≠ iter k 5144843208091553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2190: [0, 12, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2522962 ≠ iter k 22706657 ∧
    iter k 10337939218 ≠ iter k 93041452961 ∧
    iter k 20669296402 ≠ iter k 186023667617 ∧
    iter k 41341447954 ≠ iter k 372073031585 ∧
    iter k 165355482898 ≠ iter k 1488199346081 ∧
    iter k 330808192786 ≠ iter k 2977273735073 ∧
    iter k 571649245343506 ≠ iter k 5144843208091553 :=
  ⟨cell0_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2190
