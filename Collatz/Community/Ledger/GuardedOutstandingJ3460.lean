set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3460.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3460, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3460 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3460.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3460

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










/-- Cell 0 at j = 3460: u = 0 + 3460*2 = 6920, B = 3986002, arrivals 141/187. -/
theorem cell0_arrivals :
    iter 141 3986002 = 1 ∧ iter 187 35874017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3986002 ↔ P 35874017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 186, value 2. -/
theorem cell0_meet : iter 186 3986002 = iter 186 35874017 := by
  decide +kernel
/-- Cell 1 at j = 3460: u = 1 + 3460*4 = 13841, B = 7972498, arrivals 66/169. -/
theorem cell1_arrivals :
    iter 66 7972498 = 1 ∧ iter 169 71752481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7972498 ↔ P 71752481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7972498 ≠ iter k 71752481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3460: u = 7 + 3460*8 = 27687, B = 15947794, arrivals 143/67. -/
theorem cell2_arrivals :
    iter 143 15947794 = 1 ∧ iter 67 143530145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15947794 ↔ P 143530145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 15947794 = iter 142 143530145 := by
  decide +kernel
/-- Cell 3 at j = 3460: u = 11 + 3460*16 = 55371, B = 31893778, arrivals 190/209. -/
theorem cell3_arrivals :
    iter 190 31893778 = 1 ∧ iter 209 287044001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31893778 ↔ P 287044001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31893778 ≠ iter k 287044001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3460: u = 19 + 3460*32 = 110739, B = 63785746, arrivals 145/145. -/
theorem cell4_arrivals :
    iter 145 63785746 = 1 ∧ iter 145 574071713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63785746 ↔ P 574071713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 85, value 182. -/
theorem cell4_meet : iter 85 63785746 = iter 85 574071713 := by
  decide +kernel
/-- Cell 5 at j = 3460: u = 3 + 3460*64 = 221443, B = 127551250, arrivals 192/192. -/
theorem cell5_arrivals :
    iter 192 127551250 = 1 ∧ iter 192 1147961249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127551250 ↔ P 1147961249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 138066626. -/
theorem cell5_meet : iter 30 127551250 = iter 30 1147961249 := by
  decide +kernel
/-- Cell 6 at j = 3460: u = 99 + 3460*128 = 442979, B = 255155986, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 255155986 = 1 ∧ iter 147 2296403873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255155986 ↔ P 2296403873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 3030905. -/
theorem cell6_meet : iter 27 255155986 = iter 27 2296403873 := by
  decide +kernel
/-- Cell 7 at j = 3460: u = 35 + 3460*256 = 885795, B = 510218002, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 510218002 = 1 ∧ iter 129 4591962017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510218002 ↔ P 4591962017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51079412. -/
theorem cell7_meet : iter 16 510218002 = iter 16 4591962017 := by
  decide +kernel
/-- Cell 8 at j = 3460: u = 419 + 3460*512 = 1771939, B = 1020636946, arrivals 176/119. -/
theorem cell8_arrivals :
    iter 176 1020636946 = 1 ∧ iter 119 9185732513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020636946 ↔ P 9185732513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1020636946 ≠ iter k 9185732513 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3460: u = 675 + 3460*1024 = 3543715, B = 2041179922, arrivals 215/172. -/
theorem cell9_arrivals :
    iter 215 2041179922 = 1 ∧ iter 172 18370619297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2041179922 ↔ P 18370619297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2041179922 ≠ iter k 18370619297 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3460: u = 163 + 3460*2048 = 7086243, B = 4081676050, arrivals 151/197. -/
theorem cell10_arrivals :
    iter 151 4081676050 = 1 ∧ iter 197 36735084449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4081676050 ↔ P 36735084449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 4081676050 = iter 196 36735084449 := by
  decide +kernel
/-- Cell 11 at j = 3460: u = 1187 + 3460*4096 = 14173347, B = 8163847954, arrivals 217/217. -/
theorem cell11_arrivals :
    iter 217 8163847954 = 1 ∧ iter 217 73474631585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8163847954 ↔ P 73474631585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 436389059. -/
theorem cell11_meet : iter 28 8163847954 = iter 28 73474631585 := by
  decide +kernel
/-- Cell 12 at j = 3460: u = 7331 + 3460*8192 = 28351651, B = 16330551058, arrivals 180/199. -/
theorem cell12_arrivals :
    iter 180 16330551058 = 1 ∧ iter 199 146974959521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16330551058 ↔ P 146974959521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16330551058 ≠ iter k 146974959521 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3460: u = 3235 + 3460*16384 = 56691875, B = 32654520082, arrivals 208/208. -/
theorem cell13_arrivals :
    iter 208 32654520082 = 1 ∧ iter 208 293890680737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32654520082 ↔ P 293890680737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 32, value 327283055. -/
theorem cell13_meet : iter 32 32654520082 = iter 32 293890680737 := by
  decide +kernel
/-- Cell 14 at j = 3460: u = 11427 + 3460*32768 = 113388707, B = 65311895314, arrivals 239/239. -/
theorem cell14_arrivals :
    iter 239 65311895314 = 1 ∧ iter 239 587807057825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65311895314 ↔ P 587807057825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 221175179. -/
theorem cell14_meet : iter 51 65311895314 = iter 51 587807057825 := by
  decide +kernel
/-- Cell 16 at j = 3460: u = 27811 + 3460*131072 = 453536931, B = 261237272338, arrivals 222/127. -/
theorem cell16_arrivals :
    iter 222 261237272338 = 1 ∧ iter 127 2351135451041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261237272338 ↔ P 2351135451041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 261237272338 ≠ iter k 2351135451041 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3460: u = 224419 + 3460*262144 = 907242659, B = 522571771666, arrivals 204/204. -/
theorem cell17_arrivals :
    iter 204 522571771666 = 1 ∧ iter 204 4703145944993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522571771666 ↔ P 4703145944993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 52, value 10923833. -/
theorem cell17_meet : iter 52 522571771666 = iter 52 4703145944993 := by
  decide +kernel
/-- Cell 18 at j = 3460: u = 93347 + 3460*524288 = 1814129827, B = 1044938780434, arrivals 213/281. -/
theorem cell18_arrivals :
    iter 213 1044938780434 = 1 ∧ iter 281 9404449023905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044938780434 ↔ P 9404449023905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 280, value 2. -/
theorem cell18_meet : iter 280 1044938780434 = iter 280 9404449023905 := by
  decide +kernel
/-- Cell 28 at j = 3460: u = 409824419 + 3460*452984832 = 1567737343139, B = 903016709648146, arrivals 210/218. -/
theorem cell28_arrivals :
    iter 210 903016709648146 = 1 ∧ iter 218 8127150386833313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903016709648146 ↔ P 8127150386833313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 903016709648146 = iter 217 8127150386833313 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3460: [1, 3, 8, 9, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7972498 ≠ iter k 71752481 ∧
    iter k 31893778 ≠ iter k 287044001 ∧
    iter k 1020636946 ≠ iter k 9185732513 ∧
    iter k 2041179922 ≠ iter k 18370619297 ∧
    iter k 16330551058 ≠ iter k 146974959521 ∧
    iter k 261237272338 ≠ iter k 2351135451041 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3460
