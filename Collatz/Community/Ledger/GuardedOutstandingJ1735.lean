set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1735.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1735, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1735 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1735.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1735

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










/-- Cell 0 at j = 1735: u = 0 + 1735*2 = 3470, B = 1998802, arrivals 129/140. -/
theorem cell0_arrivals :
    iter 129 1998802 = 1 ∧ iter 140 17989217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1998802 ↔ P 17989217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1998802 ≠ iter k 17989217 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1735: u = 1 + 1735*4 = 6941, B = 3998098, arrivals 122/187. -/
theorem cell1_arrivals :
    iter 122 3998098 = 1 ∧ iter 187 35982881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3998098 ↔ P 35982881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3998098 ≠ iter k 35982881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1735: u = 7 + 1735*8 = 13887, B = 7998994, arrivals 169/96. -/
theorem cell2_arrivals :
    iter 169 7998994 = 1 ∧ iter 96 71990945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7998994 ↔ P 71990945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7998994 ≠ iter k 71990945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1735: u = 11 + 1735*16 = 27771, B = 15996178, arrivals 170/97. -/
theorem cell3_arrivals :
    iter 170 15996178 = 1 ∧ iter 97 143965601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15996178 ↔ P 143965601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15996178 ≠ iter k 143965601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1735: u = 19 + 1735*32 = 55539, B = 31990546, arrivals 114/133. -/
theorem cell4_arrivals :
    iter 114 31990546 = 1 ∧ iter 133 287914913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31990546 ↔ P 287914913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31990546 ≠ iter k 287914913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1735: u = 3 + 1735*64 = 111043, B = 63960850, arrivals 191/145. -/
theorem cell5_arrivals :
    iter 191 63960850 = 1 ∧ iter 145 575647649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63960850 ↔ P 575647649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 190, value 2. -/
theorem cell5_meet : iter 190 63960850 = iter 190 575647649 := by
  decide +kernel
/-- Cell 6 at j = 1735: u = 99 + 1735*128 = 222179, B = 127975186, arrivals 146/173. -/
theorem cell6_arrivals :
    iter 146 127975186 = 1 ∧ iter 173 1151776673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127975186 ↔ P 1151776673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 127975186 ≠ iter k 1151776673 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1735: u = 35 + 1735*256 = 444195, B = 255856402, arrivals 117/174. -/
theorem cell7_arrivals :
    iter 117 255856402 = 1 ∧ iter 174 2302707617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255856402 ↔ P 2302707617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 255856402 ≠ iter k 2302707617 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1735: u = 419 + 1735*512 = 888739, B = 511913746, arrivals 86/121. -/
theorem cell8_arrivals :
    iter 86 511913746 = 1 ∧ iter 121 4607223713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511913746 ↔ P 4607223713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 511913746 ≠ iter k 4607223713 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1735: u = 675 + 1735*1024 = 1777315, B = 1023733522, arrivals 157/157. -/
theorem cell9_arrivals :
    iter 157 1023733522 = 1 ∧ iter 157 9213601697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023733522 ↔ P 9213601697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 3040139. -/
theorem cell9_meet : iter 29 1023733522 = iter 29 9213601697 := by
  decide +kernel
/-- Cell 10 at j = 1735: u = 163 + 1735*2048 = 3553443, B = 2046783250, arrivals 177/88. -/
theorem cell10_arrivals :
    iter 177 2046783250 = 1 ∧ iter 88 18421049249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2046783250 ↔ P 18421049249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2046783250 ≠ iter k 18421049249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1735: u = 1187 + 1735*4096 = 7107747, B = 4094062354, arrivals 159/197. -/
theorem cell11_arrivals :
    iter 159 4094062354 = 1 ∧ iter 197 36846561185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4094062354 ↔ P 36846561185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 196, value 2. -/
theorem cell11_meet : iter 196 4094062354 = iter 196 36846561185 := by
  decide +kernel
/-- Cell 12 at j = 1735: u = 7331 + 1735*8192 = 14220451, B = 8190979858, arrivals 179/141. -/
theorem cell12_arrivals :
    iter 179 8190979858 = 1 ∧ iter 141 73718818721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8190979858 ↔ P 73718818721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 8190979858 = iter 178 73718818721 := by
  decide +kernel
/-- Cell 13 at j = 1735: u = 3235 + 1735*16384 = 28429475, B = 16375377682, arrivals 207/107. -/
theorem cell13_arrivals :
    iter 207 16375377682 = 1 ∧ iter 107 147378399137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16375377682 ↔ P 147378399137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 16375377682 = iter 206 147378399137 := by
  decide +kernel
/-- Cell 14 at j = 1735: u = 11427 + 1735*32768 = 56863907, B = 32753610514, arrivals 143/192. -/
theorem cell14_arrivals :
    iter 143 32753610514 = 1 ∧ iter 192 294782494625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32753610514 ↔ P 294782494625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32753610514 ≠ iter k 294782494625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1735: u = 27811 + 1735*131072 = 227437731, B = 131004133138, arrivals 202/202. -/
theorem cell16_arrivals :
    iter 202 131004133138 = 1 ∧ iter 202 1179037198241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131004133138 ↔ P 1179037198241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 437667158. -/
theorem cell16_meet : iter 32 131004133138 = iter 32 1179037198241 := by
  decide +kernel
/-- Cell 17 at j = 1735: u = 224419 + 1735*262144 = 455044259, B = 262105493266, arrivals 111/111. -/
theorem cell17_arrivals :
    iter 111 262105493266 = 1 ∧ iter 111 2358949439393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262105493266 ↔ P 2358949439393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 105, value 20. -/
theorem cell17_meet : iter 105 262105493266 = iter 105 2358949439393 := by
  decide +kernel
/-- Cell 18 at j = 1735: u = 93347 + 1735*524288 = 909733027, B = 524006223634, arrivals 147/166. -/
theorem cell18_arrivals :
    iter 147 524006223634 = 1 ∧ iter 166 4716056012705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524006223634 ↔ P 4716056012705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 524006223634 ≠ iter k 4716056012705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1735: u = 409824419 + 1735*452984832 = 786338507939, B = 452930980572946, arrivals 293/217. -/
theorem cell28_arrivals :
    iter 293 452930980572946 = 1 ∧ iter 217 4076378825156513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452930980572946 ↔ P 4076378825156513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 292, value 2. -/
theorem cell28_meet : iter 292 452930980572946 = iter 292 4076378825156513 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 1735: [0, 1, 2, 3, 4, 6, 7, 8, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1998802 ≠ iter k 17989217 ∧
    iter k 3998098 ≠ iter k 35982881 ∧
    iter k 7998994 ≠ iter k 71990945 ∧
    iter k 15996178 ≠ iter k 143965601 ∧
    iter k 31990546 ≠ iter k 287914913 ∧
    iter k 127975186 ≠ iter k 1151776673 ∧
    iter k 255856402 ≠ iter k 2302707617 ∧
    iter k 511913746 ≠ iter k 4607223713 ∧
    iter k 2046783250 ≠ iter k 18421049249 ∧
    iter k 32753610514 ≠ iter k 294782494625 ∧
    iter k 524006223634 ≠ iter k 4716056012705 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1735
