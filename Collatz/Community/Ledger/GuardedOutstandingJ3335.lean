set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3335.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3335, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3335 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3335.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3335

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










/-- Cell 0 at j = 3335: u = 0 + 3335*2 = 6670, B = 3842002, arrivals 122/84. -/
theorem cell0_arrivals :
    iter 122 3842002 = 1 ∧ iter 84 34578017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3842002 ↔ P 34578017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3842002 = iter 121 34578017 := by
  decide +kernel
/-- Cell 1 at j = 3335: u = 1 + 3335*4 = 13341, B = 7684498, arrivals 134/69. -/
theorem cell1_arrivals :
    iter 134 7684498 = 1 ∧ iter 69 69160481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7684498 ↔ P 69160481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7684498 ≠ iter k 69160481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3335: u = 7 + 3335*8 = 26687, B = 15371794, arrivals 89/254. -/
theorem cell2_arrivals :
    iter 89 15371794 = 1 ∧ iter 254 138346145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15371794 ↔ P 138346145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15371794 ≠ iter k 138346145 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3335: u = 11 + 3335*16 = 53371, B = 30741778, arrivals 106/293. -/
theorem cell3_arrivals :
    iter 106 30741778 = 1 ∧ iter 293 276676001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30741778 ↔ P 276676001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30741778 ≠ iter k 276676001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3335: u = 19 + 3335*32 = 106739, B = 61481746, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 61481746 = 1 ∧ iter 156 553335713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61481746 ↔ P 553335713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 91, value 1982. -/
theorem cell4_meet : iter 91 61481746 = iter 91 553335713 := by
  decide +kernel
/-- Cell 5 at j = 3335: u = 3 + 3335*64 = 213443, B = 122943250, arrivals 146/157. -/
theorem cell5_arrivals :
    iter 146 122943250 = 1 ∧ iter 157 1106489249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122943250 ↔ P 1106489249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122943250 ≠ iter k 1106489249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3335: u = 99 + 3335*128 = 426979, B = 245939986, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 245939986 = 1 ∧ iter 139 2213459873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245939986 ↔ P 2213459873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 15580964. -/
theorem cell6_meet : iter 23 245939986 = iter 23 2213459873 := by
  decide +kernel
/-- Cell 7 at j = 3335: u = 35 + 3335*256 = 853795, B = 491786002, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 491786002 = 1 ∧ iter 159 4426074017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491786002 ↔ P 4426074017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 23366981. -/
theorem cell7_meet : iter 25 491786002 = iter 25 4426074017 := by
  decide +kernel
/-- Cell 8 at j = 3335: u = 419 + 3335*512 = 1707939, B = 983772946, arrivals 141/160. -/
theorem cell8_arrivals :
    iter 141 983772946 = 1 ∧ iter 160 8853956513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983772946 ↔ P 8853956513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 983772946 ≠ iter k 8853956513 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3335: u = 675 + 3335*1024 = 3415715, B = 1967451922, arrivals 85/85. -/
theorem cell9_arrivals :
    iter 85 1967451922 = 1 ∧ iter 85 17707067297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1967451922 ↔ P 17707067297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 7790213. -/
theorem cell9_meet : iter 27 1967451922 = iter 27 17707067297 := by
  decide +kernel
/-- Cell 10 at j = 3335: u = 163 + 3335*2048 = 6830243, B = 3934220050, arrivals 94/230. -/
theorem cell10_arrivals :
    iter 94 3934220050 = 1 ∧ iter 230 35407980449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3934220050 ↔ P 35407980449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 229, value 2. -/
theorem cell10_meet : iter 229 3934220050 = iter 229 35407980449 := by
  decide +kernel
/-- Cell 11 at j = 3335: u = 1187 + 3335*4096 = 13661347, B = 7868935954, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 7868935954 = 1 ∧ iter 133 70820423585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7868935954 ↔ P 70820423585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 52578110. -/
theorem cell11_meet : iter 31 7868935954 = iter 31 70820423585 := by
  decide +kernel
/-- Cell 12 at j = 3335: u = 7331 + 3335*8192 = 27327651, B = 15740727058, arrivals 264/302. -/
theorem cell12_arrivals :
    iter 264 15740727058 = 1 ∧ iter 302 141666543521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15740727058 ↔ P 141666543521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 301, value 2. -/
theorem cell12_meet : iter 301 15740727058 = iter 301 141666543521 := by
  decide +kernel
/-- Cell 13 at j = 3335: u = 3235 + 3335*16384 = 54643875, B = 31474872082, arrivals 135/97. -/
theorem cell13_arrivals :
    iter 135 31474872082 = 1 ∧ iter 97 283273848737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31474872082 ↔ P 283273848737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 2. -/
theorem cell13_meet : iter 134 31474872082 = iter 134 283273848737 := by
  decide +kernel
/-- Cell 14 at j = 3335: u = 11427 + 3335*32768 = 109292707, B = 62952599314, arrivals 204/204. -/
theorem cell14_arrivals :
    iter 204 62952599314 = 1 ∧ iter 204 566573393825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62952599314 ↔ P 566573393825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 171, value 14870. -/
theorem cell14_meet : iter 171 62952599314 = iter 171 566573393825 := by
  decide +kernel
/-- Cell 16 at j = 3335: u = 27811 + 3335*131072 = 437152931, B = 251800088338, arrivals 279/138. -/
theorem cell16_arrivals :
    iter 279 251800088338 = 1 ∧ iter 138 2266200795041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251800088338 ↔ P 2266200795041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 251800088338 ≠ iter k 2266200795041 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3335: u = 224419 + 3335*262144 = 874474659, B = 503697403666, arrivals 139/269. -/
theorem cell17_arrivals :
    iter 139 503697403666 = 1 ∧ iter 269 4533276632993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503697403666 ↔ P 4533276632993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 268, value 2. -/
theorem cell17_meet : iter 268 503697403666 = iter 268 4533276632993 := by
  decide +kernel
/-- Cell 18 at j = 3335: u = 93347 + 3335*524288 = 1748593827, B = 1007190044434, arrivals 102/159. -/
theorem cell18_arrivals :
    iter 102 1007190044434 = 1 ∧ iter 159 9064710399905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007190044434 ↔ P 9064710399905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1007190044434 ≠ iter k 9064710399905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3335: u = 409824419 + 3335*452984832 = 1511114239139, B = 870401801744146, arrivals 191/183. -/
theorem cell28_arrivals :
    iter 191 870401801744146 = 1 ∧ iter 183 7833616215697313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870401801744146 ↔ P 7833616215697313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 870401801744146 = iter 190 7833616215697313 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3335: [1, 2, 3, 5, 8, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7684498 ≠ iter k 69160481 ∧
    iter k 15371794 ≠ iter k 138346145 ∧
    iter k 30741778 ≠ iter k 276676001 ∧
    iter k 122943250 ≠ iter k 1106489249 ∧
    iter k 983772946 ≠ iter k 8853956513 ∧
    iter k 251800088338 ≠ iter k 2266200795041 ∧
    iter k 1007190044434 ≠ iter k 9064710399905 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3335
