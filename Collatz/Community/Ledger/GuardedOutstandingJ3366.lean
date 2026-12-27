set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3366.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3366, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3366 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3366.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3366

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










/-- Cell 0 at j = 3366: u = 0 + 3366*2 = 6732, B = 3877714, arrivals 41/103. -/
theorem cell0_arrivals :
    iter 41 3877714 = 1 ∧ iter 103 34899425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3877714 ↔ P 34899425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 3877714 = iter 102 34899425 := by
  decide +kernel
/-- Cell 1 at j = 3366: u = 1 + 3366*4 = 13465, B = 7755922, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 7755922 = 1 ∧ iter 104 69803297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7755922 ↔ P 69803297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 664085. -/
theorem cell1_meet : iter 40 7755922 = iter 40 69803297 := by
  decide +kernel
/-- Cell 2 at j = 3366: u = 7 + 3366*8 = 26935, B = 15514642, arrivals 116/135. -/
theorem cell2_arrivals :
    iter 116 15514642 = 1 ∧ iter 135 139631777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15514642 ↔ P 139631777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15514642 ≠ iter k 139631777 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3366: u = 11 + 3366*16 = 53867, B = 31027474, arrivals 209/209. -/
theorem cell3_arrivals :
    iter 209 31027474 = 1 ∧ iter 209 279247265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31027474 ↔ P 279247265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 3422. -/
theorem cell3_meet : iter 113 31027474 = iter 113 279247265 := by
  decide +kernel
/-- Cell 4 at j = 3366: u = 19 + 3366*32 = 107731, B = 62053138, arrivals 183/183. -/
theorem cell4_arrivals :
    iter 183 62053138 = 1 ∧ iter 183 558478241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62053138 ↔ P 558478241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 2099027. -/
theorem cell4_meet : iter 35 62053138 = iter 35 558478241 := by
  decide +kernel
/-- Cell 5 at j = 3366: u = 3 + 3366*64 = 215427, B = 124086034, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 124086034 = 1 ∧ iter 108 1116774305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124086034 ↔ P 1116774305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 10481582. -/
theorem cell5_meet : iter 21 124086034 = iter 21 1116774305 := by
  decide +kernel
/-- Cell 6 at j = 3366: u = 99 + 3366*128 = 430947, B = 248225554, arrivals 74/158. -/
theorem cell6_arrivals :
    iter 74 248225554 = 1 ∧ iter 158 2234029985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248225554 ↔ P 2234029985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 248225554 = iter 157 2234029985 := by
  decide +kernel
/-- Cell 7 at j = 3366: u = 35 + 3366*256 = 861731, B = 496357138, arrivals 278/110. -/
theorem cell7_arrivals :
    iter 278 496357138 = 1 ∧ iter 110 4467214241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496357138 ↔ P 4467214241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 277, value 2. -/
theorem cell7_meet : iter 277 496357138 = iter 277 4467214241 := by
  decide +kernel
/-- Cell 8 at j = 3366: u = 419 + 3366*512 = 1723811, B = 992915218, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 992915218 = 1 ∧ iter 76 8936236961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992915218 ↔ P 8936236961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 414650. -/
theorem cell8_meet : iter 35 992915218 = iter 35 8936236961 := by
  decide +kernel
/-- Cell 9 at j = 3366: u = 675 + 3366*1024 = 3447459, B = 1985736466, arrivals 169/272. -/
theorem cell9_arrivals :
    iter 169 1985736466 = 1 ∧ iter 272 17871628193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1985736466 ↔ P 17871628193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1985736466 ≠ iter k 17871628193 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3366: u = 163 + 3366*2048 = 6893731, B = 3970789138, arrivals 132/151. -/
theorem cell10_arrivals :
    iter 132 3970789138 = 1 ∧ iter 151 35737102241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3970789138 ↔ P 35737102241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3970789138 ≠ iter k 35737102241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3366: u = 1187 + 3366*4096 = 13788323, B = 7942074130, arrivals 163/236. -/
theorem cell11_arrivals :
    iter 163 7942074130 = 1 ∧ iter 236 71478667169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7942074130 ↔ P 71478667169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7942074130 ≠ iter k 71478667169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3366: u = 7331 + 3366*8192 = 27581603, B = 15887003410, arrivals 115/218. -/
theorem cell12_arrivals :
    iter 115 15887003410 = 1 ∧ iter 218 142983030689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15887003410 ↔ P 142983030689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15887003410 ≠ iter k 142983030689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3366: u = 3235 + 3366*16384 = 55151779, B = 31767424786, arrivals 200/219. -/
theorem cell13_arrivals :
    iter 200 31767424786 = 1 ∧ iter 219 285906823073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31767424786 ↔ P 285906823073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31767424786 ≠ iter k 285906823073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3366: u = 11427 + 3366*32768 = 110308515, B = 63537704722, arrivals 117/193. -/
theorem cell14_arrivals :
    iter 117 63537704722 = 1 ∧ iter 193 571839342497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63537704722 ↔ P 571839342497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 63537704722 = iter 192 571839342497 := by
  decide +kernel
/-- Cell 16 at j = 3366: u = 27811 + 3366*131072 = 441216163, B = 254140509970, arrivals 119/138. -/
theorem cell16_arrivals :
    iter 119 254140509970 = 1 ∧ iter 138 2287264589729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254140509970 ↔ P 2287264589729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 254140509970 ≠ iter k 2287264589729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3366: u = 224419 + 3366*262144 = 882601123, B = 508378246930, arrivals 204/204. -/
theorem cell17_arrivals :
    iter 204 508378246930 = 1 ∧ iter 204 4575404222369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508378246930 ↔ P 4575404222369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 314. -/
theorem cell17_meet : iter 178 508378246930 = iter 178 4575404222369 := by
  decide +kernel
/-- Cell 18 at j = 3366: u = 93347 + 3366*524288 = 1764846755, B = 1016551730962, arrivals 281/281. -/
theorem cell18_arrivals :
    iter 281 1016551730962 = 1 ∧ iter 281 9148965578657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016551730962 ↔ P 9148965578657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 29612. -/
theorem cell18_meet : iter 155 1016551730962 = iter 155 9148965578657 := by
  decide +kernel
/-- Cell 28 at j = 3366: u = 409824419 + 3366*452984832 = 1525156768931, B = 878490298904338, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 878490298904338 = 1 ∧ iter 240 7906412690139041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878490298904338 ↔ P 7906412690139041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 17431403753. -/
theorem cell28_meet : iter 60 878490298904338 = iter 60 7906412690139041 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3366: [2, 9, 10, 11, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15514642 ≠ iter k 139631777 ∧
    iter k 1985736466 ≠ iter k 17871628193 ∧
    iter k 3970789138 ≠ iter k 35737102241 ∧
    iter k 7942074130 ≠ iter k 71478667169 ∧
    iter k 15887003410 ≠ iter k 142983030689 ∧
    iter k 31767424786 ≠ iter k 285906823073 ∧
    iter k 254140509970 ≠ iter k 2287264589729 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3366
