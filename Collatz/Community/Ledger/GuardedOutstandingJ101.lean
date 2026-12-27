set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 101.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 101, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 101 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 101.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ101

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










/-- Cell 0 at j = 101: u = 0 + 101*2 = 202, B = 116434, arrivals 55/174. -/
theorem cell0_arrivals :
    iter 55 116434 = 1 ∧ iter 174 1047905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116434 ↔ P 1047905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 116434 ≠ iter k 1047905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 101: u = 1 + 101*4 = 405, B = 233362, arrivals 64/156. -/
theorem cell1_arrivals :
    iter 64 233362 = 1 ∧ iter 156 2100257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233362 ↔ P 2100257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 233362 = iter 155 2100257 := by
  decide +kernel
/-- Cell 2 at j = 101: u = 7 + 101*8 = 815, B = 469522, arrivals 57/184. -/
theorem cell2_arrivals :
    iter 57 469522 = 1 ∧ iter 184 4225697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469522 ↔ P 4225697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 469522 ≠ iter k 4225697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 101: u = 11 + 101*16 = 1627, B = 937234, arrivals 104/177. -/
theorem cell3_arrivals :
    iter 104 937234 = 1 ∧ iter 177 8435105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937234 ↔ P 8435105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 937234 ≠ iter k 8435105 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 101: u = 19 + 101*32 = 3251, B = 1872658, arrivals 89/178. -/
theorem cell4_arrivals :
    iter 89 1872658 = 1 ∧ iter 178 16853921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1872658 ↔ P 16853921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1872658 ≠ iter k 16853921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 101: u = 3 + 101*64 = 6467, B = 3725074, arrivals 244/60. -/
theorem cell5_arrivals :
    iter 244 3725074 = 1 ∧ iter 60 33525665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3725074 ↔ P 33525665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 243, value 2. -/
theorem cell5_meet : iter 243 3725074 = iter 243 33525665 := by
  decide +kernel
/-- Cell 6 at j = 101: u = 99 + 101*128 = 13027, B = 7503634, arrivals 77/226. -/
theorem cell6_arrivals :
    iter 77 7503634 = 1 ∧ iter 226 67532705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7503634 ↔ P 67532705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 7503634 ≠ iter k 67532705 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 101: u = 35 + 101*256 = 25891, B = 14913298, arrivals 192/59. -/
theorem cell7_arrivals :
    iter 192 14913298 = 1 ∧ iter 59 134219681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14913298 ↔ P 134219681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 14913298 ≠ iter k 134219681 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 101: u = 419 + 101*512 = 52131, B = 30027538, arrivals 201/193. -/
theorem cell8_arrivals :
    iter 201 30027538 = 1 ∧ iter 193 270247841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30027538 ↔ P 270247841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 200, value 2. -/
theorem cell8_meet : iter 200 30027538 = iter 200 270247841 := by
  decide +kernel
/-- Cell 9 at j = 101: u = 675 + 101*1024 = 104099, B = 59961106, arrivals 80/80. -/
theorem cell9_arrivals :
    iter 80 59961106 = 1 ∧ iter 80 539649953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59961106 ↔ P 539649953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 1424513. -/
theorem cell9_meet : iter 26 59961106 = iter 26 539649953 := by
  decide +kernel
/-- Cell 10 at j = 101: u = 163 + 101*2048 = 207011, B = 119238418, arrivals 65/184. -/
theorem cell10_arrivals :
    iter 65 119238418 = 1 ∧ iter 184 1073145761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119238418 ↔ P 1073145761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 119238418 ≠ iter k 1073145761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 101: u = 1187 + 101*4096 = 414883, B = 238972690, arrivals 158/204. -/
theorem cell11_arrivals :
    iter 158 238972690 = 1 ∧ iter 204 2150754209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238972690 ↔ P 2150754209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 238972690 = iter 203 2150754209 := by
  decide +kernel
/-- Cell 12 at j = 101: u = 7331 + 101*8192 = 834723, B = 480800530, arrivals 97/151. -/
theorem cell12_arrivals :
    iter 97 480800530 = 1 ∧ iter 151 4327204769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480800530 ↔ P 4327204769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 480800530 = iter 150 4327204769 := by
  decide +kernel
/-- Cell 13 at j = 101: u = 3235 + 101*16384 = 1658019, B = 955019026, arrivals 84/133. -/
theorem cell13_arrivals :
    iter 84 955019026 = 1 ∧ iter 133 8595171233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955019026 ↔ P 8595171233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 955019026 ≠ iter k 8595171233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 101: u = 11427 + 101*32768 = 3320995, B = 1912893202, arrivals 207/272. -/
theorem cell14_arrivals :
    iter 207 1912893202 = 1 ∧ iter 272 17216038817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1912893202 ↔ P 17216038817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1912893202 ≠ iter k 17216038817 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 101: u = 27811 + 101*131072 = 13266083, B = 7641263890, arrivals 136/163. -/
theorem cell16_arrivals :
    iter 136 7641263890 = 1 ∧ iter 163 68771375009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7641263890 ↔ P 68771375009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 7641263890 ≠ iter k 68771375009 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 101: u = 224419 + 101*262144 = 26700963, B = 15379754770, arrivals 118/134. -/
theorem cell17_arrivals :
    iter 118 15379754770 = 1 ∧ iter 134 138417792929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15379754770 ↔ P 138417792929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 2. -/
theorem cell17_meet : iter 133 15379754770 = iter 133 138417792929 := by
  decide +kernel
/-- Cell 18 at j = 101: u = 93347 + 101*524288 = 53046435, B = 30554746642, arrivals 89/187. -/
theorem cell18_arrivals :
    iter 89 30554746642 = 1 ∧ iter 187 274992719777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30554746642 ↔ P 274992719777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 30554746642 = iter 186 274992719777 := by
  decide +kernel
/-- Cell 28 at j = 101: u = 409824419 + 101*452984832 = 46161292451, B = 26588904451858, arrivals 140/208. -/
theorem cell28_arrivals :
    iter 140 26588904451858 = 1 ∧ iter 208 239300140066721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26588904451858 ↔ P 239300140066721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 207, value 2. -/
theorem cell28_meet : iter 207 26588904451858 = iter 207 239300140066721 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 101: [0, 2, 3, 4, 6, 7, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 116434 ≠ iter k 1047905 ∧
    iter k 469522 ≠ iter k 4225697 ∧
    iter k 937234 ≠ iter k 8435105 ∧
    iter k 1872658 ≠ iter k 16853921 ∧
    iter k 7503634 ≠ iter k 67532705 ∧
    iter k 14913298 ≠ iter k 134219681 ∧
    iter k 119238418 ≠ iter k 1073145761 ∧
    iter k 955019026 ≠ iter k 8595171233 ∧
    iter k 1912893202 ≠ iter k 17216038817 ∧
    iter k 7641263890 ≠ iter k 68771375009 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ101
