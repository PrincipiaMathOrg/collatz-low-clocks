set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2466.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2466, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2466 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2466.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2466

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










/-- Cell 0 at j = 2466: u = 0 + 2466*2 = 4932, B = 2840914, arrivals 69/150. -/
theorem cell0_arrivals :
    iter 69 2840914 = 1 ∧ iter 150 25568225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2840914 ↔ P 25568225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2840914 ≠ iter k 25568225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2466: u = 1 + 2466*4 = 9865, B = 5682322, arrivals 70/48. -/
theorem cell1_arrivals :
    iter 70 5682322 = 1 ∧ iter 48 51140897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5682322 ↔ P 51140897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 69, value 2. -/
theorem cell1_meet : iter 69 5682322 = iter 69 51140897 := by
  decide +kernel
/-- Cell 2 at j = 2466: u = 7 + 2466*8 = 19735, B = 11367442, arrivals 76/87. -/
theorem cell2_arrivals :
    iter 76 11367442 = 1 ∧ iter 87 102306977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11367442 ↔ P 102306977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11367442 ≠ iter k 102306977 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2466: u = 11 + 2466*16 = 39467, B = 22733074, arrivals 104/180. -/
theorem cell3_arrivals :
    iter 104 22733074 = 1 ∧ iter 180 204597665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22733074 ↔ P 204597665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 22733074 = iter 179 204597665 := by
  decide +kernel
/-- Cell 4 at j = 2466: u = 19 + 2466*32 = 78931, B = 45464338, arrivals 116/73. -/
theorem cell4_arrivals :
    iter 116 45464338 = 1 ∧ iter 73 409179041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45464338 ↔ P 409179041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45464338 ≠ iter k 409179041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2466: u = 3 + 2466*64 = 157827, B = 90908434, arrivals 158/158. -/
theorem cell5_arrivals :
    iter 158 90908434 = 1 ∧ iter 158 818175905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90908434 ↔ P 818175905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 17277887. -/
theorem cell5_meet : iter 23 90908434 = iter 23 818175905 := by
  decide +kernel
/-- Cell 6 at j = 2466: u = 99 + 2466*128 = 315747, B = 181870354, arrivals 107/183. -/
theorem cell6_arrivals :
    iter 107 181870354 = 1 ∧ iter 183 1636833185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181870354 ↔ P 1636833185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 181870354 = iter 182 1636833185 := by
  decide +kernel
/-- Cell 7 at j = 2466: u = 35 + 2466*256 = 631331, B = 363646738, arrivals 203/100. -/
theorem cell7_arrivals :
    iter 203 363646738 = 1 ∧ iter 100 3272820641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363646738 ↔ P 3272820641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 363646738 ≠ iter k 3272820641 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2466: u = 419 + 2466*512 = 1263011, B = 727494418, arrivals 120/139. -/
theorem cell8_arrivals :
    iter 120 727494418 = 1 ∧ iter 139 6547449761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727494418 ↔ P 6547449761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 727494418 ≠ iter k 6547449761 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2466: u = 675 + 2466*1024 = 2525859, B = 1454894866, arrivals 110/121. -/
theorem cell9_arrivals :
    iter 110 1454894866 = 1 ∧ iter 121 13094053793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1454894866 ↔ P 13094053793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1454894866 ≠ iter k 13094053793 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2466: u = 163 + 2466*2048 = 5050531, B = 2909105938, arrivals 79/179. -/
theorem cell10_arrivals :
    iter 79 2909105938 = 1 ∧ iter 179 26181953441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2909105938 ↔ P 26181953441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2909105938 = iter 178 26181953441 := by
  decide +kernel
/-- Cell 11 at j = 2466: u = 1187 + 2466*4096 = 10101923, B = 5818707730, arrivals 253/112. -/
theorem cell11_arrivals :
    iter 253 5818707730 = 1 ∧ iter 112 52368369569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5818707730 ↔ P 52368369569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5818707730 ≠ iter k 52368369569 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2466: u = 7331 + 2466*8192 = 20208803, B = 11640270610, arrivals 181/189. -/
theorem cell12_arrivals :
    iter 181 11640270610 = 1 ∧ iter 189 104762435489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11640270610 ↔ P 104762435489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11640270610 = iter 188 104762435489 := by
  decide +kernel
/-- Cell 13 at j = 2466: u = 3235 + 2466*16384 = 40406179, B = 23273959186, arrivals 201/163. -/
theorem cell13_arrivals :
    iter 201 23273959186 = 1 ∧ iter 163 209465632673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23273959186 ↔ P 209465632673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 23273959186 = iter 200 209465632673 := by
  decide +kernel
/-- Cell 14 at j = 2466: u = 11427 + 2466*32768 = 80817315, B = 46550773522, arrivals 115/172. -/
theorem cell14_arrivals :
    iter 115 46550773522 = 1 ∧ iter 172 418956961697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46550773522 ↔ P 418956961697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46550773522 ≠ iter k 418956961697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2466: u = 27811 + 2466*131072 = 323251363, B = 186192785170, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 186192785170 = 1 ∧ iter 185 1675735066529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186192785170 ↔ P 1675735066529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 7085481419. -/
theorem cell16_meet : iter 38 186192785170 = iter 38 1675735066529 := by
  decide +kernel
/-- Cell 17 at j = 2466: u = 224419 + 2466*262144 = 646671523, B = 372482797330, arrivals 118/194. -/
theorem cell17_arrivals :
    iter 118 372482797330 = 1 ∧ iter 194 3352345175969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372482797330 ↔ P 3352345175969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 372482797330 = iter 193 3352345175969 := by
  decide +kernel
/-- Cell 18 at j = 2466: u = 93347 + 2466*524288 = 1292987555, B = 744760831762, arrivals 168/241. -/
theorem cell18_arrivals :
    iter 168 744760831762 = 1 ∧ iter 241 6702847485857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744760831762 ↔ P 6702847485857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 744760831762 ≠ iter k 6702847485857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2466: u = 409824419 + 2466*452984832 = 1117470420131, B = 643662961995538, arrivals 284/135. -/
theorem cell28_arrivals :
    iter 284 643662961995538 = 1 ∧ iter 135 5792966657959841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643662961995538 ↔ P 5792966657959841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 643662961995538 ≠ iter k 5792966657959841 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2466: [0, 2, 4, 7, 8, 9, 11, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2840914 ≠ iter k 25568225 ∧
    iter k 11367442 ≠ iter k 102306977 ∧
    iter k 45464338 ≠ iter k 409179041 ∧
    iter k 363646738 ≠ iter k 3272820641 ∧
    iter k 727494418 ≠ iter k 6547449761 ∧
    iter k 1454894866 ≠ iter k 13094053793 ∧
    iter k 5818707730 ≠ iter k 52368369569 ∧
    iter k 46550773522 ≠ iter k 418956961697 ∧
    iter k 744760831762 ≠ iter k 6702847485857 ∧
    iter k 643662961995538 ≠ iter k 5792966657959841 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2466
