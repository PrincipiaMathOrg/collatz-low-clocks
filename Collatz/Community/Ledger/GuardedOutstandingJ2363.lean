set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2363.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2363, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2363 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2363.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2363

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










/-- Cell 0 at j = 2363: u = 0 + 2363*2 = 4726, B = 2722258, arrivals 123/131. -/
theorem cell0_arrivals :
    iter 123 2722258 = 1 ∧ iter 131 24500321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2722258 ↔ P 24500321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 2722258 = iter 130 24500321 := by
  decide +kernel
/-- Cell 1 at j = 2363: u = 1 + 2363*4 = 9453, B = 5445010, arrivals 51/78. -/
theorem cell1_arrivals :
    iter 51 5445010 = 1 ∧ iter 78 49005089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5445010 ↔ P 49005089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5445010 ≠ iter k 49005089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2363: u = 7 + 2363*8 = 18911, B = 10892818, arrivals 114/133. -/
theorem cell2_arrivals :
    iter 114 10892818 = 1 ∧ iter 133 98035361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10892818 ↔ P 98035361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10892818 ≠ iter k 98035361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2363: u = 11 + 2363*16 = 37819, B = 21783826, arrivals 153/126. -/
theorem cell3_arrivals :
    iter 153 21783826 = 1 ∧ iter 126 196054433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21783826 ↔ P 196054433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21783826 ≠ iter k 196054433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2363: u = 19 + 2363*32 = 75635, B = 43565842, arrivals 154/135. -/
theorem cell4_arrivals :
    iter 154 43565842 = 1 ∧ iter 135 392092577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43565842 ↔ P 392092577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43565842 ≠ iter k 392092577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2363: u = 3 + 2363*64 = 151235, B = 87111442, arrivals 239/163. -/
theorem cell5_arrivals :
    iter 239 87111442 = 1 ∧ iter 163 784002977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87111442 ↔ P 784002977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 238, value 2. -/
theorem cell5_meet : iter 238 87111442 = iter 238 784002977 := by
  decide +kernel
/-- Cell 6 at j = 2363: u = 99 + 2363*128 = 302563, B = 174276370, arrivals 232/118. -/
theorem cell6_arrivals :
    iter 232 174276370 = 1 ∧ iter 118 1568487329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174276370 ↔ P 1568487329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 231, value 2. -/
theorem cell6_meet : iter 231 174276370 = iter 231 1568487329 := by
  decide +kernel
/-- Cell 7 at j = 2363: u = 35 + 2363*256 = 604963, B = 348458770, arrivals 203/103. -/
theorem cell7_arrivals :
    iter 203 348458770 = 1 ∧ iter 103 3136128929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348458770 ↔ P 3136128929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 202, value 2. -/
theorem cell7_meet : iter 202 348458770 = iter 202 3136128929 := by
  decide +kernel
/-- Cell 8 at j = 2363: u = 419 + 2363*512 = 1210275, B = 697118482, arrivals 131/158. -/
theorem cell8_arrivals :
    iter 131 697118482 = 1 ∧ iter 158 6274066337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697118482 ↔ P 6274066337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 697118482 ≠ iter k 6274066337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2363: u = 675 + 2363*1024 = 2420387, B = 1394142994, arrivals 197/197. -/
theorem cell9_arrivals :
    iter 197 1394142994 = 1 ∧ iter 197 12547286945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1394142994 ↔ P 12547286945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 90, value 9983. -/
theorem cell9_meet : iter 90 1394142994 = iter 90 12547286945 := by
  decide +kernel
/-- Cell 10 at j = 2363: u = 163 + 2363*2048 = 4839587, B = 2787602194, arrivals 133/95. -/
theorem cell10_arrivals :
    iter 133 2787602194 = 1 ∧ iter 95 25088419745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2787602194 ↔ P 25088419745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 2787602194 = iter 132 25088419745 := by
  decide +kernel
/-- Cell 11 at j = 2363: u = 1187 + 2363*4096 = 9680035, B = 5575700242, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 5575700242 = 1 ∧ iter 142 50181302177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5575700242 ↔ P 50181302177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 95, value 101045. -/
theorem cell11_meet : iter 95 5575700242 = iter 95 50181302177 := by
  decide +kernel
/-- Cell 12 at j = 2363: u = 7331 + 2363*8192 = 19365027, B = 11154255634, arrivals 181/181. -/
theorem cell12_arrivals :
    iter 181 11154255634 = 1 ∧ iter 181 100388300705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11154255634 ↔ P 100388300705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 42, value 26529383. -/
theorem cell12_meet : iter 42 11154255634 = iter 42 100388300705 := by
  decide +kernel
/-- Cell 13 at j = 2363: u = 3235 + 2363*16384 = 38718627, B = 22301929234, arrivals 144/163. -/
theorem cell13_arrivals :
    iter 144 22301929234 = 1 ∧ iter 163 200717363105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22301929234 ↔ P 200717363105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22301929234 ≠ iter k 200717363105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2363: u = 11427 + 2363*32768 = 77442211, B = 44606713618, arrivals 145/229. -/
theorem cell14_arrivals :
    iter 145 44606713618 = 1 ∧ iter 229 401460422561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44606713618 ↔ P 401460422561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 228, value 2. -/
theorem cell14_meet : iter 228 44606713618 = iter 228 401460422561 := by
  decide +kernel
/-- Cell 16 at j = 2363: u = 27811 + 2363*131072 = 309750947, B = 178416545554, arrivals 250/250. -/
theorem cell16_arrivals :
    iter 250 178416545554 = 1 ∧ iter 250 1605748909985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178416545554 ↔ P 1605748909985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 353224082. -/
theorem cell16_meet : iter 28 178416545554 = iter 28 1605748909985 := by
  decide +kernel
/-- Cell 17 at j = 2363: u = 224419 + 2363*262144 = 619670691, B = 356930318098, arrivals 148/148. -/
theorem cell17_arrivals :
    iter 148 356930318098 = 1 ∧ iter 148 3212372862881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356930318098 ↔ P 3212372862881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 97, value 1617104. -/
theorem cell17_meet : iter 97 356930318098 = iter 97 3212372862881 := by
  decide +kernel
/-- Cell 18 at j = 2363: u = 93347 + 2363*524288 = 1238985891, B = 713655873298, arrivals 95/176. -/
theorem cell18_arrivals :
    iter 95 713655873298 = 1 ∧ iter 176 6422902859681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713655873298 ↔ P 6422902859681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 713655873298 ≠ iter k 6422902859681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2363: u = 409824419 + 2363*452984832 = 1070812982435, B = 616788277882642, arrivals 322/257. -/
theorem cell28_arrivals :
    iter 322 616788277882642 = 1 ∧ iter 257 5551094500943777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616788277882642 ↔ P 5551094500943777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 616788277882642 ≠ iter k 5551094500943777 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2363: [1, 2, 3, 4, 8, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5445010 ≠ iter k 49005089 ∧
    iter k 10892818 ≠ iter k 98035361 ∧
    iter k 21783826 ≠ iter k 196054433 ∧
    iter k 43565842 ≠ iter k 392092577 ∧
    iter k 697118482 ≠ iter k 6274066337 ∧
    iter k 22301929234 ≠ iter k 200717363105 ∧
    iter k 713655873298 ≠ iter k 6422902859681 ∧
    iter k 616788277882642 ≠ iter k 5551094500943777 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2363
