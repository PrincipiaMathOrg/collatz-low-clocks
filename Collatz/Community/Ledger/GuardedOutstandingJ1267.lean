set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1267.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1267, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1267 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1267.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1267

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










/-- Cell 0 at j = 1267: u = 0 + 1267*2 = 2534, B = 1459666, arrivals 111/111. -/
theorem cell0_arrivals :
    iter 111 1459666 = 1 ∧ iter 111 13136993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1459666 ↔ P 13136993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 35, value 49376. -/
theorem cell0_meet : iter 35 1459666 = iter 35 13136993 := by
  decide +kernel
/-- Cell 1 at j = 1267: u = 1 + 1267*4 = 5069, B = 2919826, arrivals 74/112. -/
theorem cell1_arrivals :
    iter 74 2919826 = 1 ∧ iter 112 26278433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2919826 ↔ P 26278433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 2919826 = iter 111 26278433 := by
  decide +kernel
/-- Cell 2 at j = 1267: u = 7 + 1267*8 = 10143, B = 5842450, arrivals 132/102. -/
theorem cell2_arrivals :
    iter 132 5842450 = 1 ∧ iter 102 52582049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5842450 ↔ P 52582049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 5842450 = iter 131 52582049 := by
  decide +kernel
/-- Cell 3 at j = 1267: u = 11 + 1267*16 = 20283, B = 11683090, arrivals 117/133. -/
theorem cell3_arrivals :
    iter 117 11683090 = 1 ∧ iter 133 105147809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11683090 ↔ P 105147809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 11683090 = iter 132 105147809 := by
  decide +kernel
/-- Cell 4 at j = 1267: u = 19 + 1267*32 = 40563, B = 23364370, arrivals 104/118. -/
theorem cell4_arrivals :
    iter 104 23364370 = 1 ∧ iter 118 210279329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23364370 ↔ P 210279329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 23364370 = iter 117 210279329 := by
  decide +kernel
/-- Cell 5 at j = 1267: u = 3 + 1267*64 = 81091, B = 46708498, arrivals 124/189. -/
theorem cell5_arrivals :
    iter 124 46708498 = 1 ∧ iter 189 420376481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46708498 ↔ P 420376481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46708498 ≠ iter k 420376481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1267: u = 99 + 1267*128 = 162275, B = 93470482, arrivals 144/136. -/
theorem cell6_arrivals :
    iter 144 93470482 = 1 ∧ iter 136 841234337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93470482 ↔ P 841234337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 93470482 = iter 143 841234337 := by
  decide +kernel
/-- Cell 7 at j = 1267: u = 35 + 1267*256 = 324387, B = 186846994, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 186846994 = 1 ∧ iter 156 1681622945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186846994 ↔ P 1681622945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 63132068. -/
theorem cell7_meet : iter 19 186846994 = iter 19 1681622945 := by
  decide +kernel
/-- Cell 8 at j = 1267: u = 419 + 1267*512 = 649123, B = 373894930, arrivals 146/108. -/
theorem cell8_arrivals :
    iter 146 373894930 = 1 ∧ iter 108 3365054369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373894930 ↔ P 3365054369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 373894930 = iter 145 3365054369 := by
  decide +kernel
/-- Cell 9 at j = 1267: u = 675 + 1267*1024 = 1298083, B = 747695890, arrivals 128/250. -/
theorem cell9_arrivals :
    iter 128 747695890 = 1 ∧ iter 250 6729263009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747695890 ↔ P 6729263009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 249, value 2. -/
theorem cell9_meet : iter 249 747695890 = iter 249 6729263009 := by
  decide +kernel
/-- Cell 10 at j = 1267: u = 163 + 1267*2048 = 2594979, B = 1494707986, arrivals 167/140. -/
theorem cell10_arrivals :
    iter 167 1494707986 = 1 ∧ iter 140 13452371873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1494707986 ↔ P 13452371873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1494707986 ≠ iter k 13452371873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1267: u = 1187 + 1267*4096 = 5190819, B = 2989911826, arrivals 214/141. -/
theorem cell11_arrivals :
    iter 214 2989911826 = 1 ∧ iter 141 26909206433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2989911826 ↔ P 26909206433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2989911826 ≠ iter k 26909206433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1267: u = 7331 + 1267*8192 = 10386595, B = 5982678802, arrivals 112/310. -/
theorem cell12_arrivals :
    iter 112 5982678802 = 1 ∧ iter 310 53844109217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5982678802 ↔ P 53844109217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 309, value 2. -/
theorem cell12_meet : iter 309 5982678802 = iter 309 53844109217 := by
  decide +kernel
/-- Cell 13 at j = 1267: u = 3235 + 1267*16384 = 20761763, B = 11958775570, arrivals 216/216. -/
theorem cell13_arrivals :
    iter 216 11958775570 = 1 ∧ iter 216 107628980129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11958775570 ↔ P 107628980129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 123, value 3863. -/
theorem cell13_meet : iter 123 11958775570 = iter 123 107628980129 := by
  decide +kernel
/-- Cell 14 at j = 1267: u = 11427 + 1267*32768 = 41528483, B = 23920406290, arrivals 152/217. -/
theorem cell14_arrivals :
    iter 152 23920406290 = 1 ∧ iter 217 215283656609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23920406290 ↔ P 215283656609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23920406290 ≠ iter k 215283656609 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1267: u = 27811 + 1267*131072 = 166096035, B = 95671316242, arrivals 230/146. -/
theorem cell16_arrivals :
    iter 230 95671316242 = 1 ∧ iter 146 861041846177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95671316242 ↔ P 861041846177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 229, value 2. -/
theorem cell16_meet : iter 229 95671316242 = iter 229 861041846177 := by
  decide +kernel
/-- Cell 17 at j = 1267: u = 224419 + 1267*262144 = 332360867, B = 191439859474, arrivals 166/258. -/
theorem cell17_arrivals :
    iter 166 191439859474 = 1 ∧ iter 258 1722958735265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191439859474 ↔ P 1722958735265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 191439859474 = iter 257 1722958735265 := by
  decide +kernel
/-- Cell 18 at j = 1267: u = 93347 + 1267*524288 = 664366243, B = 382674956050, arrivals 216/221. -/
theorem cell18_arrivals :
    iter 216 382674956050 = 1 ∧ iter 221 3444074604449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382674956050 ↔ P 3444074604449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 382674956050 ≠ iter k 3444074604449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1267: u = 409824419 + 1267*452984832 = 574341606563, B = 330820765380370, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 330820765380370 = 1 ∧ iter 221 2977386888423329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330820765380370 ↔ P 2977386888423329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 138, value 7129559. -/
theorem cell28_meet : iter 138 330820765380370 = iter 138 2977386888423329 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1267: [5, 10, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 46708498 ≠ iter k 420376481 ∧
    iter k 1494707986 ≠ iter k 13452371873 ∧
    iter k 2989911826 ≠ iter k 26909206433 ∧
    iter k 23920406290 ≠ iter k 215283656609 ∧
    iter k 382674956050 ≠ iter k 3444074604449 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1267
