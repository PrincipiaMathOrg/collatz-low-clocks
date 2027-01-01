set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3517.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3517, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3517 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3517.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3517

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










/-- Cell 0 at j = 3517: u = 0 + 3517*2 = 7034, B = 4051666, arrivals 122/95. -/
theorem cell0_arrivals :
    iter 122 4051666 = 1 ∧ iter 95 36464993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4051666 ↔ P 36464993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4051666 ≠ iter k 36464993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3517: u = 1 + 3517*4 = 14069, B = 8103826, arrivals 123/145. -/
theorem cell1_arrivals :
    iter 123 8103826 = 1 ∧ iter 145 72934433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8103826 ↔ P 72934433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 8103826 = iter 144 72934433 := by
  decide +kernel
/-- Cell 2 at j = 3517: u = 7 + 3517*8 = 28143, B = 16210450, arrivals 151/170. -/
theorem cell2_arrivals :
    iter 151 16210450 = 1 ∧ iter 170 145894049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16210450 ↔ P 145894049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16210450 ≠ iter k 145894049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3517: u = 11 + 3517*16 = 56283, B = 32419090, arrivals 79/163. -/
theorem cell3_arrivals :
    iter 79 32419090 = 1 ∧ iter 163 291771809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32419090 ↔ P 291771809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 32419090 = iter 162 291771809 := by
  decide +kernel
/-- Cell 4 at j = 3517: u = 19 + 3517*32 = 112563, B = 64836370, arrivals 134/126. -/
theorem cell4_arrivals :
    iter 134 64836370 = 1 ∧ iter 126 583527329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64836370 ↔ P 583527329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 64836370 = iter 133 583527329 := by
  decide +kernel
/-- Cell 5 at j = 3517: u = 3 + 3517*64 = 225091, B = 129652498, arrivals 203/203. -/
theorem cell5_arrivals :
    iter 203 129652498 = 1 ∧ iter 203 1166872481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129652498 ↔ P 1166872481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 35085275. -/
theorem cell5_meet : iter 32 129652498 = iter 32 1166872481 := by
  decide +kernel
/-- Cell 6 at j = 3517: u = 99 + 3517*128 = 450275, B = 259358482, arrivals 98/136. -/
theorem cell6_arrivals :
    iter 98 259358482 = 1 ∧ iter 136 2334226337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259358482 ↔ P 2334226337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 259358482 = iter 135 2334226337 := by
  decide +kernel
/-- Cell 7 at j = 3517: u = 35 + 3517*256 = 900387, B = 518622994, arrivals 240/240. -/
theorem cell7_arrivals :
    iter 240 518622994 = 1 ∧ iter 240 4667606945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518622994 ↔ P 4667606945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 10952057. -/
theorem cell7_meet : iter 23 518622994 = iter 23 4667606945 := by
  decide +kernel
/-- Cell 8 at j = 3517: u = 419 + 3517*512 = 1801123, B = 1037446930, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1037446930 = 1 ∧ iter 176 9337022369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037446930 ↔ P 9337022369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 57, value 1482158. -/
theorem cell8_meet : iter 57 1037446930 = iter 57 9337022369 := by
  decide +kernel
/-- Cell 9 at j = 3517: u = 675 + 3517*1024 = 3602083, B = 2074799890, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 2074799890 = 1 ∧ iter 101 18673199009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2074799890 ↔ P 18673199009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 69, value 19541. -/
theorem cell9_meet : iter 69 2074799890 = iter 69 18673199009 := by
  decide +kernel
/-- Cell 10 at j = 3517: u = 163 + 3517*2048 = 7202979, B = 4148915986, arrivals 121/243. -/
theorem cell10_arrivals :
    iter 121 4148915986 = 1 ∧ iter 243 37340243873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4148915986 ↔ P 37340243873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 242, value 2. -/
theorem cell10_meet : iter 242 4148915986 = iter 242 37340243873 := by
  decide +kernel
/-- Cell 11 at j = 3517: u = 1187 + 3517*4096 = 14406819, B = 8298327826, arrivals 155/133. -/
theorem cell11_arrivals :
    iter 155 8298327826 = 1 ∧ iter 133 74684950433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8298327826 ↔ P 74684950433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 8298327826 = iter 154 74684950433 := by
  decide +kernel
/-- Cell 12 at j = 3517: u = 7331 + 3517*8192 = 28818595, B = 16599510802, arrivals 180/180. -/
theorem cell12_arrivals :
    iter 180 16599510802 = 1 ∧ iter 180 149395597217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16599510802 ↔ P 149395597217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 72, value 4748357. -/
theorem cell12_meet : iter 72 16599510802 = iter 72 149395597217 := by
  decide +kernel
/-- Cell 13 at j = 3517: u = 3235 + 3517*16384 = 57625763, B = 33192439570, arrivals 157/143. -/
theorem cell13_arrivals :
    iter 157 33192439570 = 1 ∧ iter 143 298731956129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33192439570 ↔ P 298731956129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 2. -/
theorem cell13_meet : iter 156 33192439570 = iter 156 298731956129 := by
  decide +kernel
/-- Cell 14 at j = 3517: u = 11427 + 3517*32768 = 115256483, B = 66387734290, arrivals 247/174. -/
theorem cell14_arrivals :
    iter 247 66387734290 = 1 ∧ iter 174 597489608609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66387734290 ↔ P 597489608609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66387734290 ≠ iter k 597489608609 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3517: u = 27811 + 3517*131072 = 461008035, B = 265540628242, arrivals 111/192. -/
theorem cell16_arrivals :
    iter 111 265540628242 = 1 ∧ iter 192 2389865654177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265540628242 ↔ P 2389865654177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 265540628242 ≠ iter k 2389865654177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3517: u = 224419 + 3517*262144 = 922184867, B = 531178483474, arrivals 185/185. -/
theorem cell17_arrivals :
    iter 185 531178483474 = 1 ∧ iter 185 4780606351265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531178483474 ↔ P 4780606351265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 96, value 19808. -/
theorem cell17_meet : iter 96 531178483474 = iter 96 4780606351265 := by
  decide +kernel
/-- Cell 18 at j = 3517: u = 93347 + 3517*524288 = 1844014243, B = 1062152204050, arrivals 148/162. -/
theorem cell18_arrivals :
    iter 148 1062152204050 = 1 ∧ iter 162 9559369836449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062152204050 ↔ P 9559369836449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 1062152204050 = iter 161 9559369836449 := by
  decide +kernel
/-- Cell 28 at j = 3517: u = 409824419 + 3517*452984832 = 1593557478563, B = 917889107652370, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 917889107652370 = 1 ∧ iter 199 8261001968871329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917889107652370 ↔ P 8261001968871329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 7195327535. -/
theorem cell28_meet : iter 55 917889107652370 = iter 55 8261001968871329 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3517: [0, 2, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4051666 ≠ iter k 36464993 ∧
    iter k 16210450 ≠ iter k 145894049 ∧
    iter k 66387734290 ≠ iter k 597489608609 ∧
    iter k 265540628242 ≠ iter k 2389865654177 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3517
