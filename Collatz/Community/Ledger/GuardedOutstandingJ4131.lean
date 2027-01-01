set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4131.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4131, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4131 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4131.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4131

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










/-- Cell 0 at j = 4131: u = 0 + 4131*2 = 8262, B = 4758994, arrivals 70/135. -/
theorem cell0_arrivals :
    iter 70 4758994 = 1 ∧ iter 135 42830945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4758994 ↔ P 42830945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4758994 ≠ iter k 42830945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4131: u = 1 + 4131*4 = 16525, B = 9518482, arrivals 71/71. -/
theorem cell1_arrivals :
    iter 71 9518482 = 1 ∧ iter 71 85666337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9518482 ↔ P 85666337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 201008. -/
theorem cell1_meet : iter 23 9518482 = iter 23 85666337 := by
  decide +kernel
/-- Cell 2 at j = 4131: u = 7 + 4131*8 = 33055, B = 19039762, arrivals 118/91. -/
theorem cell2_arrivals :
    iter 118 19039762 = 1 ∧ iter 91 171357857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19039762 ↔ P 171357857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19039762 ≠ iter k 171357857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4131: u = 11 + 4131*16 = 66107, B = 38077714, arrivals 119/119. -/
theorem cell3_arrivals :
    iter 119 38077714 = 1 ∧ iter 119 342699425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38077714 ↔ P 342699425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 95, value 692. -/
theorem cell3_meet : iter 95 38077714 = iter 95 342699425 := by
  decide +kernel
/-- Cell 4 at j = 4131: u = 19 + 4131*32 = 132211, B = 76153618, arrivals 104/120. -/
theorem cell4_arrivals :
    iter 104 76153618 = 1 ∧ iter 120 685382561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76153618 ↔ P 685382561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 76153618 = iter 119 685382561 := by
  decide +kernel
/-- Cell 5 at j = 4131: u = 3 + 4131*64 = 264387, B = 152286994, arrivals 140/197. -/
theorem cell5_arrivals :
    iter 140 152286994 = 1 ∧ iter 197 1370582945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152286994 ↔ P 1370582945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 152286994 ≠ iter k 1370582945 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4131: u = 99 + 4131*128 = 528867, B = 304627474, arrivals 160/198. -/
theorem cell6_arrivals :
    iter 160 304627474 = 1 ∧ iter 198 2741647265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304627474 ↔ P 2741647265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 304627474 = iter 197 2741647265 := by
  decide +kernel
/-- Cell 7 at j = 4131: u = 35 + 4131*256 = 1057571, B = 609160978, arrivals 142/123. -/
theorem cell7_arrivals :
    iter 142 609160978 = 1 ∧ iter 123 5482448801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609160978 ↔ P 5482448801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 609160978 ≠ iter k 5482448801 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4131: u = 419 + 4131*512 = 2115491, B = 1218522898, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 1218522898 = 1 ∧ iter 97 10966706081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218522898 ↔ P 10966706081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 64, value 13601. -/
theorem cell8_meet : iter 64 1218522898 = iter 64 10966706081 := by
  decide +kernel
/-- Cell 9 at j = 4131: u = 675 + 4131*1024 = 4230819, B = 2436951826, arrivals 201/125. -/
theorem cell9_arrivals :
    iter 201 2436951826 = 1 ∧ iter 125 21932566433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2436951826 ↔ P 21932566433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 2436951826 = iter 200 21932566433 := by
  decide +kernel
/-- Cell 10 at j = 4131: u = 163 + 4131*2048 = 8460451, B = 4873219858, arrivals 118/194. -/
theorem cell10_arrivals :
    iter 118 4873219858 = 1 ∧ iter 194 43858978721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4873219858 ↔ P 43858978721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4873219858 = iter 193 43858978721 := by
  decide +kernel
/-- Cell 11 at j = 4131: u = 1187 + 4131*4096 = 16921763, B = 9746935570, arrivals 203/203. -/
theorem cell11_arrivals :
    iter 203 9746935570 = 1 ∧ iter 203 87722420129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9746935570 ↔ P 87722420129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 7832828. -/
theorem cell11_meet : iter 61 9746935570 = iter 61 87722420129 := by
  decide +kernel
/-- Cell 12 at j = 4131: u = 7331 + 4131*8192 = 33848483, B = 19496726290, arrivals 204/196. -/
theorem cell12_arrivals :
    iter 204 19496726290 = 1 ∧ iter 196 175470536609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19496726290 ↔ P 175470536609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 19496726290 = iter 203 175470536609 := by
  decide +kernel
/-- Cell 13 at j = 4131: u = 3235 + 4131*16384 = 67685539, B = 38986870546, arrivals 197/178. -/
theorem cell13_arrivals :
    iter 197 38986870546 = 1 ∧ iter 178 350881834913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38986870546 ↔ P 350881834913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38986870546 ≠ iter k 350881834913 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4131: u = 11427 + 4131*32768 = 135376035, B = 77976596242, arrivals 168/122. -/
theorem cell14_arrivals :
    iter 168 77976596242 = 1 ∧ iter 122 701789366177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77976596242 ↔ P 701789366177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 77976596242 = iter 167 701789366177 := by
  decide +kernel
/-- Cell 16 at j = 4131: u = 27811 + 4131*131072 = 541486243, B = 311896076050, arrivals 197/197. -/
theorem cell16_arrivals :
    iter 197 311896076050 = 1 ∧ iter 197 2807064684449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311896076050 ↔ P 2807064684449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 926224679. -/
theorem cell16_meet : iter 29 311896076050 = iter 29 2807064684449 := by
  decide +kernel
/-- Cell 17 at j = 4131: u = 224419 + 4131*262144 = 1083141283, B = 623889379090, arrivals 106/255. -/
theorem cell17_arrivals :
    iter 106 623889379090 = 1 ∧ iter 255 5615004411809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623889379090 ↔ P 5615004411809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 623889379090 ≠ iter k 5615004411809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4131: u = 93347 + 4131*524288 = 2165927075, B = 1247573995282, arrivals 210/210. -/
theorem cell18_arrivals :
    iter 210 1247573995282 = 1 ∧ iter 210 11228165957537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1247573995282 ↔ P 11228165957537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 87, value 71455304. -/
theorem cell18_meet : iter 87 1247573995282 = iter 87 11228165957537 := by
  decide +kernel
/-- Cell 28 at j = 4131: u = 409824419 + 4131*452984832 = 1871690165411, B = 1078093535276818, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 1078093535276818 = 1 ∧ iter 177 9702841817491361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078093535276818 ↔ P 9702841817491361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 90145804142. -/
theorem cell28_meet : iter 50 1078093535276818 = iter 50 9702841817491361 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4131: [0, 2, 5, 7, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4758994 ≠ iter k 42830945 ∧
    iter k 19039762 ≠ iter k 171357857 ∧
    iter k 152286994 ≠ iter k 1370582945 ∧
    iter k 609160978 ≠ iter k 5482448801 ∧
    iter k 38986870546 ≠ iter k 350881834913 ∧
    iter k 623889379090 ≠ iter k 5615004411809 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4131
