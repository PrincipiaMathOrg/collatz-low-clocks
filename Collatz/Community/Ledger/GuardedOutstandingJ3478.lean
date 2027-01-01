set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3478.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3478, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3478 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3478.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3478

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










/-- Cell 0 at j = 3478: u = 0 + 3478*2 = 6956, B = 4006738, arrivals 111/149. -/
theorem cell0_arrivals :
    iter 111 4006738 = 1 ∧ iter 149 36060641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4006738 ↔ P 36060641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4006738 = iter 148 36060641 := by
  decide +kernel
/-- Cell 1 at j = 3478: u = 1 + 3478*4 = 13913, B = 8013970, arrivals 261/66. -/
theorem cell1_arrivals :
    iter 261 8013970 = 1 ∧ iter 66 72125729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8013970 ↔ P 72125729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8013970 ≠ iter k 72125729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3478: u = 7 + 3478*8 = 27831, B = 16030738, arrivals 67/81. -/
theorem cell2_arrivals :
    iter 67 16030738 = 1 ∧ iter 81 144276641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16030738 ↔ P 144276641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 80, value 2. -/
theorem cell2_meet : iter 80 16030738 = iter 80 144276641 := by
  decide +kernel
/-- Cell 3 at j = 3478: u = 11 + 3478*16 = 55659, B = 32059666, arrivals 82/190. -/
theorem cell3_arrivals :
    iter 82 32059666 = 1 ∧ iter 190 288536993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32059666 ↔ P 288536993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 189, value 2. -/
theorem cell3_meet : iter 189 32059666 = iter 189 288536993 := by
  decide +kernel
/-- Cell 4 at j = 3478: u = 19 + 3478*32 = 111315, B = 64117522, arrivals 99/83. -/
theorem cell4_arrivals :
    iter 99 64117522 = 1 ∧ iter 83 577057697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64117522 ↔ P 577057697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 2. -/
theorem cell4_meet : iter 98 64117522 = iter 98 577057697 := by
  decide +kernel
/-- Cell 5 at j = 3478: u = 3 + 3478*64 = 222595, B = 128214802, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 128214802 = 1 ∧ iter 116 1153933217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128214802 ↔ P 1153933217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 78, value 1721. -/
theorem cell5_meet : iter 78 128214802 = iter 78 1153933217 := by
  decide +kernel
/-- Cell 6 at j = 3478: u = 99 + 3478*128 = 445283, B = 256483090, arrivals 101/182. -/
theorem cell6_arrivals :
    iter 101 256483090 = 1 ∧ iter 182 2308347809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256483090 ↔ P 2308347809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 256483090 ≠ iter k 2308347809 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3478: u = 35 + 3478*256 = 890403, B = 512872210, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 512872210 = 1 ∧ iter 118 4615849889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512872210 ↔ P 4615849889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 35, value 5782853. -/
theorem cell7_meet : iter 35 512872210 = iter 35 4615849889 := by
  decide +kernel
/-- Cell 8 at j = 3478: u = 419 + 3478*512 = 1781155, B = 1025945362, arrivals 184/195. -/
theorem cell8_arrivals :
    iter 184 1025945362 = 1 ∧ iter 195 9233508257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025945362 ↔ P 9233508257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1025945362 ≠ iter k 9233508257 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3478: u = 675 + 3478*1024 = 3562147, B = 2051796754, arrivals 280/280. -/
theorem cell9_arrivals :
    iter 280 2051796754 = 1 ∧ iter 280 18466170785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2051796754 ↔ P 18466170785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 96, value 501977. -/
theorem cell9_meet : iter 96 2051796754 = iter 96 18466170785 := by
  decide +kernel
/-- Cell 10 at j = 3478: u = 163 + 3478*2048 = 7123107, B = 4102909714, arrivals 151/159. -/
theorem cell10_arrivals :
    iter 151 4102909714 = 1 ∧ iter 159 36926187425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4102909714 ↔ P 36926187425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4102909714 = iter 158 36926187425 := by
  decide +kernel
/-- Cell 11 at j = 3478: u = 1187 + 3478*4096 = 14247075, B = 8206315282, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 8206315282 = 1 ∧ iter 122 73856837537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8206315282 ↔ P 73856837537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 15421610. -/
theorem cell11_meet : iter 36 8206315282 = iter 36 73856837537 := by
  decide +kernel
/-- Cell 12 at j = 3478: u = 7331 + 3478*8192 = 28499107, B = 16415485714, arrivals 199/153. -/
theorem cell12_arrivals :
    iter 199 16415485714 = 1 ∧ iter 153 147739371425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16415485714 ↔ P 147739371425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 16415485714 = iter 198 147739371425 := by
  decide +kernel
/-- Cell 13 at j = 3478: u = 3235 + 3478*16384 = 56986787, B = 32824389394, arrivals 208/227. -/
theorem cell13_arrivals :
    iter 208 32824389394 = 1 ∧ iter 227 295419504545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32824389394 ↔ P 295419504545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32824389394 ≠ iter k 295419504545 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3478: u = 11427 + 3478*32768 = 113978531, B = 65651633938, arrivals 182/144. -/
theorem cell14_arrivals :
    iter 182 65651633938 = 1 ∧ iter 144 590864705441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65651633938 ↔ P 590864705441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 65651633938 = iter 181 590864705441 := by
  decide +kernel
/-- Cell 16 at j = 3478: u = 27811 + 3478*131072 = 455896227, B = 262596226834, arrivals 165/230. -/
theorem cell16_arrivals :
    iter 165 262596226834 = 1 ∧ iter 230 2363366041505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262596226834 ↔ P 2363366041505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 262596226834 ≠ iter k 2363366041505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3478: u = 224419 + 3478*262144 = 911961251, B = 525289680658, arrivals 158/212. -/
theorem cell17_arrivals :
    iter 158 525289680658 = 1 ∧ iter 212 4727607125921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525289680658 ↔ P 4727607125921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 525289680658 = iter 211 4727607125921 := by
  decide +kernel
/-- Cell 18 at j = 3478: u = 93347 + 3478*524288 = 1823567011, B = 1050374598418, arrivals 113/167. -/
theorem cell18_arrivals :
    iter 113 1050374598418 = 1 ∧ iter 167 9453371385761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050374598418 ↔ P 9453371385761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1050374598418 = iter 166 9453371385761 := by
  decide +kernel
/-- Cell 28 at j = 3478: u = 409824419 + 3478*452984832 = 1575891070115, B = 907713256386322, arrivals 313/210. -/
theorem cell28_arrivals :
    iter 313 907713256386322 = 1 ∧ iter 210 8169419307476897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907713256386322 ↔ P 8169419307476897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 907713256386322 ≠ iter k 8169419307476897 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3478: [1, 6, 8, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8013970 ≠ iter k 72125729 ∧
    iter k 256483090 ≠ iter k 2308347809 ∧
    iter k 1025945362 ≠ iter k 9233508257 ∧
    iter k 32824389394 ≠ iter k 295419504545 ∧
    iter k 262596226834 ≠ iter k 2363366041505 ∧
    iter k 907713256386322 ≠ iter k 8169419307476897 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3478
