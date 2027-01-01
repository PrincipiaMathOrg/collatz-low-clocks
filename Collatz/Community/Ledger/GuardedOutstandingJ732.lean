set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 732.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 732, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 732 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 732.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ732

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










/-- Cell 0 at j = 732: u = 0 + 732*2 = 1464, B = 843346, arrivals 72/142. -/
theorem cell0_arrivals :
    iter 72 843346 = 1 ∧ iter 142 7590113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843346 ↔ P 7590113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 843346 = iter 141 7590113 := by
  decide +kernel
/-- Cell 1 at j = 732: u = 1 + 732*4 = 2929, B = 1687186, arrivals 73/162. -/
theorem cell1_arrivals :
    iter 73 1687186 = 1 ∧ iter 162 15184673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1687186 ↔ P 15184673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1687186 ≠ iter k 15184673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 732: u = 7 + 732*8 = 5863, B = 3377170, arrivals 60/90. -/
theorem cell2_arrivals :
    iter 60 3377170 = 1 ∧ iter 90 30394529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3377170 ↔ P 30394529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 89, value 2. -/
theorem cell2_meet : iter 89 3377170 = iter 89 30394529 := by
  decide +kernel
/-- Cell 3 at j = 732: u = 11 + 732*16 = 11723, B = 6752530, arrivals 75/75. -/
theorem cell3_arrivals :
    iter 75 6752530 = 1 ∧ iter 75 60772769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6752530 ↔ P 60772769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 913652. -/
theorem cell3_meet : iter 33 6752530 = iter 33 60772769 := by
  decide +kernel
/-- Cell 4 at j = 732: u = 19 + 732*32 = 23443, B = 13503250, arrivals 62/111. -/
theorem cell4_arrivals :
    iter 62 13503250 = 1 ∧ iter 111 121529249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13503250 ↔ P 121529249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13503250 ≠ iter k 121529249 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 732: u = 3 + 732*64 = 46851, B = 26986258, arrivals 93/93. -/
theorem cell5_arrivals :
    iter 93 26986258 = 1 ∧ iter 93 242876321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26986258 ↔ P 242876321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 2564480. -/
theorem cell5_meet : iter 24 26986258 = iter 24 242876321 := by
  decide +kernel
/-- Cell 6 at j = 732: u = 99 + 732*128 = 93795, B = 54026002, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 54026002 = 1 ∧ iter 102 486234017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54026002 ↔ P 486234017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 51, value 60986. -/
theorem cell6_meet : iter 51 54026002 = iter 51 486234017 := by
  decide +kernel
/-- Cell 7 at j = 732: u = 35 + 732*256 = 187427, B = 107958034, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 107958034 = 1 ∧ iter 95 971622305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107958034 ↔ P 971622305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10807994. -/
theorem cell7_meet : iter 16 107958034 = iter 16 971622305 := by
  decide +kernel
/-- Cell 8 at j = 732: u = 419 + 732*512 = 375203, B = 216117010, arrivals 196/134. -/
theorem cell8_arrivals :
    iter 196 216117010 = 1 ∧ iter 134 1945053089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216117010 ↔ P 1945053089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 195, value 2. -/
theorem cell8_meet : iter 195 216117010 = iter 195 1945053089 := by
  decide +kernel
/-- Cell 9 at j = 732: u = 675 + 732*1024 = 750243, B = 432140050, arrivals 86/97. -/
theorem cell9_arrivals :
    iter 86 432140050 = 1 ∧ iter 97 3889260449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432140050 ↔ P 3889260449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 432140050 ≠ iter k 3889260449 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 732: u = 163 + 732*2048 = 1499299, B = 863596306, arrivals 98/190. -/
theorem cell10_arrivals :
    iter 98 863596306 = 1 ∧ iter 190 7772366753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863596306 ↔ P 7772366753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 189, value 2. -/
theorem cell10_meet : iter 189 863596306 = iter 189 7772366753 := by
  decide +kernel
/-- Cell 11 at j = 732: u = 1187 + 732*4096 = 2999459, B = 1727688466, arrivals 172/99. -/
theorem cell11_arrivals :
    iter 172 1727688466 = 1 ∧ iter 99 15549196193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1727688466 ↔ P 15549196193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1727688466 ≠ iter k 15549196193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 732: u = 7331 + 732*8192 = 6003875, B = 3458232082, arrivals 70/184. -/
theorem cell12_arrivals :
    iter 70 3458232082 = 1 ∧ iter 184 31124088737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3458232082 ↔ P 31124088737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 3458232082 = iter 183 31124088737 := by
  decide +kernel
/-- Cell 13 at j = 732: u = 3235 + 732*16384 = 11996323, B = 6909882130, arrivals 174/155. -/
theorem cell13_arrivals :
    iter 174 6909882130 = 1 ∧ iter 155 62188939169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6909882130 ↔ P 62188939169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6909882130 ≠ iter k 62188939169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 732: u = 11427 + 732*32768 = 23997603, B = 13822619410, arrivals 170/175. -/
theorem cell14_arrivals :
    iter 170 13822619410 = 1 ∧ iter 175 124403574689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13822619410 ↔ P 124403574689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13822619410 ≠ iter k 124403574689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 732: u = 27811 + 732*131072 = 95972515, B = 55280168722, arrivals 177/177. -/
theorem cell16_arrivals :
    iter 177 55280168722 = 1 ∧ iter 177 497521518497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55280168722 ↔ P 497521518497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 71, value 1171343. -/
theorem cell16_meet : iter 71 55280168722 = iter 71 497521518497 := by
  decide +kernel
/-- Cell 17 at j = 732: u = 224419 + 732*262144 = 192113827, B = 110657564434, arrivals 121/121. -/
theorem cell17_arrivals :
    iter 121 110657564434 = 1 ∧ iter 121 995918079905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110657564434 ↔ P 995918079905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 102, value 65. -/
theorem cell17_meet : iter 102 110657564434 = iter 102 995918079905 := by
  decide +kernel
/-- Cell 18 at j = 732: u = 93347 + 732*524288 = 383872163, B = 221110365970, arrivals 90/190. -/
theorem cell18_arrivals :
    iter 90 221110365970 = 1 ∧ iter 190 1989993293729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221110365970 ↔ P 1989993293729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 221110365970 = iter 189 1989993293729 := by
  decide +kernel
/-- Cell 28 at j = 732: u = 409824419 + 732*452984832 = 331994721443, B = 191228959551250, arrivals 149/149. -/
theorem cell28_arrivals :
    iter 149 191228959551250 = 1 ∧ iter 149 1721060635961249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191228959551250 ↔ P 1721060635961249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 92, value 1408529. -/
theorem cell28_meet : iter 92 191228959551250 = iter 92 1721060635961249 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 732: [1, 4, 9, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1687186 ≠ iter k 15184673 ∧
    iter k 13503250 ≠ iter k 121529249 ∧
    iter k 432140050 ≠ iter k 3889260449 ∧
    iter k 1727688466 ≠ iter k 15549196193 ∧
    iter k 6909882130 ≠ iter k 62188939169 ∧
    iter k 13822619410 ≠ iter k 124403574689 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ732
