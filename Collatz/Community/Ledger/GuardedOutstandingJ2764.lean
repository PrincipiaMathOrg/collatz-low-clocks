set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2764.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2764, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2764 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2764.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2764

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










/-- Cell 0 at j = 2764: u = 0 + 2764*2 = 5528, B = 3184210, arrivals 98/136. -/
theorem cell0_arrivals :
    iter 98 3184210 = 1 ∧ iter 136 28657889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3184210 ↔ P 28657889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3184210 = iter 135 28657889 := by
  decide +kernel
/-- Cell 1 at j = 2764: u = 1 + 2764*4 = 11057, B = 6368914, arrivals 99/240. -/
theorem cell1_arrivals :
    iter 99 6368914 = 1 ∧ iter 240 57320225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6368914 ↔ P 57320225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6368914 ≠ iter k 57320225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2764: u = 7 + 2764*8 = 22119, B = 12740626, arrivals 100/222. -/
theorem cell2_arrivals :
    iter 100 12740626 = 1 ∧ iter 222 114665633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12740626 ↔ P 114665633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 221, value 2. -/
theorem cell2_meet : iter 221 12740626 = iter 221 114665633 := by
  decide +kernel
/-- Cell 3 at j = 2764: u = 11 + 2764*16 = 44235, B = 25479442, arrivals 242/242. -/
theorem cell3_arrivals :
    iter 242 25479442 = 1 ∧ iter 242 229314977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25479442 ↔ P 229314977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 3422. -/
theorem cell3_meet : iter 146 25479442 = iter 146 229314977 := by
  decide +kernel
/-- Cell 4 at j = 2764: u = 19 + 2764*32 = 88467, B = 50957074, arrivals 75/75. -/
theorem cell4_arrivals :
    iter 75 50957074 = 1 ∧ iter 75 458613665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50957074 ↔ P 458613665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 510725. -/
theorem cell4_meet : iter 32 50957074 = iter 32 458613665 := by
  decide +kernel
/-- Cell 5 at j = 2764: u = 3 + 2764*64 = 176899, B = 101893906, arrivals 141/103. -/
theorem cell5_arrivals :
    iter 141 101893906 = 1 ∧ iter 103 917045153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101893906 ↔ P 917045153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 101893906 = iter 140 917045153 := by
  decide +kernel
/-- Cell 6 at j = 2764: u = 99 + 2764*128 = 353891, B = 203841298, arrivals 142/180. -/
theorem cell6_arrivals :
    iter 142 203841298 = 1 ∧ iter 180 1834571681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203841298 ↔ P 1834571681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 203841298 = iter 179 1834571681 := by
  decide +kernel
/-- Cell 7 at j = 2764: u = 35 + 2764*256 = 707619, B = 407588626, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 407588626 = 1 ∧ iter 143 3668297633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407588626 ↔ P 3668297633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40804886. -/
theorem cell7_meet : iter 16 407588626 = iter 16 3668297633 := by
  decide +kernel
/-- Cell 8 at j = 2764: u = 419 + 2764*512 = 1415587, B = 815378194, arrivals 247/79. -/
theorem cell8_arrivals :
    iter 247 815378194 = 1 ∧ iter 79 7338403745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815378194 ↔ P 7338403745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 246, value 2. -/
theorem cell8_meet : iter 246 815378194 = iter 246 7338403745 := by
  decide +kernel
/-- Cell 9 at j = 2764: u = 675 + 2764*1024 = 2831011, B = 1630662418, arrivals 156/110. -/
theorem cell9_arrivals :
    iter 156 1630662418 = 1 ∧ iter 110 14675961761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1630662418 ↔ P 14675961761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 1630662418 = iter 155 14675961761 := by
  decide +kernel
/-- Cell 10 at j = 2764: u = 163 + 2764*2048 = 5660835, B = 3260641042, arrivals 108/146. -/
theorem cell10_arrivals :
    iter 108 3260641042 = 1 ∧ iter 146 29345769377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3260641042 ↔ P 29345769377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 3260641042 = iter 145 29345769377 := by
  decide +kernel
/-- Cell 11 at j = 2764: u = 1187 + 2764*4096 = 11322531, B = 6521777938, arrivals 231/147. -/
theorem cell11_arrivals :
    iter 231 6521777938 = 1 ∧ iter 147 58696001441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6521777938 ↔ P 58696001441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 230, value 2. -/
theorem cell11_meet : iter 230 6521777938 = iter 230 58696001441 := by
  decide +kernel
/-- Cell 12 at j = 2764: u = 7331 + 2764*8192 = 22650019, B = 13046411026, arrivals 110/251. -/
theorem cell12_arrivals :
    iter 110 13046411026 = 1 ∧ iter 251 117417699233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13046411026 ↔ P 117417699233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13046411026 ≠ iter k 117417699233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2764: u = 3235 + 2764*16384 = 45288611, B = 26086240018, arrivals 198/149. -/
theorem cell13_arrivals :
    iter 198 26086240018 = 1 ∧ iter 149 234776160161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26086240018 ↔ P 234776160161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26086240018 ≠ iter k 234776160161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2764: u = 11427 + 2764*32768 = 90582179, B = 52175335186, arrivals 150/310. -/
theorem cell14_arrivals :
    iter 150 52175335186 = 1 ∧ iter 310 469578016673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52175335186 ↔ P 469578016673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 309, value 2. -/
theorem cell14_meet : iter 309 52175335186 = iter 309 469578016673 := by
  decide +kernel
/-- Cell 16 at j = 2764: u = 27811 + 2764*131072 = 362310819, B = 208691031826, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 208691031826 = 1 ∧ iter 125 1878219286433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208691031826 ↔ P 1878219286433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 92, value 13835. -/
theorem cell16_meet : iter 92 208691031826 = iter 92 1878219286433 := by
  decide +kernel
/-- Cell 17 at j = 2764: u = 224419 + 2764*262144 = 724790435, B = 417479290642, arrivals 164/302. -/
theorem cell17_arrivals :
    iter 164 417479290642 = 1 ∧ iter 302 3757313615777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417479290642 ↔ P 3757313615777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 301, value 2. -/
theorem cell17_meet : iter 301 417479290642 = iter 301 3757313615777 := by
  decide +kernel
/-- Cell 18 at j = 2764: u = 93347 + 2764*524288 = 1449225379, B = 834753818386, arrivals 154/276. -/
theorem cell18_arrivals :
    iter 154 834753818386 = 1 ∧ iter 276 7512784365473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834753818386 ↔ P 7512784365473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 275, value 2. -/
theorem cell18_meet : iter 275 834753818386 = iter 275 7512784365473 := by
  decide +kernel
/-- Cell 28 at j = 2764: u = 409824419 + 2764*452984832 = 1252459900067, B = 721416902438674, arrivals 281/281. -/
theorem cell28_arrivals :
    iter 281 721416902438674 = 1 ∧ iter 281 6492752121948065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721416902438674 ↔ P 6492752121948065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 100, value 45394892. -/
theorem cell28_meet : iter 100 721416902438674 = iter 100 6492752121948065 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2764: [1, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6368914 ≠ iter k 57320225 ∧
    iter k 13046411026 ≠ iter k 117417699233 ∧
    iter k 26086240018 ≠ iter k 234776160161 :=
  ⟨cell1_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2764
