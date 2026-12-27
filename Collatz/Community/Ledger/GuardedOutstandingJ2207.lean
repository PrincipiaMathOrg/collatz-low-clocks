set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2207.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2207, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2207 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2207.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2207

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










/-- Cell 0 at j = 2207: u = 0 + 2207*2 = 4414, B = 2542546, arrivals 161/96. -/
theorem cell0_arrivals :
    iter 161 2542546 = 1 ∧ iter 96 22882913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2542546 ↔ P 22882913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2542546 ≠ iter k 22882913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2207: u = 1 + 2207*4 = 8829, B = 5085586, arrivals 59/162. -/
theorem cell1_arrivals :
    iter 59 5085586 = 1 ∧ iter 162 45770273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5085586 ↔ P 45770273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5085586 ≠ iter k 45770273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2207: u = 7 + 2207*8 = 17663, B = 10173970, arrivals 117/201. -/
theorem cell2_arrivals :
    iter 117 10173970 = 1 ∧ iter 201 91565729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10173970 ↔ P 91565729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 200, value 2. -/
theorem cell2_meet : iter 200 10173970 = iter 200 91565729 := by
  decide +kernel
/-- Cell 3 at j = 2207: u = 11 + 2207*16 = 35323, B = 20346130, arrivals 91/91. -/
theorem cell3_arrivals :
    iter 91 20346130 = 1 ∧ iter 91 183115169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20346130 ↔ P 183115169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 1087580. -/
theorem cell3_meet : iter 28 20346130 = iter 28 183115169 := by
  decide +kernel
/-- Cell 4 at j = 2207: u = 19 + 2207*32 = 70643, B = 40690450, arrivals 92/138. -/
theorem cell4_arrivals :
    iter 92 40690450 = 1 ∧ iter 138 366214049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40690450 ↔ P 366214049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 40690450 = iter 137 366214049 := by
  decide +kernel
/-- Cell 5 at j = 2207: u = 3 + 2207*64 = 141251, B = 81360658, arrivals 147/109. -/
theorem cell5_arrivals :
    iter 147 81360658 = 1 ∧ iter 109 732245921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81360658 ↔ P 732245921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 81360658 = iter 146 732245921 := by
  decide +kernel
/-- Cell 6 at j = 2207: u = 99 + 2207*128 = 282595, B = 162774802, arrivals 110/94. -/
theorem cell6_arrivals :
    iter 110 162774802 = 1 ∧ iter 94 1464973217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162774802 ↔ P 1464973217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 109, value 2. -/
theorem cell6_meet : iter 109 162774802 = iter 109 1464973217 := by
  decide +kernel
/-- Cell 7 at j = 2207: u = 35 + 2207*256 = 565027, B = 325455634, arrivals 225/225. -/
theorem cell7_arrivals :
    iter 225 325455634 = 1 ∧ iter 225 2929100705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325455634 ↔ P 2929100705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 73310204. -/
theorem cell7_meet : iter 18 325455634 = iter 18 2929100705 := by
  decide +kernel
/-- Cell 8 at j = 2207: u = 419 + 2207*512 = 1130403, B = 651112210, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 651112210 = 1 ∧ iter 96 5860009889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651112210 ↔ P 5860009889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 7734323. -/
theorem cell8_meet : iter 27 651112210 = iter 27 5860009889 := by
  decide +kernel
/-- Cell 9 at j = 2207: u = 675 + 2207*1024 = 2260643, B = 1302130450, arrivals 162/162. -/
theorem cell9_arrivals :
    iter 162 1302130450 = 1 ∧ iter 162 11719174049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1302130450 ↔ P 11719174049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 688223. -/
theorem cell9_meet : iter 41 1302130450 = iter 41 11719174049 := by
  decide +kernel
/-- Cell 10 at j = 2207: u = 163 + 2207*2048 = 4520099, B = 2603577106, arrivals 114/190. -/
theorem cell10_arrivals :
    iter 114 2603577106 = 1 ∧ iter 190 23432193953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2603577106 ↔ P 23432193953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 189, value 2. -/
theorem cell10_meet : iter 189 2603577106 = iter 189 23432193953 := by
  decide +kernel
/-- Cell 11 at j = 2207: u = 1187 + 2207*4096 = 9041059, B = 5207650066, arrivals 172/172. -/
theorem cell11_arrivals :
    iter 172 5207650066 = 1 ∧ iter 172 46868850593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5207650066 ↔ P 46868850593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 106, value 47. -/
theorem cell11_meet : iter 106 5207650066 = iter 106 46868850593 := by
  decide +kernel
/-- Cell 12 at j = 2207: u = 7331 + 2207*8192 = 18087075, B = 10418155282, arrivals 165/295. -/
theorem cell12_arrivals :
    iter 165 10418155282 = 1 ∧ iter 295 93763397537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10418155282 ↔ P 93763397537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 294, value 2. -/
theorem cell12_meet : iter 294 10418155282 = iter 294 93763397537 := by
  decide +kernel
/-- Cell 13 at j = 2207: u = 3235 + 2207*16384 = 36162723, B = 20829728530, arrivals 136/250. -/
theorem cell13_arrivals :
    iter 136 20829728530 = 1 ∧ iter 250 187467556769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20829728530 ↔ P 187467556769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 249, value 2. -/
theorem cell13_meet : iter 249 20829728530 = iter 249 187467556769 := by
  decide +kernel
/-- Cell 14 at j = 2207: u = 11427 + 2207*32768 = 72330403, B = 41662312210, arrivals 156/156. -/
theorem cell14_arrivals :
    iter 156 41662312210 = 1 ∧ iter 156 374960809889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41662312210 ↔ P 374960809889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 124, value 20180. -/
theorem cell14_meet : iter 124 41662312210 = iter 124 374960809889 := by
  decide +kernel
/-- Cell 16 at j = 2207: u = 27811 + 2207*131072 = 289303715, B = 166638939922, arrivals 177/158. -/
theorem cell16_arrivals :
    iter 177 166638939922 = 1 ∧ iter 158 1499750459297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166638939922 ↔ P 1499750459297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 166638939922 ≠ iter k 1499750459297 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2207: u = 224419 + 2207*262144 = 578776227, B = 333375106834, arrivals 140/140. -/
theorem cell17_arrivals :
    iter 140 333375106834 = 1 ∧ iter 140 3000375961505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333375106834 ↔ P 3000375961505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 89, value 58934. -/
theorem cell17_meet : iter 89 333375106834 = iter 89 3000375961505 := by
  decide +kernel
/-- Cell 18 at j = 2207: u = 93347 + 2207*524288 = 1157196963, B = 666545450770, arrivals 141/282. -/
theorem cell18_arrivals :
    iter 141 666545450770 = 1 ∧ iter 282 5998909056929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666545450770 ↔ P 5998909056929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 666545450770 ≠ iter k 5998909056929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2207: u = 409824419 + 2207*452984832 = 1000147348643, B = 576084872818450, arrivals 203/241. -/
theorem cell28_arrivals :
    iter 203 576084872818450 = 1 ∧ iter 241 5184763855366049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576084872818450 ↔ P 5184763855366049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 240, value 2. -/
theorem cell28_meet : iter 240 576084872818450 = iter 240 5184763855366049 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2207: [0, 1, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2542546 ≠ iter k 22882913 ∧
    iter k 5085586 ≠ iter k 45770273 ∧
    iter k 166638939922 ≠ iter k 1499750459297 ∧
    iter k 666545450770 ≠ iter k 5998909056929 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2207
