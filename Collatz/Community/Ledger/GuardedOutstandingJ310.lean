set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 310.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 310, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 310 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 310.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ310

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










/-- Cell 0 at j = 310: u = 0 + 310*2 = 620, B = 357202, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 357202 = 1 ∧ iter 98 3214817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357202 ↔ P 3214817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 22, value 45260. -/
theorem cell0_meet : iter 22 357202 = iter 22 3214817 := by
  decide +kernel
/-- Cell 1 at j = 310: u = 1 + 310*4 = 1241, B = 714898, arrivals 83/99. -/
theorem cell1_arrivals :
    iter 83 714898 = 1 ∧ iter 99 6434081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714898 ↔ P 6434081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 714898 = iter 98 6434081 := by
  decide +kernel
/-- Cell 2 at j = 310: u = 7 + 310*8 = 2487, B = 1432594, arrivals 111/84. -/
theorem cell2_arrivals :
    iter 111 1432594 = 1 ∧ iter 84 12893345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1432594 ↔ P 12893345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1432594 ≠ iter k 12893345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 310: u = 11 + 310*16 = 4971, B = 2863378, arrivals 139/112. -/
theorem cell3_arrivals :
    iter 139 2863378 = 1 ∧ iter 112 25770401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2863378 ↔ P 25770401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2863378 ≠ iter k 25770401 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 310: u = 19 + 310*32 = 9939, B = 5724946, arrivals 159/94. -/
theorem cell4_arrivals :
    iter 159 5724946 = 1 ∧ iter 94 51524513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5724946 ↔ P 51524513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5724946 ≠ iter k 51524513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 310: u = 3 + 310*64 = 19843, B = 11429650, arrivals 103/244. -/
theorem cell5_arrivals :
    iter 103 11429650 = 1 ∧ iter 244 102866849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11429650 ↔ P 102866849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 11429650 ≠ iter k 102866849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 310: u = 99 + 310*128 = 39779, B = 22912786, arrivals 88/104. -/
theorem cell6_arrivals :
    iter 88 22912786 = 1 ∧ iter 104 206215073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22912786 ↔ P 206215073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 103, value 2. -/
theorem cell6_meet : iter 103 22912786 = iter 103 206215073 := by
  decide +kernel
/-- Cell 7 at j = 310: u = 35 + 310*256 = 79395, B = 45731602, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 45731602 = 1 ∧ iter 105 411584417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45731602 ↔ P 411584417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 68, value 2585. -/
theorem cell7_meet : iter 68 45731602 = iter 68 411584417 := by
  decide +kernel
/-- Cell 8 at j = 310: u = 419 + 310*512 = 159139, B = 91664146, arrivals 109/106. -/
theorem cell8_arrivals :
    iter 109 91664146 = 1 ∧ iter 106 824977313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91664146 ↔ P 824977313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 91664146 ≠ iter k 824977313 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 310: u = 675 + 310*1024 = 318115, B = 183234322, arrivals 145/80. -/
theorem cell9_arrivals :
    iter 145 183234322 = 1 ∧ iter 80 1649108897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183234322 ↔ P 1649108897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 183234322 ≠ iter k 1649108897 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 310: u = 163 + 310*2048 = 635043, B = 365784850, arrivals 138/268. -/
theorem cell10_arrivals :
    iter 138 365784850 = 1 ∧ iter 268 3292063649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365784850 ↔ P 3292063649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 267, value 2. -/
theorem cell10_meet : iter 267 365784850 = iter 267 3292063649 := by
  decide +kernel
/-- Cell 11 at j = 310: u = 1187 + 310*4096 = 1270947, B = 732065554, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 732065554 = 1 ∧ iter 109 6588589985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732065554 ↔ P 6588589985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 85, value 692. -/
theorem cell11_meet : iter 85 732065554 = iter 85 6588589985 := by
  decide +kernel
/-- Cell 12 at j = 310: u = 7331 + 310*8192 = 2546851, B = 1466986258, arrivals 232/148. -/
theorem cell12_arrivals :
    iter 232 1466986258 = 1 ∧ iter 148 13202876321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1466986258 ↔ P 13202876321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 231, value 2. -/
theorem cell12_meet : iter 231 1466986258 = iter 231 13202876321 := by
  decide +kernel
/-- Cell 13 at j = 310: u = 3235 + 310*16384 = 5082275, B = 2927390482, arrivals 149/179. -/
theorem cell13_arrivals :
    iter 149 2927390482 = 1 ∧ iter 179 26346514337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2927390482 ↔ P 26346514337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 2927390482 = iter 178 26346514337 := by
  decide +kernel
/-- Cell 14 at j = 310: u = 11427 + 310*32768 = 10169507, B = 5857636114, arrivals 161/261. -/
theorem cell14_arrivals :
    iter 161 5857636114 = 1 ∧ iter 261 52718725025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5857636114 ↔ P 52718725025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 260, value 2. -/
theorem cell14_meet : iter 260 5857636114 = iter 260 52718725025 := by
  decide +kernel
/-- Cell 16 at j = 310: u = 27811 + 310*131072 = 40660131, B = 23420235538, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 23420235538 = 1 ∧ iter 190 210782119841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23420235538 ↔ P 210782119841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 3916613. -/
theorem cell16_meet : iter 49 23420235538 = iter 49 210782119841 := by
  decide +kernel
/-- Cell 17 at j = 310: u = 224419 + 310*262144 = 81489059, B = 46937698066, arrivals 115/118. -/
theorem cell17_arrivals :
    iter 115 46937698066 = 1 ∧ iter 118 422439282593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46937698066 ↔ P 422439282593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 46937698066 ≠ iter k 422439282593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 310: u = 93347 + 310*524288 = 162622627, B = 93670633234, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 93670633234 = 1 ∧ iter 192 843035699105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93670633234 ↔ P 843035699105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 31756880. -/
theorem cell18_meet : iter 67 93670633234 = iter 67 843035699105 := by
  decide +kernel
/-- Cell 28 at j = 310: u = 409824419 + 310*452984832 = 140835122339, B = 81121030467346, arrivals 308/308. -/
theorem cell28_arrivals :
    iter 308 81121030467346 = 1 ∧ iter 308 730089274206113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81121030467346 ↔ P 730089274206113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 381975203. -/
theorem cell28_meet : iter 70 81121030467346 = iter 70 730089274206113 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 310: [2, 3, 4, 5, 8, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1432594 ≠ iter k 12893345 ∧
    iter k 2863378 ≠ iter k 25770401 ∧
    iter k 5724946 ≠ iter k 51524513 ∧
    iter k 11429650 ≠ iter k 102866849 ∧
    iter k 91664146 ≠ iter k 824977313 ∧
    iter k 183234322 ≠ iter k 1649108897 ∧
    iter k 46937698066 ≠ iter k 422439282593 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ310
