set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2365.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2365, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2365 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2365.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2365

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










/-- Cell 0 at j = 2365: u = 0 + 2365*2 = 4730, B = 2724562, arrivals 74/123. -/
theorem cell0_arrivals :
    iter 74 2724562 = 1 ∧ iter 123 24521057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2724562 ↔ P 24521057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2724562 ≠ iter k 24521057 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2365: u = 1 + 2365*4 = 9461, B = 5449618, arrivals 151/189. -/
theorem cell1_arrivals :
    iter 151 5449618 = 1 ∧ iter 189 49046561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5449618 ↔ P 49046561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 188, value 2. -/
theorem cell1_meet : iter 188 5449618 = iter 188 49046561 := by
  decide +kernel
/-- Cell 2 at j = 2365: u = 7 + 2365*8 = 18927, B = 10902034, arrivals 152/114. -/
theorem cell2_arrivals :
    iter 152 10902034 = 1 ∧ iter 114 98118305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10902034 ↔ P 98118305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 10902034 = iter 151 98118305 := by
  decide +kernel
/-- Cell 3 at j = 2365: u = 11 + 2365*16 = 37851, B = 21802258, arrivals 77/283. -/
theorem cell3_arrivals :
    iter 77 21802258 = 1 ∧ iter 283 196220321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21802258 ↔ P 196220321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 282, value 2. -/
theorem cell3_meet : iter 282 21802258 = iter 282 196220321 := by
  decide +kernel
/-- Cell 4 at j = 2365: u = 19 + 2365*32 = 75699, B = 43602706, arrivals 116/192. -/
theorem cell4_arrivals :
    iter 116 43602706 = 1 ∧ iter 192 392424353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43602706 ↔ P 392424353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 191, value 2. -/
theorem cell4_meet : iter 191 43602706 = iter 191 392424353 := by
  decide +kernel
/-- Cell 5 at j = 2365: u = 3 + 2365*64 = 151363, B = 87185170, arrivals 193/117. -/
theorem cell5_arrivals :
    iter 193 87185170 = 1 ∧ iter 117 784666529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87185170 ↔ P 784666529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 87185170 = iter 192 784666529 := by
  decide +kernel
/-- Cell 6 at j = 2365: u = 99 + 2365*128 = 302819, B = 174423826, arrivals 72/72. -/
theorem cell6_arrivals :
    iter 72 174423826 = 1 ∧ iter 72 1569814433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174423826 ↔ P 1569814433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 4661813. -/
theorem cell6_meet : iter 29 174423826 = iter 29 1569814433 := by
  decide +kernel
/-- Cell 7 at j = 2365: u = 35 + 2365*256 = 605475, B = 348753682, arrivals 241/195. -/
theorem cell7_arrivals :
    iter 241 348753682 = 1 ∧ iter 195 3138783137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348753682 ↔ P 3138783137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 240, value 2. -/
theorem cell7_meet : iter 240 348753682 = iter 240 3138783137 := by
  decide +kernel
/-- Cell 8 at j = 2365: u = 419 + 2365*512 = 1211299, B = 697708306, arrivals 139/112. -/
theorem cell8_arrivals :
    iter 139 697708306 = 1 ∧ iter 112 6279374753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697708306 ↔ P 6279374753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 697708306 ≠ iter k 6279374753 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2365: u = 675 + 2365*1024 = 2422435, B = 1395322642, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1395322642 = 1 ∧ iter 135 12557903777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1395322642 ↔ P 12557903777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 80, value 126299. -/
theorem cell9_meet : iter 80 1395322642 = iter 80 12557903777 := by
  decide +kernel
/-- Cell 10 at j = 2365: u = 163 + 2365*2048 = 4843683, B = 2789961490, arrivals 168/168. -/
theorem cell10_arrivals :
    iter 168 2789961490 = 1 ∧ iter 168 25109653409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2789961490 ↔ P 25109653409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 6842. -/
theorem cell10_meet : iter 128 2789961490 = iter 128 25109653409 := by
  decide +kernel
/-- Cell 11 at j = 2365: u = 1187 + 2365*4096 = 9688227, B = 5580418834, arrivals 264/199. -/
theorem cell11_arrivals :
    iter 264 5580418834 = 1 ∧ iter 199 50223769505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5580418834 ↔ P 50223769505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5580418834 ≠ iter k 50223769505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2365: u = 7331 + 2365*8192 = 19381411, B = 11163692818, arrivals 162/124. -/
theorem cell12_arrivals :
    iter 162 11163692818 = 1 ∧ iter 124 100473235361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11163692818 ↔ P 100473235361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 11163692818 = iter 161 100473235361 := by
  decide +kernel
/-- Cell 13 at j = 2365: u = 3235 + 2365*16384 = 38751395, B = 22320803602, arrivals 209/209. -/
theorem cell13_arrivals :
    iter 209 22320803602 = 1 ∧ iter 209 200887232417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22320803602 ↔ P 200887232417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 31459556. -/
theorem cell13_meet : iter 38 22320803602 = iter 38 200887232417 := by
  decide +kernel
/-- Cell 14 at j = 2365: u = 11427 + 2365*32768 = 77507747, B = 44644462354, arrivals 137/137. -/
theorem cell14_arrivals :
    iter 137 44644462354 = 1 ∧ iter 137 401800161185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44644462354 ↔ P 401800161185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 18898256. -/
theorem cell14_meet : iter 54 44644462354 = iter 54 401800161185 := by
  decide +kernel
/-- Cell 16 at j = 2365: u = 27811 + 2365*131072 = 310013091, B = 178567540498, arrivals 231/310. -/
theorem cell16_arrivals :
    iter 231 178567540498 = 1 ∧ iter 310 1607107864481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178567540498 ↔ P 1607107864481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 178567540498 ≠ iter k 1607107864481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2365: u = 224419 + 2365*262144 = 620194979, B = 357232307986, arrivals 121/159. -/
theorem cell17_arrivals :
    iter 121 357232307986 = 1 ∧ iter 159 3215090771873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357232307986 ↔ P 3215090771873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 357232307986 = iter 158 3215090771873 := by
  decide +kernel
/-- Cell 18 at j = 2365: u = 93347 + 2365*524288 = 1240034467, B = 714259853074, arrivals 233/187. -/
theorem cell18_arrivals :
    iter 233 714259853074 = 1 ∧ iter 187 6428338677665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714259853074 ↔ P 6428338677665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 714259853074 = iter 232 6428338677665 := by
  decide +kernel
/-- Cell 28 at j = 2365: u = 409824419 + 2365*452984832 = 1071718952099, B = 617310116409106, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 617310116409106 = 1 ∧ iter 230 5555791047681953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617310116409106 ↔ P 5555791047681953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 107656769. -/
theorem cell28_meet : iter 70 617310116409106 = iter 70 5555791047681953 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2365: [0, 8, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2724562 ≠ iter k 24521057 ∧
    iter k 697708306 ≠ iter k 6279374753 ∧
    iter k 5580418834 ≠ iter k 50223769505 ∧
    iter k 178567540498 ≠ iter k 1607107864481 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2365
