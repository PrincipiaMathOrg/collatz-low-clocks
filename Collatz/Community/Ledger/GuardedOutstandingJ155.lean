set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 155.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 155, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 155 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 155.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ155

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










/-- Cell 0 at j = 155: u = 0 + 155*2 = 310, B = 178642, arrivals 51/97. -/
theorem cell0_arrivals :
    iter 51 178642 = 1 ∧ iter 97 1607777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178642 ↔ P 1607777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 178642 = iter 96 1607777 := by
  decide +kernel
/-- Cell 1 at j = 155: u = 1 + 155*4 = 621, B = 357778, arrivals 36/101. -/
theorem cell1_arrivals :
    iter 36 357778 = 1 ∧ iter 101 3220001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357778 ↔ P 3220001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 357778 ≠ iter k 3220001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 155: u = 7 + 155*8 = 1247, B = 718354, arrivals 110/137. -/
theorem cell2_arrivals :
    iter 110 718354 = 1 ∧ iter 137 6465185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718354 ↔ P 6465185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 718354 ≠ iter k 6465185 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 155: u = 11 + 155*16 = 2491, B = 1434898, arrivals 157/130. -/
theorem cell3_arrivals :
    iter 157 1434898 = 1 ∧ iter 130 12914081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1434898 ↔ P 12914081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1434898 ≠ iter k 12914081 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 155: u = 19 + 155*32 = 4979, B = 2867986, arrivals 112/131. -/
theorem cell4_arrivals :
    iter 112 2867986 = 1 ∧ iter 131 25811873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2867986 ↔ P 25811873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2867986 ≠ iter k 25811873 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 155: u = 3 + 155*64 = 9923, B = 5715730, arrivals 178/132. -/
theorem cell5_arrivals :
    iter 178 5715730 = 1 ∧ iter 132 51441569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5715730 ↔ P 51441569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 5715730 = iter 177 51441569 := by
  decide +kernel
/-- Cell 6 at j = 155: u = 99 + 155*128 = 19939, B = 11484946, arrivals 114/198. -/
theorem cell6_arrivals :
    iter 114 11484946 = 1 ∧ iter 198 103364513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11484946 ↔ P 103364513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 11484946 = iter 197 103364513 := by
  decide +kernel
/-- Cell 7 at j = 155: u = 35 + 155*256 = 39715, B = 22875922, arrivals 142/104. -/
theorem cell7_arrivals :
    iter 142 22875922 = 1 ∧ iter 104 205883297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22875922 ↔ P 205883297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 141, value 2. -/
theorem cell7_meet : iter 141 22875922 = iter 141 205883297 := by
  decide +kernel
/-- Cell 8 at j = 155: u = 419 + 155*512 = 79779, B = 45952786, arrivals 116/105. -/
theorem cell8_arrivals :
    iter 116 45952786 = 1 ∧ iter 105 413575073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45952786 ↔ P 413575073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 45952786 ≠ iter k 413575073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 155: u = 675 + 155*1024 = 159395, B = 91811602, arrivals 87/171. -/
theorem cell9_arrivals :
    iter 87 91811602 = 1 ∧ iter 171 826304417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91811602 ↔ P 826304417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 170, value 2. -/
theorem cell9_meet : iter 170 91811602 = iter 170 826304417 := by
  decide +kernel
/-- Cell 10 at j = 155: u = 163 + 155*2048 = 317603, B = 182939410, arrivals 126/126. -/
theorem cell10_arrivals :
    iter 126 182939410 = 1 ∧ iter 126 1646454689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182939410 ↔ P 1646454689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 61, value 5447. -/
theorem cell10_meet : iter 61 182939410 = iter 61 1646454689 := by
  decide +kernel
/-- Cell 11 at j = 155: u = 1187 + 155*4096 = 636067, B = 366374674, arrivals 157/165. -/
theorem cell11_arrivals :
    iter 157 366374674 = 1 ∧ iter 165 3297372065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366374674 ↔ P 3297372065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 366374674 = iter 164 3297372065 := by
  decide +kernel
/-- Cell 12 at j = 155: u = 7331 + 155*8192 = 1277091, B = 735604498, arrivals 120/93. -/
theorem cell12_arrivals :
    iter 120 735604498 = 1 ∧ iter 93 6620440481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735604498 ↔ P 6620440481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 735604498 ≠ iter k 6620440481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 155: u = 3235 + 155*16384 = 2542755, B = 1464626962, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 1464626962 = 1 ∧ iter 167 13181642657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1464626962 ↔ P 13181642657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 734798. -/
theorem cell13_meet : iter 49 1464626962 = iter 49 13181642657 := by
  decide +kernel
/-- Cell 14 at j = 155: u = 11427 + 155*32768 = 5090467, B = 2932109074, arrivals 168/149. -/
theorem cell14_arrivals :
    iter 168 2932109074 = 1 ∧ iter 149 26388981665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2932109074 ↔ P 26388981665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2932109074 ≠ iter k 26388981665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 155: u = 27811 + 155*131072 = 20343971, B = 11718127378, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 11718127378 = 1 ∧ iter 143 105463146401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11718127378 ↔ P 105463146401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 23199221. -/
theorem cell16_meet : iter 28 11718127378 = iter 28 105463146401 := by
  decide +kernel
/-- Cell 17 at j = 155: u = 224419 + 155*262144 = 40856739, B = 23533481746, arrivals 152/171. -/
theorem cell17_arrivals :
    iter 152 23533481746 = 1 ∧ iter 171 211801335713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23533481746 ↔ P 211801335713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 23533481746 ≠ iter k 211801335713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 155: u = 93347 + 155*524288 = 81357987, B = 46862200594, arrivals 115/172. -/
theorem cell18_arrivals :
    iter 115 46862200594 = 1 ∧ iter 172 421759805345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46862200594 ↔ P 421759805345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 46862200594 ≠ iter k 421759805345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 155: u = 409824419 + 155*452984832 = 70622473379, B = 40678544666386, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 40678544666386 = 1 ∧ iter 234 366106901997473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40678544666386 ↔ P 366106901997473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 302685815. -/
theorem cell28_meet : iter 63 40678544666386 = iter 63 366106901997473 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 155: [1, 2, 3, 4, 8, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 357778 ≠ iter k 3220001 ∧
    iter k 718354 ≠ iter k 6465185 ∧
    iter k 1434898 ≠ iter k 12914081 ∧
    iter k 2867986 ≠ iter k 25811873 ∧
    iter k 45952786 ≠ iter k 413575073 ∧
    iter k 735604498 ≠ iter k 6620440481 ∧
    iter k 2932109074 ≠ iter k 26388981665 ∧
    iter k 23533481746 ≠ iter k 211801335713 ∧
    iter k 46862200594 ≠ iter k 421759805345 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ155
