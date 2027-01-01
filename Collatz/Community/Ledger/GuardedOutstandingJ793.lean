set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 793.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 793, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 793 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 793.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ793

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










/-- Cell 0 at j = 793: u = 0 + 793*2 = 1586, B = 913618, arrivals 104/93. -/
theorem cell0_arrivals :
    iter 104 913618 = 1 ∧ iter 93 8222561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913618 ↔ P 8222561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 913618 ≠ iter k 8222561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 793: u = 1 + 793*4 = 3173, B = 1827730, arrivals 67/143. -/
theorem cell1_arrivals :
    iter 67 1827730 = 1 ∧ iter 143 16449569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1827730 ↔ P 16449569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 1827730 = iter 142 16449569 := by
  decide +kernel
/-- Cell 2 at j = 793: u = 7 + 793*8 = 6351, B = 3658258, arrivals 133/114. -/
theorem cell2_arrivals :
    iter 133 3658258 = 1 ∧ iter 114 32924321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3658258 ↔ P 32924321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3658258 ≠ iter k 32924321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 793: u = 11 + 793*16 = 12699, B = 7314706, arrivals 172/145. -/
theorem cell3_arrivals :
    iter 172 7314706 = 1 ∧ iter 145 65832353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7314706 ↔ P 65832353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7314706 ≠ iter k 65832353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 793: u = 19 + 793*32 = 25395, B = 14627602, arrivals 127/100. -/
theorem cell4_arrivals :
    iter 127 14627602 = 1 ∧ iter 100 131648417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14627602 ↔ P 131648417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14627602 ≠ iter k 131648417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 793: u = 3 + 793*64 = 50755, B = 29234962, arrivals 174/147. -/
theorem cell5_arrivals :
    iter 174 29234962 = 1 ∧ iter 147 263114657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29234962 ↔ P 263114657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 29234962 ≠ iter k 263114657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 793: u = 99 + 793*128 = 101603, B = 58523410, arrivals 102/164. -/
theorem cell6_arrivals :
    iter 102 58523410 = 1 ∧ iter 164 526710689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58523410 ↔ P 526710689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 58523410 = iter 163 526710689 := by
  decide +kernel
/-- Cell 7 at j = 793: u = 35 + 793*256 = 203043, B = 116952850, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 116952850 = 1 ∧ iter 111 1052575649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116952850 ↔ P 1052575649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 17562737. -/
theorem cell7_meet : iter 17 116952850 = iter 17 1052575649 := by
  decide +kernel
/-- Cell 8 at j = 793: u = 419 + 793*512 = 406435, B = 234106642, arrivals 120/101. -/
theorem cell8_arrivals :
    iter 120 234106642 = 1 ∧ iter 101 2106959777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234106642 ↔ P 2106959777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 234106642 ≠ iter k 2106959777 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 793: u = 675 + 793*1024 = 812707, B = 468119314, arrivals 67/67. -/
theorem cell9_arrivals :
    iter 67 468119314 = 1 ∧ iter 67 4213073825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468119314 ↔ P 4213073825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 195491. -/
theorem cell9_meet : iter 35 468119314 = iter 35 4213073825 := by
  decide +kernel
/-- Cell 10 at j = 793: u = 163 + 793*2048 = 1624227, B = 935554834, arrivals 114/198. -/
theorem cell10_arrivals :
    iter 114 935554834 = 1 ∧ iter 198 8419993505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935554834 ↔ P 8419993505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 935554834 = iter 197 8419993505 := by
  decide +kernel
/-- Cell 11 at j = 793: u = 1187 + 793*4096 = 3249315, B = 1871605522, arrivals 226/85. -/
theorem cell11_arrivals :
    iter 226 1871605522 = 1 ∧ iter 85 16844449697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1871605522 ↔ P 16844449697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1871605522 ≠ iter k 16844449697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 793: u = 7331 + 793*8192 = 6503587, B = 3746066194, arrivals 105/162. -/
theorem cell12_arrivals :
    iter 105 3746066194 = 1 ∧ iter 162 33714595745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3746066194 ↔ P 33714595745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3746066194 ≠ iter k 33714595745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 793: u = 3235 + 793*16384 = 12995747, B = 7485550354, arrivals 109/125. -/
theorem cell13_arrivals :
    iter 109 7485550354 = 1 ∧ iter 125 67369953185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7485550354 ↔ P 67369953185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 124, value 2. -/
theorem cell13_meet : iter 124 7485550354 = iter 124 67369953185 := by
  decide +kernel
/-- Cell 14 at j = 793: u = 11427 + 793*32768 = 25996451, B = 14973955858, arrivals 140/110. -/
theorem cell14_arrivals :
    iter 140 14973955858 = 1 ∧ iter 110 134765602721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14973955858 ↔ P 134765602721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 2. -/
theorem cell14_meet : iter 139 14973955858 = iter 139 134765602721 := by
  decide +kernel
/-- Cell 16 at j = 793: u = 27811 + 793*131072 = 103967907, B = 59885514514, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 59885514514 = 1 ∧ iter 128 538969630625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59885514514 ↔ P 538969630625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 25008680. -/
theorem cell16_meet : iter 35 59885514514 = iter 35 538969630625 := by
  decide +kernel
/-- Cell 17 at j = 793: u = 224419 + 793*262144 = 208104611, B = 119868256018, arrivals 110/129. -/
theorem cell17_arrivals :
    iter 110 119868256018 = 1 ∧ iter 129 1078814304161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119868256018 ↔ P 1078814304161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 119868256018 ≠ iter k 1078814304161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 793: u = 93347 + 793*524288 = 415853731, B = 239531749138, arrivals 144/244. -/
theorem cell18_arrivals :
    iter 144 239531749138 = 1 ∧ iter 244 2155785742241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239531749138 ↔ P 2155785742241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 239531749138 = iter 243 2155785742241 := by
  decide +kernel
/-- Cell 28 at j = 793: u = 409824419 + 793*452984832 = 359626796195, B = 207145034608402, arrivals 181/181. -/
theorem cell28_arrivals :
    iter 181 207145034608402 = 1 ∧ iter 181 1864305311475617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207145034608402 ↔ P 1864305311475617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 43252728023. -/
theorem cell28_meet : iter 36 207145034608402 = iter 36 1864305311475617 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 793: [0, 2, 3, 4, 5, 8, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 913618 ≠ iter k 8222561 ∧
    iter k 3658258 ≠ iter k 32924321 ∧
    iter k 7314706 ≠ iter k 65832353 ∧
    iter k 14627602 ≠ iter k 131648417 ∧
    iter k 29234962 ≠ iter k 263114657 ∧
    iter k 234106642 ≠ iter k 2106959777 ∧
    iter k 1871605522 ≠ iter k 16844449697 ∧
    iter k 3746066194 ≠ iter k 33714595745 ∧
    iter k 119868256018 ≠ iter k 1078814304161 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ793
