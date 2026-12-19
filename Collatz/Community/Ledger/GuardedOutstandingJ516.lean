set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 516.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 516, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 516 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 516.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ516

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










/-- Cell 0 at j = 516: u = 0 + 516*2 = 1032, B = 594514, arrivals 97/97. -/
theorem cell0_arrivals :
    iter 97 594514 = 1 ∧ iter 97 5350625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594514 ↔ P 5350625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 51, value 6041. -/
theorem cell0_meet : iter 51 594514 = iter 51 5350625 := by
  decide +kernel
/-- Cell 1 at j = 516: u = 1 + 516*4 = 2065, B = 1189522, arrivals 49/114. -/
theorem cell1_arrivals :
    iter 49 1189522 = 1 ∧ iter 114 10705697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1189522 ↔ P 10705697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1189522 ≠ iter k 10705697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 516: u = 7 + 516*8 = 4135, B = 2381842, arrivals 126/115. -/
theorem cell2_arrivals :
    iter 126 2381842 = 1 ∧ iter 115 21436577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2381842 ↔ P 21436577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2381842 ≠ iter k 21436577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 516: u = 11 + 516*16 = 8267, B = 4761874, arrivals 116/181. -/
theorem cell3_arrivals :
    iter 116 4761874 = 1 ∧ iter 181 42856865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4761874 ↔ P 42856865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4761874 ≠ iter k 42856865 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 516: u = 19 + 516*32 = 16531, B = 9521938, arrivals 128/117. -/
theorem cell4_arrivals :
    iter 128 9521938 = 1 ∧ iter 117 85697441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9521938 ↔ P 85697441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9521938 ≠ iter k 85697441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 516: u = 3 + 516*64 = 33027, B = 19023634, arrivals 194/156. -/
theorem cell5_arrivals :
    iter 194 19023634 = 1 ∧ iter 156 171212705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19023634 ↔ P 171212705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 193, value 2. -/
theorem cell5_meet : iter 193 19023634 = iter 193 171212705 := by
  decide +kernel
/-- Cell 6 at j = 516: u = 99 + 516*128 = 66147, B = 38100754, arrivals 119/119. -/
theorem cell6_arrivals :
    iter 119 38100754 = 1 ∧ iter 119 342906785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38100754 ↔ P 342906785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 58, value 27218. -/
theorem cell6_meet : iter 58 38100754 = iter 58 342906785 := by
  decide +kernel
/-- Cell 7 at j = 516: u = 35 + 516*256 = 132131, B = 76107538, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 76107538 = 1 ∧ iter 101 684967841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76107538 ↔ P 684967841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7619348. -/
theorem cell7_meet : iter 16 76107538 = iter 16 684967841 := by
  decide +kernel
/-- Cell 8 at j = 516: u = 419 + 516*512 = 264611, B = 152416018, arrivals 105/162. -/
theorem cell8_arrivals :
    iter 105 152416018 = 1 ∧ iter 162 1371744161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152416018 ↔ P 1371744161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 152416018 ≠ iter k 1371744161 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 516: u = 675 + 516*1024 = 529059, B = 304738066, arrivals 236/114. -/
theorem cell9_arrivals :
    iter 236 304738066 = 1 ∧ iter 114 2742642593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304738066 ↔ P 2742642593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 235, value 2. -/
theorem cell9_meet : iter 235 304738066 = iter 235 2742642593 := by
  decide +kernel
/-- Cell 10 at j = 516: u = 163 + 516*2048 = 1056931, B = 608792338, arrivals 107/107. -/
theorem cell10_arrivals :
    iter 107 608792338 = 1 ∧ iter 107 5479131041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608792338 ↔ P 5479131041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 56, value 21476. -/
theorem cell10_meet : iter 56 608792338 = iter 56 5479131041 := by
  decide +kernel
/-- Cell 11 at j = 516: u = 1187 + 516*4096 = 2114723, B = 1218080530, arrivals 108/108. -/
theorem cell11_arrivals :
    iter 108 1218080530 = 1 ∧ iter 108 10962724769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218080530 ↔ P 10962724769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 543206. -/
theorem cell11_meet : iter 46 1218080530 = iter 46 10962724769 := by
  decide +kernel
/-- Cell 12 at j = 516: u = 7331 + 516*8192 = 4234403, B = 2439016210, arrivals 106/125. -/
theorem cell12_arrivals :
    iter 106 2439016210 = 1 ∧ iter 125 21951145889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2439016210 ↔ P 21951145889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2439016210 ≠ iter k 21951145889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 516: u = 3235 + 516*16384 = 8457379, B = 4871450386, arrivals 164/164. -/
theorem cell13_arrivals :
    iter 164 4871450386 = 1 ∧ iter 164 43843053473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4871450386 ↔ P 43843053473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 128, value 443. -/
theorem cell13_meet : iter 128 4871450386 = iter 128 43843053473 := by
  decide +kernel
/-- Cell 14 at j = 516: u = 11427 + 516*32768 = 16919715, B = 9745755922, arrivals 127/165. -/
theorem cell14_arrivals :
    iter 127 9745755922 = 1 ∧ iter 165 87711803297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9745755922 ↔ P 87711803297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 164, value 2. -/
theorem cell14_meet : iter 164 9745755922 = iter 164 87711803297 := by
  decide +kernel
/-- Cell 16 at j = 516: u = 27811 + 516*131072 = 67660963, B = 38972714770, arrivals 194/159. -/
theorem cell16_arrivals :
    iter 194 38972714770 = 1 ∧ iter 159 350754432929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38972714770 ↔ P 350754432929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 38972714770 ≠ iter k 350754432929 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 516: u = 224419 + 516*262144 = 135490723, B = 78042656530, arrivals 114/206. -/
theorem cell17_arrivals :
    iter 114 78042656530 = 1 ∧ iter 206 702383908769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78042656530 ↔ P 702383908769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 205, value 2. -/
theorem cell17_meet : iter 205 78042656530 = iter 205 702383908769 := by
  decide +kernel
/-- Cell 18 at j = 516: u = 93347 + 516*524288 = 270625955, B = 155880550162, arrivals 188/131. -/
theorem cell18_arrivals :
    iter 188 155880550162 = 1 ∧ iter 131 1402924951457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155880550162 ↔ P 1402924951457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 155880550162 ≠ iter k 1402924951457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 516: u = 409824419 + 516*452984832 = 234149997731, B = 134870398693138, arrivals 174/231. -/
theorem cell28_arrivals :
    iter 174 134870398693138 = 1 ∧ iter 231 1213833588238241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134870398693138 ↔ P 1213833588238241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 134870398693138 ≠ iter k 1213833588238241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 516: [1, 2, 3, 4, 8, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1189522 ≠ iter k 10705697 ∧
    iter k 2381842 ≠ iter k 21436577 ∧
    iter k 4761874 ≠ iter k 42856865 ∧
    iter k 9521938 ≠ iter k 85697441 ∧
    iter k 152416018 ≠ iter k 1371744161 ∧
    iter k 2439016210 ≠ iter k 21951145889 ∧
    iter k 38972714770 ≠ iter k 350754432929 ∧
    iter k 155880550162 ≠ iter k 1402924951457 ∧
    iter k 134870398693138 ≠ iter k 1213833588238241 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ516
