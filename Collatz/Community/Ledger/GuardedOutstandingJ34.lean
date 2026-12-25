set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 34.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 34, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 34 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 34.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ34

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










/-- Cell 0 at j = 34: u = 0 + 34*2 = 68, B = 39250, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 39250 = 1 ∧ iter 98 353249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39250 ↔ P 353249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 56, value 1010. -/
theorem cell0_meet : iter 56 39250 = iter 56 353249 := by
  decide +kernel
/-- Cell 1 at j = 34: u = 1 + 34*4 = 137, B = 78994, arrivals 110/45. -/
theorem cell1_arrivals :
    iter 110 78994 = 1 ∧ iter 45 710945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78994 ↔ P 710945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 78994 ≠ iter k 710945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 34: u = 7 + 34*8 = 279, B = 160786, arrivals 65/138. -/
theorem cell2_arrivals :
    iter 65 160786 = 1 ∧ iter 138 1447073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160786 ↔ P 1447073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 160786 ≠ iter k 1447073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 34: u = 11 + 34*16 = 555, B = 319762, arrivals 74/74. -/
theorem cell3_arrivals :
    iter 74 319762 = 1 ∧ iter 74 2877857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319762 ↔ P 2877857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 902. -/
theorem cell3_meet : iter 37 319762 = iter 37 2877857 := by
  decide +kernel
/-- Cell 4 at j = 34: u = 19 + 34*32 = 1107, B = 637714, arrivals 83/59. -/
theorem cell4_arrivals :
    iter 83 637714 = 1 ∧ iter 59 5739425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637714 ↔ P 5739425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 82, value 2. -/
theorem cell4_meet : iter 82 637714 = iter 82 5739425 := by
  decide +kernel
/-- Cell 5 at j = 34: u = 3 + 34*64 = 2179, B = 1255186, arrivals 87/76. -/
theorem cell5_arrivals :
    iter 87 1255186 = 1 ∧ iter 76 11296673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1255186 ↔ P 11296673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 1255186 ≠ iter k 11296673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 34: u = 99 + 34*128 = 4451, B = 2563858, arrivals 169/226. -/
theorem cell6_arrivals :
    iter 169 2563858 = 1 ∧ iter 226 23074721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2563858 ↔ P 23074721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 2563858 ≠ iter k 23074721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 34: u = 35 + 34*256 = 8739, B = 5033746, arrivals 105/116. -/
theorem cell7_arrivals :
    iter 105 5033746 = 1 ∧ iter 116 45303713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5033746 ↔ P 45303713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 5033746 ≠ iter k 45303713 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 34: u = 419 + 34*512 = 17827, B = 10268434, arrivals 171/79. -/
theorem cell8_arrivals :
    iter 171 10268434 = 1 ∧ iter 79 92415905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10268434 ↔ P 92415905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 10268434 = iter 170 92415905 := by
  decide +kernel
/-- Cell 9 at j = 34: u = 675 + 34*1024 = 35491, B = 20442898, arrivals 118/164. -/
theorem cell9_arrivals :
    iter 118 20442898 = 1 ∧ iter 164 183986081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20442898 ↔ P 183986081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 20442898 = iter 163 183986081 := by
  decide +kernel
/-- Cell 10 at j = 34: u = 163 + 34*2048 = 69795, B = 40202002, arrivals 81/111. -/
theorem cell10_arrivals :
    iter 81 40202002 = 1 ∧ iter 111 361818017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40202002 ↔ P 361818017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 110, value 2. -/
theorem cell10_meet : iter 110 40202002 = iter 110 361818017 := by
  decide +kernel
/-- Cell 11 at j = 34: u = 1187 + 34*4096 = 140451, B = 80899858, arrivals 158/161. -/
theorem cell11_arrivals :
    iter 158 80899858 = 1 ∧ iter 161 728098721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80899858 ↔ P 728098721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 80899858 ≠ iter k 728098721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 34: u = 7331 + 34*8192 = 285859, B = 164654866, arrivals 129/91. -/
theorem cell12_arrivals :
    iter 129 164654866 = 1 ∧ iter 91 1481893793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164654866 ↔ P 1481893793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 128, value 2. -/
theorem cell12_meet : iter 128 164654866 = iter 128 1481893793 := by
  decide +kernel
/-- Cell 13 at j = 34: u = 3235 + 34*16384 = 560291, B = 322727698, arrivals 114/168. -/
theorem cell13_arrivals :
    iter 114 322727698 = 1 ∧ iter 168 2904549281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322727698 ↔ P 2904549281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 322727698 = iter 167 2904549281 := by
  decide +kernel
/-- Cell 14 at j = 34: u = 11427 + 34*32768 = 1125539, B = 648310546, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 648310546 = 1 ∧ iter 134 5834794913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648310546 ↔ P 5834794913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 111, value 3530. -/
theorem cell14_meet : iter 111 648310546 = iter 111 5834794913 := by
  decide +kernel
/-- Cell 16 at j = 34: u = 27811 + 34*131072 = 4484259, B = 2582933266, arrivals 171/114. -/
theorem cell16_arrivals :
    iter 171 2582933266 = 1 ∧ iter 114 23246399393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2582933266 ↔ P 23246399393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 2582933266 ≠ iter k 23246399393 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 34: u = 224419 + 34*262144 = 9137315, B = 5263093522, arrivals 161/134. -/
theorem cell17_arrivals :
    iter 161 5263093522 = 1 ∧ iter 134 47367841697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5263093522 ↔ P 47367841697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 5263093522 ≠ iter k 47367841697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 34: u = 93347 + 34*524288 = 17919139, B = 10321424146, arrivals 168/119. -/
theorem cell18_arrivals :
    iter 168 10321424146 = 1 ∧ iter 119 92892817313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10321424146 ↔ P 92892817313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 10321424146 ≠ iter k 92892817313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 34: u = 409824419 + 34*452984832 = 15811308707, B = 9107313815314, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 9107313815314 = 1 ∧ iter 186 81965824337825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9107313815314 ↔ P 81965824337825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 105, value 1450595. -/
theorem cell28_meet : iter 105 9107313815314 = iter 105 81965824337825 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 34: [1, 2, 5, 6, 7, 11, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 78994 ≠ iter k 710945 ∧
    iter k 160786 ≠ iter k 1447073 ∧
    iter k 1255186 ≠ iter k 11296673 ∧
    iter k 2563858 ≠ iter k 23074721 ∧
    iter k 5033746 ≠ iter k 45303713 ∧
    iter k 80899858 ≠ iter k 728098721 ∧
    iter k 2582933266 ≠ iter k 23246399393 ∧
    iter k 5263093522 ≠ iter k 47367841697 ∧
    iter k 10321424146 ≠ iter k 92892817313 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ34
