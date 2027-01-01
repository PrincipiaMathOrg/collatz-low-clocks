set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 649.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 649, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 649 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 649.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ649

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










/-- Cell 0 at j = 649: u = 0 + 649*2 = 1298, B = 747730, arrivals 61/159. -/
theorem cell0_arrivals :
    iter 61 747730 = 1 ∧ iter 159 6729569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747730 ↔ P 6729569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 158, value 2. -/
theorem cell0_meet : iter 158 747730 = iter 158 6729569 := by
  decide +kernel
/-- Cell 1 at j = 649: u = 1 + 649*4 = 2597, B = 1495954, arrivals 81/92. -/
theorem cell1_arrivals :
    iter 81 1495954 = 1 ∧ iter 92 13463585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1495954 ↔ P 13463585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1495954 ≠ iter k 13463585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 649: u = 7 + 649*8 = 5199, B = 2994706, arrivals 147/109. -/
theorem cell2_arrivals :
    iter 147 2994706 = 1 ∧ iter 109 26952353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2994706 ↔ P 26952353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 2994706 = iter 146 26952353 := by
  decide +kernel
/-- Cell 3 at j = 649: u = 11 + 649*16 = 10395, B = 5987602, arrivals 110/83. -/
theorem cell3_arrivals :
    iter 110 5987602 = 1 ∧ iter 83 53888417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5987602 ↔ P 53888417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5987602 ≠ iter k 53888417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 649: u = 19 + 649*32 = 20787, B = 11973394, arrivals 79/111. -/
theorem cell4_arrivals :
    iter 79 11973394 = 1 ∧ iter 111 107760545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11973394 ↔ P 107760545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 11973394 = iter 110 107760545 := by
  decide +kernel
/-- Cell 5 at j = 649: u = 3 + 649*64 = 41539, B = 23926546, arrivals 80/80. -/
theorem cell5_arrivals :
    iter 80 23926546 = 1 ∧ iter 80 215338913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23926546 ↔ P 215338913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 96032. -/
theorem cell5_meet : iter 46 23926546 = iter 46 215338913 := by
  decide +kernel
/-- Cell 6 at j = 649: u = 99 + 649*128 = 83171, B = 47906578, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 47906578 = 1 ∧ iter 86 431159201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47906578 ↔ P 431159201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 53, value 13520. -/
theorem cell6_meet : iter 53 47906578 = iter 53 431159201 := by
  decide +kernel
/-- Cell 7 at j = 649: u = 35 + 649*256 = 166179, B = 95719186, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 95719186 = 1 ∧ iter 87 861472673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95719186 ↔ P 861472673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 14374091. -/
theorem cell7_meet : iter 17 95719186 = iter 17 861472673 := by
  decide +kernel
/-- Cell 8 at j = 649: u = 419 + 649*512 = 332707, B = 191639314, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 191639314 = 1 ∧ iter 99 1724753825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191639314 ↔ P 1724753825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 10791884. -/
theorem cell8_meet : iter 20 191639314 = iter 20 1724753825 := by
  decide +kernel
/-- Cell 9 at j = 649: u = 675 + 649*1024 = 665251, B = 383184658, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 383184658 = 1 ∧ iter 127 3448661921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383184658 ↔ P 3448661921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 10789238. -/
theorem cell9_meet : iter 21 383184658 = iter 21 3448661921 := by
  decide +kernel
/-- Cell 10 at j = 649: u = 163 + 649*2048 = 1329315, B = 765685522, arrivals 147/147. -/
theorem cell10_arrivals :
    iter 147 765685522 = 1 ∧ iter 147 6891169697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765685522 ↔ P 6891169697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 38, value 3237536. -/
theorem cell10_meet : iter 38 765685522 = iter 38 6891169697 := by
  decide +kernel
/-- Cell 11 at j = 649: u = 1187 + 649*4096 = 2659491, B = 1531866898, arrivals 102/167. -/
theorem cell11_arrivals :
    iter 102 1531866898 = 1 ∧ iter 167 13786802081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1531866898 ↔ P 13786802081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1531866898 ≠ iter k 13786802081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 649: u = 7331 + 649*8192 = 5323939, B = 3066588946, arrivals 119/130. -/
theorem cell12_arrivals :
    iter 119 3066588946 = 1 ∧ iter 130 27599300513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3066588946 ↔ P 27599300513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3066588946 ≠ iter k 27599300513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 649: u = 3235 + 649*16384 = 10636451, B = 6126595858, arrivals 188/215. -/
theorem cell13_arrivals :
    iter 188 6126595858 = 1 ∧ iter 215 55139362721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6126595858 ↔ P 55139362721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6126595858 ≠ iter k 55139362721 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 649: u = 11427 + 649*32768 = 21277859, B = 12256046866, arrivals 89/216. -/
theorem cell14_arrivals :
    iter 89 12256046866 = 1 ∧ iter 216 110304421793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12256046866 ↔ P 110304421793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12256046866 ≠ iter k 110304421793 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 649: u = 27811 + 649*131072 = 85093539, B = 49013878546, arrivals 107/180. -/
theorem cell16_arrivals :
    iter 107 49013878546 = 1 ∧ iter 180 441124906913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49013878546 ↔ P 441124906913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 49013878546 ≠ iter k 441124906913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 649: u = 224419 + 649*262144 = 170355875, B = 98124984082, arrivals 108/192. -/
theorem cell17_arrivals :
    iter 108 98124984082 = 1 ∧ iter 192 883124856737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98124984082 ↔ P 883124856737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 191, value 2. -/
theorem cell17_meet : iter 191 98124984082 = iter 191 883124856737 := by
  decide +kernel
/-- Cell 18 at j = 649: u = 93347 + 649*524288 = 340356259, B = 196045205266, arrivals 98/163. -/
theorem cell18_arrivals :
    iter 98 196045205266 = 1 ∧ iter 163 1764406847393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196045205266 ↔ P 1764406847393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 196045205266 ≠ iter k 1764406847393 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 649: u = 409824419 + 649*452984832 = 294396980387, B = 169572660702994, arrivals 168/168. -/
theorem cell28_arrivals :
    iter 168 169572660702994 = 1 ∧ iter 168 1526153946326945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169572660702994 ↔ P 1526153946326945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 79666792022. -/
theorem cell28_meet : iter 38 169572660702994 = iter 38 1526153946326945 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 649: [1, 3, 11, 12, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1495954 ≠ iter k 13463585 ∧
    iter k 5987602 ≠ iter k 53888417 ∧
    iter k 1531866898 ≠ iter k 13786802081 ∧
    iter k 3066588946 ≠ iter k 27599300513 ∧
    iter k 6126595858 ≠ iter k 55139362721 ∧
    iter k 12256046866 ≠ iter k 110304421793 ∧
    iter k 49013878546 ≠ iter k 441124906913 ∧
    iter k 196045205266 ≠ iter k 1764406847393 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ649
