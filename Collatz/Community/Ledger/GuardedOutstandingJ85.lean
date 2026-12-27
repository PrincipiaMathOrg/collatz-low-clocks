set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 85.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 85, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 85 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 85.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ85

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










/-- Cell 0 at j = 85: u = 0 + 85*2 = 170, B = 98002, arrivals 47/96. -/
theorem cell0_arrivals :
    iter 47 98002 = 1 ∧ iter 96 882017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98002 ↔ P 882017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 98002 ≠ iter k 882017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 85: u = 1 + 85*4 = 341, B = 196498, arrivals 86/113. -/
theorem cell1_arrivals :
    iter 86 196498 = 1 ∧ iter 113 1768481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196498 ↔ P 1768481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 196498 ≠ iter k 1768481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 85: u = 7 + 85*8 = 687, B = 395794, arrivals 68/98. -/
theorem cell2_arrivals :
    iter 68 395794 = 1 ∧ iter 98 3562145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395794 ↔ P 3562145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 395794 = iter 97 3562145 := by
  decide +kernel
/-- Cell 3 at j = 85: u = 11 + 85*16 = 1371, B = 789778, arrivals 99/126. -/
theorem cell3_arrivals :
    iter 99 789778 = 1 ∧ iter 126 7108001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789778 ↔ P 7108001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 789778 ≠ iter k 7108001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 85: u = 19 + 85*32 = 2739, B = 1577746, arrivals 146/116. -/
theorem cell4_arrivals :
    iter 146 1577746 = 1 ∧ iter 116 14199713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1577746 ↔ P 14199713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 1577746 = iter 145 14199713 := by
  decide +kernel
/-- Cell 5 at j = 85: u = 3 + 85*64 = 5443, B = 3135250, arrivals 212/90. -/
theorem cell5_arrivals :
    iter 212 3135250 = 1 ∧ iter 90 28217249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3135250 ↔ P 28217249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 211, value 2. -/
theorem cell5_meet : iter 211 3135250 = iter 211 28217249 := by
  decide +kernel
/-- Cell 6 at j = 85: u = 99 + 85*128 = 10979, B = 6323986, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 6323986 = 1 ∧ iter 102 56915873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6323986 ↔ P 56915873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 225362. -/
theorem cell6_meet : iter 27 6323986 = iter 27 56915873 := by
  decide +kernel
/-- Cell 7 at j = 85: u = 35 + 85*256 = 21795, B = 12554002, arrivals 149/92. -/
theorem cell7_arrivals :
    iter 149 12554002 = 1 ∧ iter 92 112986017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12554002 ↔ P 112986017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 12554002 ≠ iter k 112986017 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 85: u = 419 + 85*512 = 43939, B = 25308946, arrivals 158/177. -/
theorem cell8_arrivals :
    iter 158 25308946 = 1 ∧ iter 177 227780513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25308946 ↔ P 227780513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 25308946 ≠ iter k 227780513 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 85: u = 675 + 85*1024 = 87715, B = 50523922, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 50523922 = 1 ∧ iter 140 454715297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50523922 ↔ P 454715297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 1066943. -/
theorem cell9_meet : iter 23 50523922 = iter 23 454715297 := by
  decide +kernel
/-- Cell 10 at j = 85: u = 163 + 85*2048 = 174243, B = 100364050, arrivals 122/95. -/
theorem cell10_arrivals :
    iter 122 100364050 = 1 ∧ iter 95 903276449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100364050 ↔ P 903276449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 100364050 ≠ iter k 903276449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 85: u = 1187 + 85*4096 = 349347, B = 201223954, arrivals 180/123. -/
theorem cell11_arrivals :
    iter 180 201223954 = 1 ∧ iter 123 1811015585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201223954 ↔ P 1811015585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 201223954 ≠ iter k 1811015585 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 85: u = 7331 + 85*8192 = 703651, B = 405303058, arrivals 189/284. -/
theorem cell12_arrivals :
    iter 189 405303058 = 1 ∧ iter 284 3647727521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405303058 ↔ P 3647727521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 405303058 ≠ iter k 3647727521 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 85: u = 3235 + 85*16384 = 1395875, B = 804024082, arrivals 136/136. -/
theorem cell13_arrivals :
    iter 136 804024082 = 1 ∧ iter 136 7236216737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804024082 ↔ P 7236216737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 283304. -/
theorem cell13_meet : iter 40 804024082 = iter 40 7236216737 := by
  decide +kernel
/-- Cell 14 at j = 85: u = 11427 + 85*32768 = 2796707, B = 1610903314, arrivals 80/129. -/
theorem cell14_arrivals :
    iter 80 1610903314 = 1 ∧ iter 129 14498129825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1610903314 ↔ P 14498129825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1610903314 ≠ iter k 14498129825 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 85: u = 27811 + 85*131072 = 11168931, B = 6433304338, arrivals 158/166. -/
theorem cell16_arrivals :
    iter 158 6433304338 = 1 ∧ iter 166 57899739041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6433304338 ↔ P 57899739041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 165, value 2. -/
theorem cell16_meet : iter 165 6433304338 = iter 165 57899739041 := by
  decide +kernel
/-- Cell 17 at j = 85: u = 224419 + 85*262144 = 22506659, B = 12963835666, arrivals 121/151. -/
theorem cell17_arrivals :
    iter 121 12963835666 = 1 ∧ iter 151 116674520993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12963835666 ↔ P 116674520993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 150, value 2. -/
theorem cell17_meet : iter 150 12963835666 = iter 150 116674520993 := by
  decide +kernel
/-- Cell 18 at j = 85: u = 93347 + 85*524288 = 44657827, B = 25722908434, arrivals 141/152. -/
theorem cell18_arrivals :
    iter 141 25722908434 = 1 ∧ iter 152 231506175905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25722908434 ↔ P 231506175905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 25722908434 ≠ iter k 231506175905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 85: u = 409824419 + 85*452984832 = 38913535139, B = 22414196240146, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 22414196240146 = 1 ∧ iter 211 201727766161313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22414196240146 ↔ P 201727766161313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 7420916. -/
theorem cell28_meet : iter 77 22414196240146 = iter 77 201727766161313 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 85: [0, 1, 3, 7, 8, 10, 11, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 98002 ≠ iter k 882017 ∧
    iter k 196498 ≠ iter k 1768481 ∧
    iter k 789778 ≠ iter k 7108001 ∧
    iter k 12554002 ≠ iter k 112986017 ∧
    iter k 25308946 ≠ iter k 227780513 ∧
    iter k 100364050 ≠ iter k 903276449 ∧
    iter k 201223954 ≠ iter k 1811015585 ∧
    iter k 405303058 ≠ iter k 3647727521 ∧
    iter k 1610903314 ≠ iter k 14498129825 ∧
    iter k 25722908434 ≠ iter k 231506175905 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ85
