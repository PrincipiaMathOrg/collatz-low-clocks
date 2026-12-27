set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 853.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 853, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 853 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 853.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ853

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










/-- Cell 0 at j = 853: u = 0 + 853*2 = 1706, B = 982738, arrivals 55/82. -/
theorem cell0_arrivals :
    iter 55 982738 = 1 ∧ iter 82 8844641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982738 ↔ P 8844641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 982738 ≠ iter k 8844641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 853: u = 1 + 853*4 = 3413, B = 1965970, arrivals 113/83. -/
theorem cell1_arrivals :
    iter 113 1965970 = 1 ∧ iter 83 17693729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1965970 ↔ P 17693729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 1965970 = iter 112 17693729 := by
  decide +kernel
/-- Cell 2 at j = 853: u = 7 + 853*8 = 6831, B = 3934738, arrivals 76/65. -/
theorem cell2_arrivals :
    iter 76 3934738 = 1 ∧ iter 65 35412641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3934738 ↔ P 35412641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3934738 ≠ iter k 35412641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 853: u = 11 + 853*16 = 13659, B = 7867666, arrivals 99/77. -/
theorem cell3_arrivals :
    iter 99 7867666 = 1 ∧ iter 77 70808993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7867666 ↔ P 70808993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 98, value 2. -/
theorem cell3_meet : iter 98 7867666 = iter 98 70808993 := by
  decide +kernel
/-- Cell 4 at j = 853: u = 19 + 853*32 = 27315, B = 15733522, arrivals 100/100. -/
theorem cell4_arrivals :
    iter 100 15733522 = 1 ∧ iter 100 141601697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15733522 ↔ P 141601697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 79922. -/
theorem cell4_meet : iter 52 15733522 = iter 52 141601697 := by
  decide +kernel
/-- Cell 5 at j = 853: u = 3 + 853*64 = 54595, B = 31446802, arrivals 247/60. -/
theorem cell5_arrivals :
    iter 247 31446802 = 1 ∧ iter 60 283021217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31446802 ↔ P 283021217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 31446802 ≠ iter k 283021217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 853: u = 99 + 853*128 = 109283, B = 62947090, arrivals 118/88. -/
theorem cell6_arrivals :
    iter 118 62947090 = 1 ∧ iter 88 566523809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62947090 ↔ P 566523809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 2. -/
theorem cell6_meet : iter 117 62947090 = iter 117 566523809 := by
  decide +kernel
/-- Cell 7 at j = 853: u = 35 + 853*256 = 218403, B = 125800210, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 125800210 = 1 ∧ iter 146 1132201889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125800210 ↔ P 1132201889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 1494335. -/
theorem cell7_meet : iter 27 125800210 = iter 27 1132201889 := by
  decide +kernel
/-- Cell 8 at j = 853: u = 419 + 853*512 = 437155, B = 251801362, arrivals 82/82. -/
theorem cell8_arrivals :
    iter 82 251801362 = 1 ∧ iter 82 2266212257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251801362 ↔ P 2266212257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 54, value 11846. -/
theorem cell8_meet : iter 54 251801362 = iter 54 2266212257 := by
  decide +kernel
/-- Cell 9 at j = 853: u = 675 + 853*1024 = 874147, B = 503508754, arrivals 121/121. -/
theorem cell9_arrivals :
    iter 121 503508754 = 1 ∧ iter 121 4531578785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503508754 ↔ P 4531578785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 10632881. -/
theorem cell9_meet : iter 23 503508754 = iter 23 4531578785 := by
  decide +kernel
/-- Cell 10 at j = 853: u = 163 + 853*2048 = 1747107, B = 1006333714, arrivals 252/176. -/
theorem cell10_arrivals :
    iter 252 1006333714 = 1 ∧ iter 176 9057003425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006333714 ↔ P 9057003425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 251, value 2. -/
theorem cell10_meet : iter 251 1006333714 = iter 251 9057003425 := by
  decide +kernel
/-- Cell 11 at j = 853: u = 1187 + 853*4096 = 3495075, B = 2013163282, arrivals 131/123. -/
theorem cell11_arrivals :
    iter 131 2013163282 = 1 ∧ iter 123 18118469537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2013163282 ↔ P 18118469537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 130, value 2. -/
theorem cell11_meet : iter 130 2013163282 = iter 130 18118469537 := by
  decide +kernel
/-- Cell 12 at j = 853: u = 7331 + 853*8192 = 6995107, B = 4029181714, arrivals 197/197. -/
theorem cell12_arrivals :
    iter 197 4029181714 = 1 ∧ iter 197 36262635425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4029181714 ↔ P 36262635425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 64, value 3642671. -/
theorem cell12_meet : iter 64 4029181714 = iter 64 36262635425 := by
  decide +kernel
/-- Cell 13 at j = 853: u = 3235 + 853*16384 = 13978787, B = 8051781394, arrivals 114/144. -/
theorem cell13_arrivals :
    iter 114 8051781394 = 1 ∧ iter 144 72466032545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8051781394 ↔ P 72466032545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 8051781394 = iter 143 72466032545 := by
  decide +kernel
/-- Cell 14 at j = 853: u = 11427 + 853*32768 = 27962531, B = 16106417938, arrivals 172/180. -/
theorem cell14_arrivals :
    iter 172 16106417938 = 1 ∧ iter 180 144957761441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16106417938 ↔ P 144957761441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 2. -/
theorem cell14_meet : iter 179 16106417938 = iter 179 144957761441 := by
  decide +kernel
/-- Cell 16 at j = 853: u = 27811 + 853*131072 = 111832227, B = 64415362834, arrivals 147/220. -/
theorem cell16_arrivals :
    iter 147 64415362834 = 1 ∧ iter 220 579738265505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64415362834 ↔ P 579738265505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 64415362834 ≠ iter k 579738265505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 853: u = 224419 + 853*262144 = 223833251, B = 128927952658, arrivals 137/113. -/
theorem cell17_arrivals :
    iter 137 128927952658 = 1 ∧ iter 113 1160351573921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128927952658 ↔ P 1160351573921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 136, value 2. -/
theorem cell17_meet : iter 136 128927952658 = iter 136 1160351573921 := by
  decide +kernel
/-- Cell 18 at j = 853: u = 93347 + 853*524288 = 447311011, B = 257651142418, arrivals 203/203. -/
theorem cell18_arrivals :
    iter 203 257651142418 = 1 ∧ iter 203 2318860281761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257651142418 ↔ P 2318860281761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 128, value 290. -/
theorem cell18_meet : iter 128 257651142418 = iter 128 2318860281761 := by
  decide +kernel
/-- Cell 28 at j = 853: u = 409824419 + 853*452984832 = 386805886115, B = 222800190402322, arrivals 246/246. -/
theorem cell28_arrivals :
    iter 246 222800190402322 = 1 ∧ iter 246 2005201713620897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222800190402322 ↔ P 2005201713620897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 92, value 14769641. -/
theorem cell28_meet : iter 92 222800190402322 = iter 92 2005201713620897 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 853: [0, 2, 5, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 982738 ≠ iter k 8844641 ∧
    iter k 3934738 ≠ iter k 35412641 ∧
    iter k 31446802 ≠ iter k 283021217 ∧
    iter k 64415362834 ≠ iter k 579738265505 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ853
