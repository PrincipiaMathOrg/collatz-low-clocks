set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1997.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1997, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1997 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1997.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1997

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










/-- Cell 0 at j = 1997: u = 0 + 1997*2 = 3994, B = 2300626, arrivals 69/121. -/
theorem cell0_arrivals :
    iter 69 2300626 = 1 ∧ iter 121 20705633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2300626 ↔ P 20705633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 120, value 2. -/
theorem cell0_meet : iter 120 2300626 = iter 120 20705633 := by
  decide +kernel
/-- Cell 1 at j = 1997: u = 1 + 1997*4 = 7989, B = 4601746, arrivals 146/146. -/
theorem cell1_arrivals :
    iter 146 4601746 = 1 ∧ iter 146 41415713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4601746 ↔ P 41415713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 20. -/
theorem cell1_meet : iter 140 4601746 = iter 140 41415713 := by
  decide +kernel
/-- Cell 2 at j = 1997: u = 7 + 1997*8 = 15983, B = 9206290, arrivals 71/296. -/
theorem cell2_arrivals :
    iter 71 9206290 = 1 ∧ iter 296 82856609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9206290 ↔ P 82856609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9206290 ≠ iter k 82856609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1997: u = 11 + 1997*16 = 31963, B = 18410770, arrivals 110/124. -/
theorem cell3_arrivals :
    iter 110 18410770 = 1 ∧ iter 124 165696929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18410770 ↔ P 165696929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 2. -/
theorem cell3_meet : iter 123 18410770 = iter 123 165696929 := by
  decide +kernel
/-- Cell 4 at j = 1997: u = 19 + 1997*32 = 63923, B = 36819730, arrivals 111/111. -/
theorem cell4_arrivals :
    iter 111 36819730 = 1 ∧ iter 111 331377569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36819730 ↔ P 331377569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 4682. -/
theorem cell4_meet : iter 70 36819730 = iter 70 331377569 := by
  decide +kernel
/-- Cell 5 at j = 1997: u = 3 + 1997*64 = 127811, B = 73619218, arrivals 207/104. -/
theorem cell5_arrivals :
    iter 207 73619218 = 1 ∧ iter 104 662572961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73619218 ↔ P 662572961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 73619218 ≠ iter k 662572961 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1997: u = 99 + 1997*128 = 255715, B = 147291922, arrivals 127/189. -/
theorem cell6_arrivals :
    iter 127 147291922 = 1 ∧ iter 189 1325627297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147291922 ↔ P 1325627297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 188, value 2. -/
theorem cell6_meet : iter 188 147291922 = iter 188 1325627297 := by
  decide +kernel
/-- Cell 7 at j = 1997: u = 35 + 1997*256 = 511267, B = 294489874, arrivals 106/76. -/
theorem cell7_arrivals :
    iter 106 294489874 = 1 ∧ iter 76 2650408865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294489874 ↔ P 2650408865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 105, value 2. -/
theorem cell7_meet : iter 105 294489874 = iter 105 2650408865 := by
  decide +kernel
/-- Cell 8 at j = 1997: u = 419 + 1997*512 = 1022883, B = 589180690, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 589180690 = 1 ∧ iter 115 5302626209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589180690 ↔ P 5302626209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 155702. -/
theorem cell8_meet : iter 42 589180690 = iter 42 5302626209 := by
  decide +kernel
/-- Cell 9 at j = 1997: u = 675 + 1997*1024 = 2045603, B = 1178267410, arrivals 135/130. -/
theorem cell9_arrivals :
    iter 135 1178267410 = 1 ∧ iter 130 10604406689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1178267410 ↔ P 10604406689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1178267410 ≠ iter k 10604406689 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1997: u = 163 + 1997*2048 = 4090019, B = 2355851026, arrivals 136/277. -/
theorem cell10_arrivals :
    iter 136 2355851026 = 1 ∧ iter 277 21202659233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2355851026 ↔ P 21202659233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2355851026 ≠ iter k 21202659233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1997: u = 1187 + 1997*4096 = 8180899, B = 4712197906, arrivals 156/167. -/
theorem cell11_arrivals :
    iter 156 4712197906 = 1 ∧ iter 167 42409781153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4712197906 ↔ P 42409781153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4712197906 ≠ iter k 42409781153 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1997: u = 7331 + 1997*8192 = 16366755, B = 9427250962, arrivals 84/214. -/
theorem cell12_arrivals :
    iter 84 9427250962 = 1 ∧ iter 214 84845258657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9427250962 ↔ P 84845258657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 9427250962 = iter 213 84845258657 := by
  decide +kernel
/-- Cell 13 at j = 1997: u = 3235 + 1997*16384 = 32722083, B = 18847919890, arrivals 112/150. -/
theorem cell13_arrivals :
    iter 112 18847919890 = 1 ∧ iter 150 169631279009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18847919890 ↔ P 169631279009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 149, value 2. -/
theorem cell13_meet : iter 149 18847919890 = iter 149 169631279009 := by
  decide +kernel
/-- Cell 14 at j = 1997: u = 11427 + 1997*32768 = 65449123, B = 37698694930, arrivals 140/121. -/
theorem cell14_arrivals :
    iter 140 37698694930 = 1 ∧ iter 121 339288254369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37698694930 ↔ P 339288254369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37698694930 ≠ iter k 339288254369 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1997: u = 27811 + 1997*131072 = 261778595, B = 150784470802, arrivals 142/137. -/
theorem cell16_arrivals :
    iter 142 150784470802 = 1 ∧ iter 137 1357060237217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150784470802 ↔ P 1357060237217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 150784470802 ≠ iter k 1357060237217 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1997: u = 224419 + 1997*262144 = 523725987, B = 301666168594, arrivals 89/124. -/
theorem cell17_arrivals :
    iter 89 301666168594 = 1 ∧ iter 124 2714995517345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301666168594 ↔ P 2714995517345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 301666168594 ≠ iter k 2714995517345 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1997: u = 93347 + 1997*524288 = 1047096483, B = 603127574290, arrivals 117/266. -/
theorem cell18_arrivals :
    iter 117 603127574290 = 1 ∧ iter 266 5428148168609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603127574290 ↔ P 5428148168609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 603127574290 ≠ iter k 5428148168609 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1997: u = 409824419 + 1997*452984832 = 905020533923, B = 521291827539730, arrivals 168/317. -/
theorem cell28_arrivals :
    iter 168 521291827539730 = 1 ∧ iter 317 4691626447857569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521291827539730 ↔ P 4691626447857569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 521291827539730 ≠ iter k 4691626447857569 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1997: [2, 5, 9, 10, 11, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9206290 ≠ iter k 82856609 ∧
    iter k 73619218 ≠ iter k 662572961 ∧
    iter k 1178267410 ≠ iter k 10604406689 ∧
    iter k 2355851026 ≠ iter k 21202659233 ∧
    iter k 4712197906 ≠ iter k 42409781153 ∧
    iter k 37698694930 ≠ iter k 339288254369 ∧
    iter k 150784470802 ≠ iter k 1357060237217 ∧
    iter k 301666168594 ≠ iter k 2714995517345 ∧
    iter k 603127574290 ≠ iter k 5428148168609 ∧
    iter k 521291827539730 ≠ iter k 4691626447857569 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1997
