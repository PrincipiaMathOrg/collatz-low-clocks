set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4012.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4012, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4012 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4012.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4012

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










/-- Cell 0 at j = 4012: u = 0 + 4012*2 = 8024, B = 4621906, arrivals 73/173. -/
theorem cell0_arrivals :
    iter 73 4621906 = 1 ∧ iter 173 41597153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4621906 ↔ P 41597153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 4621906 = iter 172 41597153 := by
  decide +kernel
/-- Cell 1 at j = 4012: u = 1 + 4012*4 = 16049, B = 9244306, arrivals 90/109. -/
theorem cell1_arrivals :
    iter 90 9244306 = 1 ∧ iter 109 83198753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9244306 ↔ P 83198753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9244306 ≠ iter k 83198753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4012: u = 7 + 4012*8 = 32103, B = 18491410, arrivals 110/129. -/
theorem cell2_arrivals :
    iter 110 18491410 = 1 ∧ iter 129 166422689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18491410 ↔ P 166422689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18491410 ≠ iter k 166422689 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4012: u = 11 + 4012*16 = 64203, B = 36981010, arrivals 111/141. -/
theorem cell3_arrivals :
    iter 111 36981010 = 1 ∧ iter 141 332829089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36981010 ↔ P 332829089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 36981010 = iter 140 332829089 := by
  decide +kernel
/-- Cell 4 at j = 4012: u = 19 + 4012*32 = 128403, B = 73960210, arrivals 126/112. -/
theorem cell4_arrivals :
    iter 126 73960210 = 1 ∧ iter 112 665641889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73960210 ↔ P 665641889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 73960210 = iter 125 665641889 := by
  decide +kernel
/-- Cell 5 at j = 4012: u = 3 + 4012*64 = 256771, B = 147900178, arrivals 113/151. -/
theorem cell5_arrivals :
    iter 113 147900178 = 1 ∧ iter 151 1331101601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147900178 ↔ P 1331101601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 147900178 = iter 150 1331101601 := by
  decide +kernel
/-- Cell 6 at j = 4012: u = 99 + 4012*128 = 513635, B = 295853842, arrivals 152/95. -/
theorem cell6_arrivals :
    iter 152 295853842 = 1 ∧ iter 95 2662684577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295853842 ↔ P 2662684577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 295853842 ≠ iter k 2662684577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4012: u = 35 + 4012*256 = 1027107, B = 591613714, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 591613714 = 1 ∧ iter 134 5324523425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591613714 ↔ P 5324523425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59228174. -/
theorem cell7_meet : iter 16 591613714 = iter 16 5324523425 := by
  decide +kernel
/-- Cell 8 at j = 4012: u = 419 + 4012*512 = 2054563, B = 1183428370, arrivals 246/246. -/
theorem cell8_arrivals :
    iter 246 1183428370 = 1 ∧ iter 246 10650855329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1183428370 ↔ P 10650855329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 53, value 3005714. -/
theorem cell8_meet : iter 53 1183428370 = iter 53 10650855329 := by
  decide +kernel
/-- Cell 9 at j = 4012: u = 675 + 4012*1024 = 4108963, B = 2366762770, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 2366762770 = 1 ∧ iter 98 21300864929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2366762770 ↔ P 21300864929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 13343123. -/
theorem cell9_meet : iter 36 2366762770 = iter 36 21300864929 := by
  decide +kernel
/-- Cell 10 at j = 4012: u = 163 + 4012*2048 = 8216739, B = 4732841746, arrivals 156/156. -/
theorem cell10_arrivals :
    iter 156 4732841746 = 1 ∧ iter 156 42595575713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4732841746 ↔ P 42595575713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 61, value 15653. -/
theorem cell10_meet : iter 61 4732841746 = iter 61 42595575713 := by
  decide +kernel
/-- Cell 11 at j = 4012: u = 1187 + 4012*4096 = 16434339, B = 9466179346, arrivals 100/184. -/
theorem cell11_arrivals :
    iter 100 9466179346 = 1 ∧ iter 184 85195614113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9466179346 ↔ P 85195614113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 9466179346 = iter 183 85195614113 := by
  decide +kernel
/-- Cell 12 at j = 4012: u = 7331 + 4012*8192 = 32873635, B = 18935213842, arrivals 231/223. -/
theorem cell12_arrivals :
    iter 231 18935213842 = 1 ∧ iter 223 170416924577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18935213842 ↔ P 170416924577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 18935213842 = iter 230 170416924577 := by
  decide +kernel
/-- Cell 13 at j = 4012: u = 3235 + 4012*16384 = 65735843, B = 37863845650, arrivals 102/135. -/
theorem cell13_arrivals :
    iter 102 37863845650 = 1 ∧ iter 135 340774610849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37863845650 ↔ P 340774610849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37863845650 ≠ iter k 340774610849 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4012: u = 11427 + 4012*32768 = 131476643, B = 75730546450, arrivals 206/206. -/
theorem cell14_arrivals :
    iter 206 75730546450 = 1 ∧ iter 206 681574918049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75730546450 ↔ P 681574918049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 810531947. -/
theorem cell14_meet : iter 43 75730546450 = iter 43 681574918049 := by
  decide +kernel
/-- Cell 16 at j = 4012: u = 27811 + 4012*131072 = 525888675, B = 302911876882, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 302911876882 = 1 ∧ iter 124 2726206891937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302911876882 ↔ P 2726206891937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 1080672482. -/
theorem cell16_meet : iter 43 302911876882 = iter 43 2726206891937 := by
  decide +kernel
/-- Cell 17 at j = 4012: u = 224419 + 4012*262144 = 1051946147, B = 605920980754, arrivals 125/247. -/
theorem cell17_arrivals :
    iter 125 605920980754 = 1 ∧ iter 247 5453288826785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605920980754 ↔ P 5453288826785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 246, value 2. -/
theorem cell17_meet : iter 246 605920980754 = iter 246 5453288826785 := by
  decide +kernel
/-- Cell 18 at j = 4012: u = 93347 + 4012*524288 = 2103536803, B = 1211637198610, arrivals 126/172. -/
theorem cell18_arrivals :
    iter 126 1211637198610 = 1 ∧ iter 172 10904734787489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211637198610 ↔ P 10904734787489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 1211637198610 = iter 171 10904734787489 := by
  decide +kernel
/-- Cell 28 at j = 4012: u = 409824419 + 4012*452984832 = 1817784970403, B = 1047044142952210, arrivals 253/261. -/
theorem cell28_arrivals :
    iter 253 1047044142952210 = 1 ∧ iter 261 9423397286569889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047044142952210 ↔ P 9423397286569889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 1047044142952210 = iter 260 9423397286569889 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4012: [1, 2, 6, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9244306 ≠ iter k 83198753 ∧
    iter k 18491410 ≠ iter k 166422689 ∧
    iter k 295853842 ≠ iter k 2662684577 ∧
    iter k 37863845650 ≠ iter k 340774610849 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ4012
