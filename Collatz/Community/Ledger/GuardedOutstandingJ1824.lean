set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1824.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1824, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1824 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1824.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1824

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










/-- Cell 0 at j = 1824: u = 0 + 1824*2 = 3648, B = 2101330, arrivals 64/86. -/
theorem cell0_arrivals :
    iter 64 2101330 = 1 ∧ iter 86 18911969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2101330 ↔ P 18911969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 85, value 2. -/
theorem cell0_meet : iter 85 2101330 = iter 85 18911969 := by
  decide +kernel
/-- Cell 1 at j = 1824: u = 1 + 1824*4 = 7297, B = 4203154, arrivals 73/122. -/
theorem cell1_arrivals :
    iter 73 4203154 = 1 ∧ iter 122 37828385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4203154 ↔ P 37828385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4203154 ≠ iter k 37828385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1824: u = 7 + 1824*8 = 14599, B = 8409106, arrivals 158/88. -/
theorem cell2_arrivals :
    iter 158 8409106 = 1 ∧ iter 88 75681953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8409106 ↔ P 75681953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 157, value 2. -/
theorem cell2_meet : iter 157 8409106 = iter 157 75681953 := by
  decide +kernel
/-- Cell 3 at j = 1824: u = 11 + 1824*16 = 29195, B = 16816402, arrivals 189/197. -/
theorem cell3_arrivals :
    iter 189 16816402 = 1 ∧ iter 197 151347617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16816402 ↔ P 151347617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 196, value 2. -/
theorem cell3_meet : iter 196 16816402 = iter 196 151347617 := by
  decide +kernel
/-- Cell 4 at j = 1824: u = 19 + 1824*32 = 58387, B = 33630994, arrivals 152/90. -/
theorem cell4_arrivals :
    iter 152 33630994 = 1 ∧ iter 90 302678945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33630994 ↔ P 302678945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 33630994 = iter 151 302678945 := by
  decide +kernel
/-- Cell 5 at j = 1824: u = 3 + 1824*64 = 116739, B = 67241746, arrivals 199/199. -/
theorem cell5_arrivals :
    iter 199 67241746 = 1 ∧ iter 199 605175713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67241746 ↔ P 605175713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 69, value 461639. -/
theorem cell5_meet : iter 69 67241746 = iter 69 605175713 := by
  decide +kernel
/-- Cell 6 at j = 1824: u = 99 + 1824*128 = 233571, B = 134536978, arrivals 92/108. -/
theorem cell6_arrivals :
    iter 92 134536978 = 1 ∧ iter 108 1210832801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134536978 ↔ P 1210832801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 107, value 2. -/
theorem cell6_meet : iter 107 134536978 = iter 107 1210832801 := by
  decide +kernel
/-- Cell 7 at j = 1824: u = 35 + 1824*256 = 466979, B = 268979986, arrivals 93/93. -/
theorem cell7_arrivals :
    iter 93 268979986 = 1 ∧ iter 93 2420819873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268979986 ↔ P 2420819873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26928371. -/
theorem cell7_meet : iter 16 268979986 = iter 16 2420819873 := by
  decide +kernel
/-- Cell 8 at j = 1824: u = 419 + 1824*512 = 934307, B = 538160914, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 538160914 = 1 ∧ iter 94 4843448225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538160914 ↔ P 4843448225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 40407644. -/
theorem cell8_meet : iter 18 538160914 = iter 18 4843448225 := by
  decide +kernel
/-- Cell 9 at j = 1824: u = 675 + 1824*1024 = 1868451, B = 1076227858, arrivals 95/95. -/
theorem cell9_arrivals :
    iter 95 1076227858 = 1 ∧ iter 95 9686050721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076227858 ↔ P 9686050721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 73, value 1901. -/
theorem cell9_meet : iter 73 1076227858 = iter 73 9686050721 := by
  decide +kernel
/-- Cell 10 at j = 1824: u = 163 + 1824*2048 = 3735715, B = 2151771922, arrivals 74/166. -/
theorem cell10_arrivals :
    iter 74 2151771922 = 1 ∧ iter 166 19365947297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2151771922 ↔ P 19365947297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 2151771922 = iter 165 19365947297 := by
  decide +kernel
/-- Cell 11 at j = 1824: u = 1187 + 1824*4096 = 7472291, B = 4304039698, arrivals 113/113. -/
theorem cell11_arrivals :
    iter 113 4304039698 = 1 ∧ iter 113 38736357281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4304039698 ↔ P 38736357281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 9586145. -/
theorem cell11_meet : iter 31 4304039698 = iter 31 38736357281 := by
  decide +kernel
/-- Cell 12 at j = 1824: u = 7331 + 1824*8192 = 14949539, B = 8610934546, arrivals 160/182. -/
theorem cell12_arrivals :
    iter 160 8610934546 = 1 ∧ iter 182 77498410913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8610934546 ↔ P 77498410913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 8610934546 = iter 181 77498410913 := by
  decide +kernel
/-- Cell 13 at j = 1824: u = 3235 + 1824*16384 = 29887651, B = 17215287058, arrivals 123/134. -/
theorem cell13_arrivals :
    iter 123 17215287058 = 1 ∧ iter 134 154937583521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17215287058 ↔ P 154937583521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17215287058 ≠ iter k 154937583521 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1824: u = 11427 + 1824*32768 = 59780259, B = 34433429266, arrivals 208/208. -/
theorem cell14_arrivals :
    iter 208 34433429266 = 1 ∧ iter 208 309900863393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34433429266 ↔ P 309900863393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 79, value 2077697. -/
theorem cell14_meet : iter 79 34433429266 = iter 79 309900863393 := by
  decide +kernel
/-- Cell 16 at j = 1824: u = 27811 + 1824*131072 = 239103139, B = 137723408146, arrivals 126/210. -/
theorem cell16_arrivals :
    iter 126 137723408146 = 1 ∧ iter 210 1239510673313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137723408146 ↔ P 1239510673313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 209, value 2. -/
theorem cell16_meet : iter 209 137723408146 = iter 209 1239510673313 := by
  decide +kernel
/-- Cell 17 at j = 1824: u = 224419 + 1824*262144 = 478375075, B = 275544043282, arrivals 230/257. -/
theorem cell17_arrivals :
    iter 230 275544043282 = 1 ∧ iter 257 2479896389537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275544043282 ↔ P 2479896389537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 275544043282 ≠ iter k 2479896389537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1824: u = 93347 + 1824*524288 = 956394659, B = 550883323666, arrivals 193/120. -/
theorem cell18_arrivals :
    iter 193 550883323666 = 1 ∧ iter 120 4957949912993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550883323666 ↔ P 4957949912993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 550883323666 ≠ iter k 4957949912993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1824: u = 409824419 + 1824*452984832 = 826654157987, B = 476152795000594, arrivals 277/277. -/
theorem cell28_arrivals :
    iter 277 476152795000594 = 1 ∧ iter 277 4285375155005345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476152795000594 ↔ P 4285375155005345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 71, value 1121032109. -/
theorem cell28_meet : iter 71 476152795000594 = iter 71 4285375155005345 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1824: [1, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4203154 ≠ iter k 37828385 ∧
    iter k 17215287058 ≠ iter k 154937583521 ∧
    iter k 275544043282 ≠ iter k 2479896389537 ∧
    iter k 550883323666 ≠ iter k 4957949912993 :=
  ⟨cell1_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1824
