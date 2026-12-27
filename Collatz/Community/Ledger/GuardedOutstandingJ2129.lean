set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2129.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2129, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2129 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2129.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2129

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










/-- Cell 0 at j = 2129: u = 0 + 2129*2 = 4258, B = 2452690, arrivals 96/153. -/
theorem cell0_arrivals :
    iter 96 2452690 = 1 ∧ iter 153 22074209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2452690 ↔ P 22074209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2452690 ≠ iter k 22074209 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2129: u = 1 + 2129*4 = 8517, B = 4905874, arrivals 219/116. -/
theorem cell1_arrivals :
    iter 219 4905874 = 1 ∧ iter 116 44152865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4905874 ↔ P 44152865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4905874 ≠ iter k 44152865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2129: u = 7 + 2129*8 = 17039, B = 9814546, arrivals 155/155. -/
theorem cell2_arrivals :
    iter 155 9814546 = 1 ∧ iter 155 88330913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9814546 ↔ P 88330913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 673049. -/
theorem cell2_meet : iter 53 9814546 = iter 53 88330913 := by
  decide +kernel
/-- Cell 3 at j = 2129: u = 11 + 2129*16 = 34075, B = 19627282, arrivals 175/175. -/
theorem cell3_arrivals :
    iter 175 19627282 = 1 ∧ iter 175 176645537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19627282 ↔ P 176645537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 68, value 9983. -/
theorem cell3_meet : iter 68 19627282 = iter 68 176645537 := by
  decide +kernel
/-- Cell 4 at j = 2129: u = 19 + 2129*32 = 68147, B = 39252754, arrivals 203/222. -/
theorem cell4_arrivals :
    iter 203 39252754 = 1 ∧ iter 222 353274785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39252754 ↔ P 353274785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39252754 ≠ iter k 353274785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2129: u = 3 + 2129*64 = 136259, B = 78485266, arrivals 120/101. -/
theorem cell5_arrivals :
    iter 120 78485266 = 1 ∧ iter 101 706367393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78485266 ↔ P 706367393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 78485266 ≠ iter k 706367393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2129: u = 99 + 2129*128 = 272611, B = 157024018, arrivals 178/121. -/
theorem cell6_arrivals :
    iter 178 157024018 = 1 ∧ iter 121 1413216161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157024018 ↔ P 1413216161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 157024018 ≠ iter k 1413216161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2129: u = 35 + 2129*256 = 545059, B = 313954066, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 313954066 = 1 ∧ iter 103 2825586593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313954066 ↔ P 2825586593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 47146286. -/
theorem cell7_meet : iter 17 313954066 = iter 17 2825586593 := by
  decide +kernel
/-- Cell 8 at j = 2129: u = 419 + 2129*512 = 1090467, B = 628109074, arrivals 150/142. -/
theorem cell8_arrivals :
    iter 150 628109074 = 1 ∧ iter 142 5652981665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628109074 ↔ P 5652981665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 149, value 2. -/
theorem cell8_meet : iter 149 628109074 = iter 149 5652981665 := by
  decide +kernel
/-- Cell 9 at j = 2129: u = 675 + 2129*1024 = 2180771, B = 1256124178, arrivals 143/105. -/
theorem cell9_arrivals :
    iter 143 1256124178 = 1 ∧ iter 105 11305117601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1256124178 ↔ P 11305117601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 142, value 2. -/
theorem cell9_meet : iter 142 1256124178 = iter 142 11305117601 := by
  decide +kernel
/-- Cell 10 at j = 2129: u = 163 + 2129*2048 = 4360355, B = 2511564562, arrivals 163/106. -/
theorem cell10_arrivals :
    iter 163 2511564562 = 1 ∧ iter 106 22604081057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2511564562 ↔ P 22604081057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2511564562 ≠ iter k 22604081057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2129: u = 1187 + 2129*4096 = 8721571, B = 5023624978, arrivals 91/145. -/
theorem cell11_arrivals :
    iter 91 5023624978 = 1 ∧ iter 145 45212624801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5023624978 ↔ P 45212624801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 2. -/
theorem cell11_meet : iter 144 5023624978 = iter 144 45212624801 := by
  decide +kernel
/-- Cell 12 at j = 2129: u = 7331 + 2129*8192 = 17448099, B = 10050105106, arrivals 165/154. -/
theorem cell12_arrivals :
    iter 165 10050105106 = 1 ∧ iter 154 90450945953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10050105106 ↔ P 90450945953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10050105106 ≠ iter k 90450945953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2129: u = 3235 + 2129*16384 = 34884771, B = 20093628178, arrivals 128/185. -/
theorem cell13_arrivals :
    iter 128 20093628178 = 1 ∧ iter 185 180842653601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20093628178 ↔ P 180842653601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20093628178 ≠ iter k 180842653601 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2129: u = 11427 + 2129*32768 = 69774499, B = 40190111506, arrivals 186/110. -/
theorem cell14_arrivals :
    iter 186 40190111506 = 1 ∧ iter 110 361711003553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40190111506 ↔ P 361711003553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 185, value 2. -/
theorem cell14_meet : iter 185 40190111506 = iter 185 361711003553 := by
  decide +kernel
/-- Cell 16 at j = 2129: u = 27811 + 2129*131072 = 279080099, B = 160750137106, arrivals 131/112. -/
theorem cell16_arrivals :
    iter 131 160750137106 = 1 ∧ iter 112 1446751233953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160750137106 ↔ P 1446751233953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 160750137106 ≠ iter k 1446751233953 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2129: u = 224419 + 2129*262144 = 558328995, B = 321597501202, arrivals 159/235. -/
theorem cell17_arrivals :
    iter 159 321597501202 = 1 ∧ iter 235 2894377510817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321597501202 ↔ P 2894377510817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 234, value 2. -/
theorem cell17_meet : iter 234 321597501202 = iter 234 2894377510817 := by
  decide +kernel
/-- Cell 18 at j = 2129: u = 93347 + 2129*524288 = 1116302499, B = 642990239506, arrivals 152/133. -/
theorem cell18_arrivals :
    iter 152 642990239506 = 1 ∧ iter 133 5786912155553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642990239506 ↔ P 5786912155553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 642990239506 ≠ iter k 5786912155553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2129: u = 409824419 + 2129*452984832 = 964814531747, B = 555733170286354, arrivals 241/241. -/
theorem cell28_arrivals :
    iter 241 555733170286354 = 1 ∧ iter 241 5001598532577185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555733170286354 ↔ P 5001598532577185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 115, value 7001759. -/
theorem cell28_meet : iter 115 555733170286354 = iter 115 5001598532577185 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2129: [0, 1, 4, 5, 6, 10, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2452690 ≠ iter k 22074209 ∧
    iter k 4905874 ≠ iter k 44152865 ∧
    iter k 39252754 ≠ iter k 353274785 ∧
    iter k 78485266 ≠ iter k 706367393 ∧
    iter k 157024018 ≠ iter k 1413216161 ∧
    iter k 2511564562 ≠ iter k 22604081057 ∧
    iter k 10050105106 ≠ iter k 90450945953 ∧
    iter k 20093628178 ≠ iter k 180842653601 ∧
    iter k 160750137106 ≠ iter k 1446751233953 ∧
    iter k 642990239506 ≠ iter k 5786912155553 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2129
