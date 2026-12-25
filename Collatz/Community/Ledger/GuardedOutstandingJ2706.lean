set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2706.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2706, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2706 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2706.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2706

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










/-- Cell 0 at j = 2706: u = 0 + 2706*2 = 5412, B = 3117394, arrivals 193/104. -/
theorem cell0_arrivals :
    iter 193 3117394 = 1 ∧ iter 104 28056545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3117394 ↔ P 28056545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3117394 ≠ iter k 28056545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2706: u = 1 + 2706*4 = 10825, B = 6235282, arrivals 194/105. -/
theorem cell1_arrivals :
    iter 194 6235282 = 1 ∧ iter 105 56117537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6235282 ↔ P 56117537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6235282 ≠ iter k 56117537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2706: u = 7 + 2706*8 = 21655, B = 12473362, arrivals 122/122. -/
theorem cell2_arrivals :
    iter 122 12473362 = 1 ∧ iter 122 112260257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12473362 ↔ P 112260257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 911. -/
theorem cell2_meet : iter 93 12473362 = iter 93 112260257 := by
  decide +kernel
/-- Cell 3 at j = 2706: u = 11 + 2706*16 = 43307, B = 24944914, arrivals 196/107. -/
theorem cell3_arrivals :
    iter 196 24944914 = 1 ∧ iter 107 224504225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24944914 ↔ P 224504225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24944914 ≠ iter k 224504225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2706: u = 19 + 2706*32 = 86611, B = 49888018, arrivals 105/124. -/
theorem cell4_arrivals :
    iter 105 49888018 = 1 ∧ iter 124 448992161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49888018 ↔ P 448992161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49888018 ≠ iter k 448992161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2706: u = 3 + 2706*64 = 173187, B = 99755794, arrivals 109/109. -/
theorem cell5_arrivals :
    iter 109 99755794 = 1 ∧ iter 109 897802145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99755794 ↔ P 897802145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 11388485. -/
theorem cell5_meet : iter 38 99755794 = iter 38 897802145 := by
  decide +kernel
/-- Cell 6 at j = 2706: u = 99 + 2706*128 = 346467, B = 199565074, arrivals 110/110. -/
theorem cell6_arrivals :
    iter 110 199565074 = 1 ∧ iter 110 1796085665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199565074 ↔ P 1796085665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 21335042. -/
theorem cell6_meet : iter 27 199565074 = iter 27 1796085665 := by
  decide +kernel
/-- Cell 7 at j = 2706: u = 35 + 2706*256 = 692771, B = 399036178, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 399036178 = 1 ∧ iter 135 3591325601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399036178 ↔ P 3591325601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 47, value 88976. -/
theorem cell7_meet : iter 47 399036178 = iter 47 3591325601 := by
  decide +kernel
/-- Cell 8 at j = 2706: u = 419 + 2706*512 = 1385891, B = 798273298, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 798273298 = 1 ∧ iter 128 7184459681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798273298 ↔ P 7184459681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 134860727. -/
theorem cell8_meet : iter 20 798273298 = iter 20 7184459681 := by
  decide +kernel
/-- Cell 9 at j = 2706: u = 675 + 2706*1024 = 2771619, B = 1596452626, arrivals 113/113. -/
theorem cell9_arrivals :
    iter 113 1596452626 = 1 ∧ iter 113 14368073633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1596452626 ↔ P 14368073633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 50569796. -/
theorem cell9_meet : iter 24 1596452626 = iter 24 14368073633 := by
  decide +kernel
/-- Cell 10 at j = 2706: u = 163 + 2706*2048 = 5542051, B = 3192221458, arrivals 203/149. -/
theorem cell10_arrivals :
    iter 203 3192221458 = 1 ∧ iter 149 28729993121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3192221458 ↔ P 28729993121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3192221458 = iter 202 28729993121 := by
  decide +kernel
/-- Cell 11 at j = 2706: u = 1187 + 2706*4096 = 11084963, B = 6384938770, arrivals 204/204. -/
theorem cell11_arrivals :
    iter 204 6384938770 = 1 ∧ iter 204 57464448929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6384938770 ↔ P 57464448929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 47. -/
theorem cell11_meet : iter 138 6384938770 = iter 138 57464448929 := by
  decide +kernel
/-- Cell 12 at j = 2706: u = 7331 + 2706*8192 = 22174883, B = 12772732690, arrivals 121/216. -/
theorem cell12_arrivals :
    iter 121 12772732690 = 1 ∧ iter 216 114954594209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12772732690 ↔ P 114954594209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12772732690 ≠ iter k 114954594209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2706: u = 3235 + 2706*16384 = 44338339, B = 25538883346, arrivals 152/206. -/
theorem cell13_arrivals :
    iter 152 25538883346 = 1 ∧ iter 206 229849950113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25538883346 ↔ P 229849950113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 25538883346 = iter 205 229849950113 := by
  decide +kernel
/-- Cell 14 at j = 2706: u = 11427 + 2706*32768 = 88681635, B = 51080621842, arrivals 134/207. -/
theorem cell14_arrivals :
    iter 134 51080621842 = 1 ∧ iter 207 459725596577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51080621842 ↔ P 459725596577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51080621842 ≠ iter k 459725596577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2706: u = 27811 + 2706*131072 = 354708643, B = 204312178450, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 204312178450 = 1 ∧ iter 155 1838809606049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204312178450 ↔ P 1838809606049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 81, value 9246089. -/
theorem cell16_meet : iter 81 204312178450 = iter 81 1838809606049 := by
  decide +kernel
/-- Cell 17 at j = 2706: u = 224419 + 2706*262144 = 709586083, B = 408721583890, arrivals 137/210. -/
theorem cell17_arrivals :
    iter 137 408721583890 = 1 ∧ iter 210 3678494255009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408721583890 ↔ P 3678494255009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 408721583890 ≠ iter k 3678494255009 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2706: u = 93347 + 2706*524288 = 1418816675, B = 817238404882, arrivals 238/238. -/
theorem cell18_arrivals :
    iter 238 817238404882 = 1 ∧ iter 238 7355145643937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817238404882 ↔ P 7355145643937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 1721. -/
theorem cell18_meet : iter 200 817238404882 = iter 200 7355145643937 := by
  decide +kernel
/-- Cell 28 at j = 2706: u = 409824419 + 2706*452984832 = 1226186779811, B = 706283585171218, arrivals 178/227. -/
theorem cell28_arrivals :
    iter 178 706283585171218 = 1 ∧ iter 227 6356552266540961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706283585171218 ↔ P 6356552266540961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 706283585171218 ≠ iter k 6356552266540961 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2706: [0, 1, 3, 4, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3117394 ≠ iter k 28056545 ∧
    iter k 6235282 ≠ iter k 56117537 ∧
    iter k 24944914 ≠ iter k 224504225 ∧
    iter k 49888018 ≠ iter k 448992161 ∧
    iter k 12772732690 ≠ iter k 114954594209 ∧
    iter k 51080621842 ≠ iter k 459725596577 ∧
    iter k 408721583890 ≠ iter k 3678494255009 ∧
    iter k 706283585171218 ≠ iter k 6356552266540961 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2706
