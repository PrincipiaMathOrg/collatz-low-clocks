set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 817.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 817, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 817 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 817.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ817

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










/-- Cell 0 at j = 817: u = 0 + 817*2 = 1634, B = 941266, arrivals 74/177. -/
theorem cell0_arrivals :
    iter 74 941266 = 1 ∧ iter 177 8471393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941266 ↔ P 8471393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 941266 ≠ iter k 8471393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 817: u = 1 + 817*4 = 3269, B = 1883026, arrivals 197/197. -/
theorem cell1_arrivals :
    iter 197 1883026 = 1 ∧ iter 197 16947233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1883026 ↔ P 16947233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 19883. -/
theorem cell1_meet : iter 24 1883026 = iter 24 16947233 := by
  decide +kernel
/-- Cell 2 at j = 817: u = 7 + 817*8 = 6543, B = 3768850, arrivals 106/133. -/
theorem cell2_arrivals :
    iter 106 3768850 = 1 ∧ iter 133 33919649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3768850 ↔ P 33919649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3768850 ≠ iter k 33919649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 817: u = 11 + 817*16 = 13083, B = 7535890, arrivals 77/264. -/
theorem cell3_arrivals :
    iter 77 7535890 = 1 ∧ iter 264 67823009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7535890 ↔ P 67823009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7535890 ≠ iter k 67823009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 817: u = 19 + 817*32 = 26163, B = 15069970, arrivals 78/78. -/
theorem cell4_arrivals :
    iter 78 15069970 = 1 ∧ iter 78 135629729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15069970 ↔ P 135629729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 5042. -/
theorem cell4_meet : iter 48 15069970 = iter 48 135629729 := by
  decide +kernel
/-- Cell 5 at j = 817: u = 3 + 817*64 = 52291, B = 30119698, arrivals 128/128. -/
theorem cell5_arrivals :
    iter 128 30119698 = 1 ∧ iter 128 271077281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30119698 ↔ P 271077281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 4293371. -/
theorem cell5_meet : iter 25 30119698 = iter 25 271077281 := by
  decide +kernel
/-- Cell 6 at j = 817: u = 99 + 817*128 = 104675, B = 60292882, arrivals 80/183. -/
theorem cell6_arrivals :
    iter 80 60292882 = 1 ∧ iter 183 542635937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60292882 ↔ P 542635937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 60292882 ≠ iter k 542635937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 817: u = 35 + 817*256 = 209187, B = 120491794, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 120491794 = 1 ∧ iter 138 1084426145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120491794 ↔ P 1084426145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 18094178. -/
theorem cell7_meet : iter 17 120491794 = iter 17 1084426145 := by
  decide +kernel
/-- Cell 8 at j = 817: u = 419 + 817*512 = 418723, B = 241184530, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 241184530 = 1 ∧ iter 128 2170660769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241184530 ↔ P 2170660769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 20372924. -/
theorem cell8_meet : iter 21 241184530 = iter 21 2170660769 := by
  decide +kernel
/-- Cell 9 at j = 817: u = 675 + 817*1024 = 837283, B = 482275090, arrivals 83/83. -/
theorem cell9_arrivals :
    iter 83 482275090 = 1 ∧ iter 83 4340475809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482275090 ↔ P 4340475809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 20368955. -/
theorem cell9_meet : iter 22 482275090 = iter 22 4340475809 := by
  decide +kernel
/-- Cell 10 at j = 817: u = 163 + 817*2048 = 1673379, B = 963866386, arrivals 114/168. -/
theorem cell10_arrivals :
    iter 114 963866386 = 1 ∧ iter 168 8674797473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963866386 ↔ P 8674797473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 963866386 = iter 167 8674797473 := by
  decide +kernel
/-- Cell 11 at j = 817: u = 1187 + 817*4096 = 3347619, B = 1928228626, arrivals 134/142. -/
theorem cell11_arrivals :
    iter 134 1928228626 = 1 ∧ iter 142 17354057633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1928228626 ↔ P 17354057633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 1928228626 = iter 141 17354057633 := by
  decide +kernel
/-- Cell 12 at j = 817: u = 7331 + 817*8192 = 6700195, B = 3859312402, arrivals 116/170. -/
theorem cell12_arrivals :
    iter 116 3859312402 = 1 ∧ iter 170 34733811617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3859312402 ↔ P 34733811617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 169, value 2. -/
theorem cell12_meet : iter 169 3859312402 = iter 169 34733811617 := by
  decide +kernel
/-- Cell 13 at j = 817: u = 3235 + 817*16384 = 13388963, B = 7712042770, arrivals 114/171. -/
theorem cell13_arrivals :
    iter 114 7712042770 = 1 ∧ iter 171 69408384929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7712042770 ↔ P 69408384929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7712042770 ≠ iter k 69408384929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 817: u = 11427 + 817*32768 = 26782883, B = 15426940690, arrivals 118/172. -/
theorem cell14_arrivals :
    iter 118 15426940690 = 1 ∧ iter 172 138842466209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15426940690 ↔ P 138842466209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 171, value 2. -/
theorem cell14_meet : iter 171 15426940690 = iter 171 138842466209 := by
  decide +kernel
/-- Cell 16 at j = 817: u = 27811 + 817*131072 = 107113635, B = 61697453842, arrivals 193/193. -/
theorem cell16_arrivals :
    iter 193 61697453842 = 1 ∧ iter 193 555277084577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61697453842 ↔ P 555277084577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 109, value 49754. -/
theorem cell16_meet : iter 109 61697453842 = iter 109 555277084577 := by
  decide +kernel
/-- Cell 17 at j = 817: u = 224419 + 817*262144 = 214396067, B = 123492134674, arrivals 148/175. -/
theorem cell17_arrivals :
    iter 148 123492134674 = 1 ∧ iter 175 1111429212065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123492134674 ↔ P 1111429212065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 123492134674 ≠ iter k 1111429212065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 817: u = 93347 + 817*524288 = 428436643, B = 246779506450, arrivals 195/122. -/
theorem cell18_arrivals :
    iter 195 246779506450 = 1 ∧ iter 122 2221015558049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246779506450 ↔ P 2221015558049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 246779506450 ≠ iter k 2221015558049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 817: u = 409824419 + 817*452984832 = 370498432163, B = 213407096925970, arrivals 200/200. -/
theorem cell28_arrivals :
    iter 200 213407096925970 = 1 ∧ iter 200 1920663872333729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213407096925970 ↔ P 1920663872333729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 529315076. -/
theorem cell28_meet : iter 63 213407096925970 = iter 63 1920663872333729 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 817: [0, 2, 3, 6, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 941266 ≠ iter k 8471393 ∧
    iter k 3768850 ≠ iter k 33919649 ∧
    iter k 7535890 ≠ iter k 67823009 ∧
    iter k 60292882 ≠ iter k 542635937 ∧
    iter k 7712042770 ≠ iter k 69408384929 ∧
    iter k 123492134674 ≠ iter k 1111429212065 ∧
    iter k 246779506450 ≠ iter k 2221015558049 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ817
