set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 634.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 634, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 634 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 634.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ634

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










/-- Cell 0 at j = 634: u = 0 + 634*2 = 1268, B = 730450, arrivals 110/102. -/
theorem cell0_arrivals :
    iter 110 730450 = 1 ∧ iter 102 6574049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730450 ↔ P 6574049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 730450 = iter 109 6574049 := by
  decide +kernel
/-- Cell 1 at j = 634: u = 1 + 634*4 = 2537, B = 1461394, arrivals 203/62. -/
theorem cell1_arrivals :
    iter 203 1461394 = 1 ∧ iter 62 13152545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1461394 ↔ P 13152545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1461394 ≠ iter k 13152545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 634: u = 7 + 634*8 = 5079, B = 2925586, arrivals 66/147. -/
theorem cell2_arrivals :
    iter 66 2925586 = 1 ∧ iter 147 26330273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2925586 ↔ P 26330273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2925586 ≠ iter k 26330273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 634: u = 11 + 634*16 = 10155, B = 5849362, arrivals 67/67. -/
theorem cell3_arrivals :
    iter 67 5849362 = 1 ∧ iter 67 52644257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5849362 ↔ P 52644257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 555860. -/
theorem cell3_meet : iter 24 5849362 = iter 24 52644257 := by
  decide +kernel
/-- Cell 4 at j = 634: u = 19 + 634*32 = 20307, B = 11696914, arrivals 103/149. -/
theorem cell4_arrivals :
    iter 103 11696914 = 1 ∧ iter 149 105272225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11696914 ↔ P 105272225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 148, value 2. -/
theorem cell4_meet : iter 148 11696914 = iter 148 105272225 := by
  decide +kernel
/-- Cell 5 at j = 634: u = 3 + 634*64 = 40579, B = 23373586, arrivals 134/134. -/
theorem cell5_arrivals :
    iter 134 23373586 = 1 ∧ iter 134 210362273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23373586 ↔ P 210362273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 105, value 911. -/
theorem cell5_meet : iter 105 23373586 = iter 105 210362273 := by
  decide +kernel
/-- Cell 6 at j = 634: u = 99 + 634*128 = 81251, B = 46800658, arrivals 143/86. -/
theorem cell6_arrivals :
    iter 143 46800658 = 1 ∧ iter 86 421205921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46800658 ↔ P 421205921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 46800658 ≠ iter k 421205921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 634: u = 35 + 634*256 = 162339, B = 93507346, arrivals 209/209. -/
theorem cell7_arrivals :
    iter 209 93507346 = 1 ∧ iter 209 841566113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93507346 ↔ P 841566113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 75, value 812477. -/
theorem cell7_meet : iter 75 93507346 = iter 75 841566113 := by
  decide +kernel
/-- Cell 8 at j = 634: u = 419 + 634*512 = 325027, B = 187215634, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 187215634 = 1 ∧ iter 107 1684940705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187215634 ↔ P 1684940705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 71163704. -/
theorem cell8_meet : iter 22 187215634 = iter 22 1684940705 := by
  decide +kernel
/-- Cell 9 at j = 634: u = 675 + 634*1024 = 649891, B = 374337298, arrivals 108/154. -/
theorem cell9_arrivals :
    iter 108 374337298 = 1 ∧ iter 154 3369035681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374337298 ↔ P 3369035681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 374337298 = iter 153 3369035681 := by
  decide +kernel
/-- Cell 10 at j = 634: u = 163 + 634*2048 = 1298595, B = 747990802, arrivals 139/120. -/
theorem cell10_arrivals :
    iter 139 747990802 = 1 ∧ iter 120 6731917217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747990802 ↔ P 6731917217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 747990802 ≠ iter k 6731917217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 634: u = 1187 + 634*4096 = 2598051, B = 1496477458, arrivals 140/124. -/
theorem cell11_arrivals :
    iter 140 1496477458 = 1 ∧ iter 124 13468297121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1496477458 ↔ P 13468297121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 139, value 2. -/
theorem cell11_meet : iter 139 1496477458 = iter 139 13468297121 := by
  decide +kernel
/-- Cell 12 at j = 634: u = 7331 + 634*8192 = 5201059, B = 2995810066, arrivals 111/130. -/
theorem cell12_arrivals :
    iter 111 2995810066 = 1 ∧ iter 130 26962290593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2995810066 ↔ P 26962290593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2995810066 ≠ iter k 26962290593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 634: u = 3235 + 634*16384 = 10390691, B = 5985038098, arrivals 112/112. -/
theorem cell13_arrivals :
    iter 112 5985038098 = 1 ∧ iter 112 53865342881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5985038098 ↔ P 53865342881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 102, value 11. -/
theorem cell13_meet : iter 102 5985038098 = iter 102 53865342881 := by
  decide +kernel
/-- Cell 14 at j = 634: u = 11427 + 634*32768 = 20786339, B = 11972931346, arrivals 113/178. -/
theorem cell14_arrivals :
    iter 113 11972931346 = 1 ∧ iter 178 107756382113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11972931346 ↔ P 107756382113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11972931346 ≠ iter k 107756382113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 634: u = 27811 + 634*131072 = 83127459, B = 47881416466, arrivals 115/88. -/
theorem cell16_arrivals :
    iter 115 47881416466 = 1 ∧ iter 88 430932748193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47881416466 ↔ P 430932748193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 47881416466 ≠ iter k 430932748193 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 634: u = 224419 + 634*262144 = 166423715, B = 95860059922, arrivals 162/238. -/
theorem cell17_arrivals :
    iter 162 95860059922 = 1 ∧ iter 238 862740539297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95860059922 ↔ P 862740539297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 237, value 2. -/
theorem cell17_meet : iter 237 95860059922 = iter 237 862740539297 := by
  decide +kernel
/-- Cell 18 at j = 634: u = 93347 + 634*524288 = 332491939, B = 191515356946, arrivals 220/304. -/
theorem cell18_arrivals :
    iter 220 191515356946 = 1 ∧ iter 304 1723638212513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191515356946 ↔ P 1723638212513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 303, value 2. -/
theorem cell18_meet : iter 303 191515356946 = iter 303 1723638212513 := by
  decide +kernel
/-- Cell 28 at j = 634: u = 409824419 + 634*452984832 = 287602207907, B = 165658871754514, arrivals 198/198. -/
theorem cell28_arrivals :
    iter 198 165658871754514 = 1 ∧ iter 198 1490929845790625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165658871754514 ↔ P 1490929845790625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 64, value 5546945171. -/
theorem cell28_meet : iter 64 165658871754514 = iter 64 1490929845790625 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 634: [1, 2, 6, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1461394 ≠ iter k 13152545 ∧
    iter k 2925586 ≠ iter k 26330273 ∧
    iter k 46800658 ≠ iter k 421205921 ∧
    iter k 747990802 ≠ iter k 6731917217 ∧
    iter k 2995810066 ≠ iter k 26962290593 ∧
    iter k 11972931346 ≠ iter k 107756382113 ∧
    iter k 47881416466 ≠ iter k 430932748193 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ634
