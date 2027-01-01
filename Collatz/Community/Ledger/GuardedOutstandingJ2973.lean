set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2973.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2973, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2973 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2973.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2973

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










/-- Cell 0 at j = 2973: u = 0 + 2973*2 = 5946, B = 3424978, arrivals 144/182. -/
theorem cell0_arrivals :
    iter 144 3424978 = 1 ∧ iter 182 30824801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3424978 ↔ P 30824801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 181, value 2. -/
theorem cell0_meet : iter 181 3424978 = iter 181 30824801 := by
  decide +kernel
/-- Cell 1 at j = 2973: u = 1 + 2973*4 = 11893, B = 6850450, arrivals 107/183. -/
theorem cell1_arrivals :
    iter 107 6850450 = 1 ∧ iter 183 61654049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6850450 ↔ P 61654049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 182, value 2. -/
theorem cell1_meet : iter 182 6850450 = iter 182 61654049 := by
  decide +kernel
/-- Cell 2 at j = 2973: u = 7 + 2973*8 = 23791, B = 13703698, arrivals 127/108. -/
theorem cell2_arrivals :
    iter 127 13703698 = 1 ∧ iter 108 123333281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13703698 ↔ P 123333281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13703698 ≠ iter k 123333281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2973: u = 11 + 2973*16 = 47579, B = 27405586, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 27405586 = 1 ∧ iter 93 246650273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27405586 ↔ P 246650273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 2114282. -/
theorem cell3_meet : iter 56 27405586 = iter 56 246650273 := by
  decide +kernel
/-- Cell 4 at j = 2973: u = 19 + 2973*32 = 95155, B = 54809362, arrivals 148/94. -/
theorem cell4_arrivals :
    iter 148 54809362 = 1 ∧ iter 94 493284257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54809362 ↔ P 493284257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 54809362 = iter 147 493284257 := by
  decide +kernel
/-- Cell 5 at j = 2973: u = 3 + 2973*64 = 190275, B = 109598482, arrivals 176/160. -/
theorem cell5_arrivals :
    iter 176 109598482 = 1 ∧ iter 160 986386337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109598482 ↔ P 986386337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 109598482 = iter 175 986386337 := by
  decide +kernel
/-- Cell 6 at j = 2973: u = 99 + 2973*128 = 380643, B = 219250450, arrivals 234/131. -/
theorem cell6_arrivals :
    iter 234 219250450 = 1 ∧ iter 131 1973254049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219250450 ↔ P 1973254049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 219250450 ≠ iter k 1973254049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2973: u = 35 + 2973*256 = 761123, B = 438406930, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 438406930 = 1 ∧ iter 151 3945662369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438406930 ↔ P 3945662369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 63, value 29360. -/
theorem cell7_meet : iter 63 438406930 = iter 63 3945662369 := by
  decide +kernel
/-- Cell 8 at j = 2973: u = 419 + 2973*512 = 1522595, B = 877014802, arrivals 117/163. -/
theorem cell8_arrivals :
    iter 117 877014802 = 1 ∧ iter 163 7893133217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877014802 ↔ P 7893133217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 877014802 = iter 162 7893133217 := by
  decide +kernel
/-- Cell 9 at j = 2973: u = 675 + 2973*1024 = 3045027, B = 1753935634, arrivals 180/134. -/
theorem cell9_arrivals :
    iter 180 1753935634 = 1 ∧ iter 134 15785420705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1753935634 ↔ P 15785420705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1753935634 = iter 179 15785420705 := by
  decide +kernel
/-- Cell 10 at j = 2973: u = 163 + 2973*2048 = 6088867, B = 3507187474, arrivals 81/276. -/
theorem cell10_arrivals :
    iter 81 3507187474 = 1 ∧ iter 276 31564687265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3507187474 ↔ P 31564687265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3507187474 ≠ iter k 31564687265 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2973: u = 1187 + 2973*4096 = 12178595, B = 7014870802, arrivals 120/166. -/
theorem cell11_arrivals :
    iter 120 7014870802 = 1 ∧ iter 166 63133837217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7014870802 ↔ P 63133837217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 7014870802 = iter 165 63133837217 := by
  decide +kernel
/-- Cell 12 at j = 2973: u = 7331 + 2973*8192 = 24362147, B = 14032596754, arrivals 137/137. -/
theorem cell12_arrivals :
    iter 137 14032596754 = 1 ∧ iter 137 126293370785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14032596754 ↔ P 126293370785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 127, value 11. -/
theorem cell12_meet : iter 127 14032596754 = iter 127 126293370785 := by
  decide +kernel
/-- Cell 13 at j = 2973: u = 3235 + 2973*16384 = 48712867, B = 28058611474, arrivals 168/184. -/
theorem cell13_arrivals :
    iter 168 28058611474 = 1 ∧ iter 184 252527503265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28058611474 ↔ P 252527503265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 28058611474 = iter 183 252527503265 := by
  decide +kernel
/-- Cell 14 at j = 2973: u = 11427 + 2973*32768 = 97430691, B = 56120078098, arrivals 185/123. -/
theorem cell14_arrivals :
    iter 185 56120078098 = 1 ∧ iter 123 505080702881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56120078098 ↔ P 505080702881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 56120078098 = iter 184 505080702881 := by
  decide +kernel
/-- Cell 16 at j = 2973: u = 27811 + 2973*131072 = 389704867, B = 224470003474, arrivals 198/263. -/
theorem cell16_arrivals :
    iter 198 224470003474 = 1 ∧ iter 263 2020230031265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224470003474 ↔ P 2020230031265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 224470003474 ≠ iter k 2020230031265 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2973: u = 224419 + 2973*262144 = 779578531, B = 449037233938, arrivals 123/226. -/
theorem cell17_arrivals :
    iter 123 449037233938 = 1 ∧ iter 226 4041335105441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449037233938 ↔ P 4041335105441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 449037233938 ≠ iter k 4041335105441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2973: u = 93347 + 2973*524288 = 1558801571, B = 897869704978, arrivals 170/189. -/
theorem cell18_arrivals :
    iter 170 897869704978 = 1 ∧ iter 189 8080827344801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897869704978 ↔ P 8080827344801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 897869704978 ≠ iter k 8080827344801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2973: u = 409824419 + 2973*452984832 = 1347133729955, B = 775949028454162, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 775949028454162 = 1 ∧ iter 224 6983541256087457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775949028454162 ↔ P 6983541256087457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 156, value 5168. -/
theorem cell28_meet : iter 156 775949028454162 = iter 156 6983541256087457 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2973: [2, 6, 10, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13703698 ≠ iter k 123333281 ∧
    iter k 219250450 ≠ iter k 1973254049 ∧
    iter k 3507187474 ≠ iter k 31564687265 ∧
    iter k 224470003474 ≠ iter k 2020230031265 ∧
    iter k 449037233938 ≠ iter k 4041335105441 ∧
    iter k 897869704978 ≠ iter k 8080827344801 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2973
