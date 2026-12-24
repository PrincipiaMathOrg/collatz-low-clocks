set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2127.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2127, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2127 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2127.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2127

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










/-- Cell 0 at j = 2127: u = 0 + 2127*2 = 4254, B = 2450386, arrivals 153/134. -/
theorem cell0_arrivals :
    iter 153 2450386 = 1 ∧ iter 134 22053473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2450386 ↔ P 22053473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2450386 ≠ iter k 22053473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2127: u = 1 + 2127*4 = 8509, B = 4901266, arrivals 116/173. -/
theorem cell1_arrivals :
    iter 116 4901266 = 1 ∧ iter 173 44111393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4901266 ↔ P 44111393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4901266 ≠ iter k 44111393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2127: u = 7 + 2127*8 = 17023, B = 9805330, arrivals 144/144. -/
theorem cell2_arrivals :
    iter 144 9805330 = 1 ∧ iter 144 88247969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9805330 ↔ P 88247969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 87356. -/
theorem cell2_meet : iter 29 9805330 = iter 29 88247969 := by
  decide +kernel
/-- Cell 3 at j = 2127: u = 11 + 2127*16 = 34043, B = 19608850, arrivals 145/83. -/
theorem cell3_arrivals :
    iter 145 19608850 = 1 ∧ iter 83 176479649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19608850 ↔ P 176479649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 19608850 = iter 144 176479649 := by
  decide +kernel
/-- Cell 4 at j = 2127: u = 19 + 2127*32 = 68083, B = 39215890, arrivals 138/157. -/
theorem cell4_arrivals :
    iter 138 39215890 = 1 ∧ iter 157 352943009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39215890 ↔ P 352943009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39215890 ≠ iter k 352943009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2127: u = 3 + 2127*64 = 136131, B = 78411538, arrivals 223/223. -/
theorem cell5_arrivals :
    iter 223 78411538 = 1 ∧ iter 223 705703841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78411538 ↔ P 705703841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 75, value 681311. -/
theorem cell5_meet : iter 75 78411538 = iter 75 705703841 := by
  decide +kernel
/-- Cell 6 at j = 2127: u = 99 + 2127*128 = 272355, B = 156876562, arrivals 205/75. -/
theorem cell6_arrivals :
    iter 205 156876562 = 1 ∧ iter 75 1411889057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156876562 ↔ P 1411889057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 204, value 2. -/
theorem cell6_meet : iter 204 156876562 = iter 204 1411889057 := by
  decide +kernel
/-- Cell 7 at j = 2127: u = 35 + 2127*256 = 544547, B = 313659154, arrivals 179/179. -/
theorem cell7_arrivals :
    iter 179 313659154 = 1 ∧ iter 179 2822932385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313659154 ↔ P 2822932385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 70652999. -/
theorem cell7_meet : iter 18 313659154 = iter 18 2822932385 := by
  decide +kernel
/-- Cell 8 at j = 2127: u = 419 + 2127*512 = 1089443, B = 627519250, arrivals 180/180. -/
theorem cell8_arrivals :
    iter 180 627519250 = 1 ∧ iter 180 5647673249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627519250 ↔ P 5647673249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 49, value 8500241. -/
theorem cell8_meet : iter 49 627519250 = iter 49 5647673249 := by
  decide +kernel
/-- Cell 9 at j = 2127: u = 675 + 2127*1024 = 2178723, B = 1254944530, arrivals 89/89. -/
theorem cell9_arrivals :
    iter 89 1254944530 = 1 ∧ iter 89 11294500769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1254944530 ↔ P 11294500769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 1768754. -/
theorem cell9_meet : iter 38 1254944530 = iter 38 11294500769 := by
  decide +kernel
/-- Cell 10 at j = 2127: u = 163 + 2127*2048 = 4356259, B = 2509205266, arrivals 163/209. -/
theorem cell10_arrivals :
    iter 163 2509205266 = 1 ∧ iter 209 22582847393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2509205266 ↔ P 22582847393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 208, value 2. -/
theorem cell10_meet : iter 208 2509205266 = iter 208 22582847393 := by
  decide +kernel
/-- Cell 11 at j = 2127: u = 1187 + 2127*4096 = 8713379, B = 5018906386, arrivals 88/183. -/
theorem cell11_arrivals :
    iter 88 5018906386 = 1 ∧ iter 183 45170157473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5018906386 ↔ P 45170157473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5018906386 ≠ iter k 45170157473 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2127: u = 7331 + 2127*8192 = 17431715, B = 10040667922, arrivals 146/211. -/
theorem cell12_arrivals :
    iter 146 10040667922 = 1 ∧ iter 211 90366011297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10040667922 ↔ P 90366011297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10040667922 ≠ iter k 90366011297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2127: u = 3235 + 2127*16384 = 34852003, B = 20074753810, arrivals 212/128. -/
theorem cell13_arrivals :
    iter 212 20074753810 = 1 ∧ iter 128 180672784289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20074753810 ↔ P 180672784289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 211, value 2. -/
theorem cell13_meet : iter 211 20074753810 = iter 211 180672784289 := by
  decide +kernel
/-- Cell 14 at j = 2127: u = 11427 + 2127*32768 = 69708963, B = 40152362770, arrivals 232/213. -/
theorem cell14_arrivals :
    iter 232 40152362770 = 1 ∧ iter 213 361371264929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40152362770 ↔ P 361371264929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40152362770 ≠ iter k 361371264929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2127: u = 27811 + 2127*131072 = 278817955, B = 160599142162, arrivals 188/188. -/
theorem cell16_arrivals :
    iter 188 160599142162 = 1 ∧ iter 188 1445392279457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160599142162 ↔ P 1445392279457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 92, value 287450. -/
theorem cell16_meet : iter 92 160599142162 = iter 92 1445392279457 := by
  decide +kernel
/-- Cell 17 at j = 2127: u = 224419 + 2127*262144 = 557804707, B = 321295511314, arrivals 159/159. -/
theorem cell17_arrivals :
    iter 159 321295511314 = 1 ∧ iter 159 2891659601825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321295511314 ↔ P 2891659601825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 109, value 9596. -/
theorem cell17_meet : iter 109 321295511314 = iter 109 2891659601825 := by
  decide +kernel
/-- Cell 18 at j = 2127: u = 93347 + 2127*524288 = 1115253923, B = 642386259730, arrivals 190/198. -/
theorem cell18_arrivals :
    iter 190 642386259730 = 1 ∧ iter 198 5781476337569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642386259730 ↔ P 5781476337569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 642386259730 = iter 197 5781476337569 := by
  decide +kernel
/-- Cell 28 at j = 2127: u = 409824419 + 2127*452984832 = 963908562083, B = 555211331759890, arrivals 184/301. -/
theorem cell28_arrivals :
    iter 184 555211331759890 = 1 ∧ iter 301 4996901985839009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555211331759890 ↔ P 4996901985839009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 555211331759890 ≠ iter k 4996901985839009 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2127: [0, 1, 4, 11, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2450386 ≠ iter k 22053473 ∧
    iter k 4901266 ≠ iter k 44111393 ∧
    iter k 39215890 ≠ iter k 352943009 ∧
    iter k 5018906386 ≠ iter k 45170157473 ∧
    iter k 10040667922 ≠ iter k 90366011297 ∧
    iter k 40152362770 ≠ iter k 361371264929 ∧
    iter k 555211331759890 ≠ iter k 4996901985839009 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2127
