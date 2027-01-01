set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3732.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3732, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3732 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3732.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3732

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










/-- Cell 0 at j = 3732: u = 0 + 3732*2 = 7464, B = 4299346, arrivals 176/157. -/
theorem cell0_arrivals :
    iter 176 4299346 = 1 ∧ iter 157 38694113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4299346 ↔ P 38694113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4299346 ≠ iter k 38694113 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3732: u = 1 + 3732*4 = 14929, B = 8599186, arrivals 112/131. -/
theorem cell1_arrivals :
    iter 112 8599186 = 1 ∧ iter 131 77392673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8599186 ↔ P 77392673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8599186 ≠ iter k 77392673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3732: u = 7 + 3732*8 = 29863, B = 17201170, arrivals 70/159. -/
theorem cell2_arrivals :
    iter 70 17201170 = 1 ∧ iter 159 154810529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17201170 ↔ P 154810529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17201170 ≠ iter k 154810529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3732: u = 11 + 3732*16 = 59723, B = 34400530, arrivals 244/160. -/
theorem cell3_arrivals :
    iter 244 34400530 = 1 ∧ iter 160 309604769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34400530 ↔ P 309604769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 243, value 2. -/
theorem cell3_meet : iter 243 34400530 = iter 243 309604769 := by
  decide +kernel
/-- Cell 4 at j = 3732: u = 19 + 3732*32 = 119443, B = 68799250, arrivals 115/161. -/
theorem cell4_arrivals :
    iter 115 68799250 = 1 ∧ iter 161 619193249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68799250 ↔ P 619193249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 68799250 = iter 160 619193249 := by
  decide +kernel
/-- Cell 5 at j = 3732: u = 3 + 3732*64 = 238851, B = 137578258, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 137578258 = 1 ∧ iter 89 1238204321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137578258 ↔ P 1238204321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 13073933. -/
theorem cell5_meet : iter 24 137578258 = iter 24 1238204321 := by
  decide +kernel
/-- Cell 6 at j = 3732: u = 99 + 3732*128 = 477795, B = 275210002, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 275210002 = 1 ∧ iter 163 2476890017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275210002 ↔ P 2476890017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 4903679. -/
theorem cell6_meet : iter 28 275210002 = iter 28 2476890017 := by
  decide +kernel
/-- Cell 7 at j = 3732: u = 35 + 3732*256 = 955427, B = 550326034, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 550326034 = 1 ∧ iter 202 4952934305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550326034 ↔ P 4952934305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55094744. -/
theorem cell7_meet : iter 16 550326034 = iter 16 4952934305 := by
  decide +kernel
/-- Cell 8 at j = 3732: u = 419 + 3732*512 = 1911203, B = 1100853010, arrivals 176/165. -/
theorem cell8_arrivals :
    iter 176 1100853010 = 1 ∧ iter 165 9907677089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1100853010 ↔ P 9907677089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1100853010 ≠ iter k 9907677089 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3732: u = 675 + 3732*1024 = 3822243, B = 2201612050, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 2201612050 = 1 ∧ iter 185 19814508449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2201612050 ↔ P 19814508449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 88, value 21017. -/
theorem cell9_meet : iter 88 2201612050 = iter 88 19814508449 := by
  decide +kernel
/-- Cell 10 at j = 3732: u = 163 + 3732*2048 = 7643299, B = 4402540306, arrivals 167/186. -/
theorem cell10_arrivals :
    iter 167 4402540306 = 1 ∧ iter 186 39622862753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4402540306 ↔ P 39622862753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4402540306 ≠ iter k 39622862753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3732: u = 1187 + 3732*4096 = 15287459, B = 8805576466, arrivals 317/214. -/
theorem cell11_arrivals :
    iter 317 8805576466 = 1 ∧ iter 214 79250188193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8805576466 ↔ P 79250188193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8805576466 ≠ iter k 79250188193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3732: u = 7331 + 3732*8192 = 30579875, B = 17614008082, arrivals 169/169. -/
theorem cell12_arrivals :
    iter 169 17614008082 = 1 ∧ iter 169 158526072737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17614008082 ↔ P 158526072737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 82, value 1195742. -/
theorem cell12_meet : iter 82 17614008082 = iter 82 158526072737 := by
  decide +kernel
/-- Cell 13 at j = 3732: u = 3235 + 3732*16384 = 61148323, B = 35221434130, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 35221434130 = 1 ∧ iter 151 316992907169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35221434130 ↔ P 316992907169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 10075232. -/
theorem cell13_meet : iter 72 35221434130 = iter 72 316992907169 := by
  decide +kernel
/-- Cell 14 at j = 3732: u = 11427 + 3732*32768 = 122301603, B = 70445723410, arrivals 171/231. -/
theorem cell14_arrivals :
    iter 171 70445723410 = 1 ∧ iter 231 634011510689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70445723410 ↔ P 634011510689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 70445723410 = iter 230 634011510689 := by
  decide +kernel
/-- Cell 16 at j = 3732: u = 27811 + 3732*131072 = 489188515, B = 281772584722, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 281772584722 = 1 ∧ iter 192 2535953262497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281772584722 ↔ P 2535953262497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 79, value 629705. -/
theorem cell16_meet : iter 79 281772584722 = iter 79 2535953262497 := by
  decide +kernel
/-- Cell 17 at j = 3732: u = 224419 + 3732*262144 = 978545827, B = 563642396434, arrivals 174/231. -/
theorem cell17_arrivals :
    iter 174 563642396434 = 1 ∧ iter 231 5072781567905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563642396434 ↔ P 5072781567905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 563642396434 ≠ iter k 5072781567905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3732: u = 93347 + 3732*524288 = 1956736163, B = 1127080029970, arrivals 213/213. -/
theorem cell18_arrivals :
    iter 213 1127080029970 = 1 ∧ iter 213 10143720269729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127080029970 ↔ P 10143720269729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 106, value 9974. -/
theorem cell18_meet : iter 106 1127080029970 = iter 106 10143720269729 := by
  decide +kernel
/-- Cell 28 at j = 3732: u = 409824419 + 3732*452984832 = 1690949217443, B = 973986749247250, arrivals 264/240. -/
theorem cell28_arrivals :
    iter 264 973986749247250 = 1 ∧ iter 240 8765880743225249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973986749247250 ↔ P 8765880743225249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 263, value 2. -/
theorem cell28_meet : iter 263 973986749247250 = iter 263 8765880743225249 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3732: [0, 1, 2, 8, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4299346 ≠ iter k 38694113 ∧
    iter k 8599186 ≠ iter k 77392673 ∧
    iter k 17201170 ≠ iter k 154810529 ∧
    iter k 1100853010 ≠ iter k 9907677089 ∧
    iter k 4402540306 ≠ iter k 39622862753 ∧
    iter k 8805576466 ≠ iter k 79250188193 ∧
    iter k 563642396434 ≠ iter k 5072781567905 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3732
