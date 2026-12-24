set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1982.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1982, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1982 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1982.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1982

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










/-- Cell 0 at j = 1982: u = 0 + 1982*2 = 3964, B = 2283346, arrivals 88/72. -/
theorem cell0_arrivals :
    iter 88 2283346 = 1 ∧ iter 72 20550113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2283346 ↔ P 20550113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 87, value 2. -/
theorem cell0_meet : iter 87 2283346 = iter 87 20550113 := by
  decide +kernel
/-- Cell 1 at j = 1982: u = 1 + 1982*4 = 7929, B = 4567186, arrivals 46/57. -/
theorem cell1_arrivals :
    iter 46 4567186 = 1 ∧ iter 57 41104673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4567186 ↔ P 41104673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4567186 ≠ iter k 41104673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1982: u = 7 + 1982*8 = 15863, B = 9137170, arrivals 147/128. -/
theorem cell2_arrivals :
    iter 147 9137170 = 1 ∧ iter 128 82234529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9137170 ↔ P 82234529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9137170 ≠ iter k 82234529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1982: u = 11 + 1982*16 = 31723, B = 18272530, arrivals 110/110. -/
theorem cell3_arrivals :
    iter 110 18272530 = 1 ∧ iter 110 164452769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18272530 ↔ P 164452769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 1098830. -/
theorem cell3_meet : iter 31 18272530 = iter 31 164452769 := by
  decide +kernel
/-- Cell 4 at j = 1982: u = 19 + 1982*32 = 63443, B = 36543250, arrivals 84/111. -/
theorem cell4_arrivals :
    iter 84 36543250 = 1 ∧ iter 111 328889249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36543250 ↔ P 328889249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36543250 ≠ iter k 328889249 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1982: u = 3 + 1982*64 = 126851, B = 73066258, arrivals 131/161. -/
theorem cell5_arrivals :
    iter 131 73066258 = 1 ∧ iter 161 657596321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73066258 ↔ P 657596321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 73066258 = iter 160 657596321 := by
  decide +kernel
/-- Cell 6 at j = 1982: u = 99 + 1982*128 = 253795, B = 146186002, arrivals 113/197. -/
theorem cell6_arrivals :
    iter 113 146186002 = 1 ∧ iter 197 1315674017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146186002 ↔ P 1315674017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 196, value 2. -/
theorem cell6_meet : iter 196 146186002 = iter 196 1315674017 := by
  decide +kernel
/-- Cell 7 at j = 1982: u = 35 + 1982*256 = 507427, B = 292278034, arrivals 152/190. -/
theorem cell7_arrivals :
    iter 152 292278034 = 1 ∧ iter 190 2630502305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292278034 ↔ P 2630502305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 189, value 2. -/
theorem cell7_meet : iter 189 292278034 = iter 189 2630502305 := by
  decide +kernel
/-- Cell 8 at j = 1982: u = 419 + 1982*512 = 1015203, B = 584757010, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 584757010 = 1 ∧ iter 161 5262813089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584757010 ↔ P 5262813089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 65859446. -/
theorem cell8_meet : iter 19 584757010 = iter 19 5262813089 := by
  decide +kernel
/-- Cell 9 at j = 1982: u = 675 + 1982*1024 = 2030243, B = 1169420050, arrivals 154/89. -/
theorem cell9_arrivals :
    iter 154 1169420050 = 1 ∧ iter 89 10524780449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169420050 ↔ P 10524780449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1169420050 ≠ iter k 10524780449 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1982: u = 163 + 1982*2048 = 4059299, B = 2338156306, arrivals 82/136. -/
theorem cell10_arrivals :
    iter 82 2338156306 = 1 ∧ iter 136 21043406753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2338156306 ↔ P 21043406753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 2338156306 = iter 135 21043406753 := by
  decide +kernel
/-- Cell 11 at j = 1982: u = 1187 + 1982*4096 = 8119459, B = 4676808466, arrivals 175/175. -/
theorem cell11_arrivals :
    iter 175 4676808466 = 1 ∧ iter 175 42091276193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4676808466 ↔ P 42091276193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 27777044. -/
theorem cell11_meet : iter 28 4676808466 = iter 28 42091276193 := by
  decide +kernel
/-- Cell 12 at j = 1982: u = 7331 + 1982*8192 = 16243875, B = 9356472082, arrivals 138/195. -/
theorem cell12_arrivals :
    iter 138 9356472082 = 1 ∧ iter 195 84208248737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9356472082 ↔ P 84208248737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9356472082 ≠ iter k 84208248737 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1982: u = 3235 + 1982*16384 = 32476323, B = 18706362130, arrivals 196/196. -/
theorem cell13_arrivals :
    iter 196 18706362130 = 1 ∧ iter 196 168357259169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18706362130 ↔ P 168357259169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 1307. -/
theorem cell13_meet : iter 84 18706362130 = iter 84 168357259169 := by
  decide +kernel
/-- Cell 14 at j = 1982: u = 11427 + 1982*32768 = 64957603, B = 37415579410, arrivals 178/186. -/
theorem cell14_arrivals :
    iter 178 37415579410 = 1 ∧ iter 186 336740214689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37415579410 ↔ P 336740214689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 185, value 2. -/
theorem cell14_meet : iter 185 37415579410 = iter 185 336740214689 := by
  decide +kernel
/-- Cell 16 at j = 1982: u = 27811 + 1982*131072 = 259812515, B = 149652008722, arrivals 169/283. -/
theorem cell16_arrivals :
    iter 169 149652008722 = 1 ∧ iter 283 1346868078497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149652008722 ↔ P 1346868078497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 282, value 2. -/
theorem cell16_meet : iter 282 149652008722 = iter 282 1346868078497 := by
  decide +kernel
/-- Cell 17 at j = 1982: u = 224419 + 1982*262144 = 519793827, B = 299401244434, arrivals 200/208. -/
theorem cell17_arrivals :
    iter 200 299401244434 = 1 ∧ iter 208 2694611199905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299401244434 ↔ P 2694611199905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 299401244434 = iter 207 2694611199905 := by
  decide +kernel
/-- Cell 18 at j = 1982: u = 93347 + 1982*524288 = 1039232163, B = 598597725970, arrivals 128/158. -/
theorem cell18_arrivals :
    iter 128 598597725970 = 1 ∧ iter 158 5387379533729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598597725970 ↔ P 5387379533729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 157, value 2. -/
theorem cell18_meet : iter 157 598597725970 = iter 157 5387379533729 := by
  decide +kernel
/-- Cell 28 at j = 1982: u = 409824419 + 1982*452984832 = 898225761443, B = 517378038591250, arrivals 206/290. -/
theorem cell28_arrivals :
    iter 206 517378038591250 = 1 ∧ iter 290 4656402347321249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517378038591250 ↔ P 4656402347321249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 289, value 2. -/
theorem cell28_meet : iter 289 517378038591250 = iter 289 4656402347321249 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1982: [1, 2, 4, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4567186 ≠ iter k 41104673 ∧
    iter k 9137170 ≠ iter k 82234529 ∧
    iter k 36543250 ≠ iter k 328889249 ∧
    iter k 1169420050 ≠ iter k 10524780449 ∧
    iter k 9356472082 ≠ iter k 84208248737 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1982
