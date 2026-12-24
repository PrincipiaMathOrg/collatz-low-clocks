set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1901.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1901, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1901 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1901.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1901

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










/-- Cell 0 at j = 1901: u = 0 + 1901*2 = 3802, B = 2190034, arrivals 61/72. -/
theorem cell0_arrivals :
    iter 61 2190034 = 1 ∧ iter 72 19710305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2190034 ↔ P 19710305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2190034 ≠ iter k 19710305 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1901: u = 1 + 1901*4 = 7605, B = 4380562, arrivals 100/130. -/
theorem cell1_arrivals :
    iter 100 4380562 = 1 ∧ iter 130 39425057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4380562 ↔ P 39425057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 129, value 2. -/
theorem cell1_meet : iter 129 4380562 = iter 129 39425057 := by
  decide +kernel
/-- Cell 2 at j = 1901: u = 7 + 1901*8 = 15215, B = 8763922, arrivals 74/131. -/
theorem cell2_arrivals :
    iter 74 8763922 = 1 ∧ iter 131 78875297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8763922 ↔ P 78875297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8763922 ≠ iter k 78875297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1901: u = 11 + 1901*16 = 30427, B = 17526034, arrivals 102/116. -/
theorem cell3_arrivals :
    iter 102 17526034 = 1 ∧ iter 116 157734305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17526034 ↔ P 157734305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 115, value 2. -/
theorem cell3_meet : iter 115 17526034 = iter 115 157734305 := by
  decide +kernel
/-- Cell 4 at j = 1901: u = 19 + 1901*32 = 60851, B = 35050258, arrivals 103/122. -/
theorem cell4_arrivals :
    iter 103 35050258 = 1 ∧ iter 122 315452321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35050258 ↔ P 315452321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35050258 ≠ iter k 315452321 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1901: u = 3 + 1901*64 = 121667, B = 70080274, arrivals 207/118. -/
theorem cell5_arrivals :
    iter 207 70080274 = 1 ∧ iter 118 630722465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70080274 ↔ P 630722465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70080274 ≠ iter k 630722465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1901: u = 99 + 1901*128 = 243427, B = 140214034, arrivals 143/105. -/
theorem cell6_arrivals :
    iter 143 140214034 = 1 ∧ iter 105 1261926305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140214034 ↔ P 1261926305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 140214034 = iter 142 1261926305 := by
  decide +kernel
/-- Cell 7 at j = 1901: u = 35 + 1901*256 = 486691, B = 280334098, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 280334098 = 1 ∧ iter 136 2523006881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280334098 ↔ P 2523006881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 107, value 911. -/
theorem cell7_meet : iter 107 280334098 = iter 107 2523006881 := by
  decide +kernel
/-- Cell 8 at j = 1901: u = 419 + 1901*512 = 973731, B = 560869138, arrivals 107/183. -/
theorem cell8_arrivals :
    iter 107 560869138 = 1 ∧ iter 183 5047822241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560869138 ↔ P 5047822241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 182, value 2. -/
theorem cell8_meet : iter 182 560869138 = iter 182 5047822241 := by
  decide +kernel
/-- Cell 9 at j = 1901: u = 675 + 1901*1024 = 1947299, B = 1121644306, arrivals 249/249. -/
theorem cell9_arrivals :
    iter 249 1121644306 = 1 ∧ iter 249 10094798753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121644306 ↔ P 10094798753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 93, value 81308. -/
theorem cell9_meet : iter 93 1121644306 = iter 93 10094798753 := by
  decide +kernel
/-- Cell 10 at j = 1901: u = 163 + 1901*2048 = 3893411, B = 2242604818, arrivals 139/139. -/
theorem cell10_arrivals :
    iter 139 2242604818 = 1 ∧ iter 139 20183443361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2242604818 ↔ P 20183443361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 84, value 114176. -/
theorem cell10_meet : iter 84 2242604818 = iter 84 20183443361 := by
  decide +kernel
/-- Cell 11 at j = 1901: u = 1187 + 1901*4096 = 7787683, B = 4485705490, arrivals 213/140. -/
theorem cell11_arrivals :
    iter 213 4485705490 = 1 ∧ iter 140 40371349409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4485705490 ↔ P 40371349409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4485705490 ≠ iter k 40371349409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1901: u = 7331 + 1901*8192 = 15580323, B = 8974266130, arrivals 141/179. -/
theorem cell12_arrivals :
    iter 141 8974266130 = 1 ∧ iter 179 80768395169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8974266130 ↔ P 80768395169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 8974266130 = iter 178 80768395169 := by
  decide +kernel
/-- Cell 13 at j = 1901: u = 3235 + 1901*16384 = 31149219, B = 17941950226, arrivals 142/126. -/
theorem cell13_arrivals :
    iter 142 17941950226 = 1 ∧ iter 126 161477552033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17941950226 ↔ P 161477552033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 141, value 2. -/
theorem cell13_meet : iter 141 17941950226 = iter 141 161477552033 := by
  decide +kernel
/-- Cell 14 at j = 1901: u = 11427 + 1901*32768 = 62303395, B = 35886755602, arrivals 143/208. -/
theorem cell14_arrivals :
    iter 143 35886755602 = 1 ∧ iter 208 322980800417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35886755602 ↔ P 322980800417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35886755602 ≠ iter k 322980800417 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1901: u = 27811 + 1901*131072 = 249195683, B = 143536713490, arrivals 145/218. -/
theorem cell16_arrivals :
    iter 145 143536713490 = 1 ∧ iter 218 1291830421409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143536713490 ↔ P 1291830421409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 143536713490 ≠ iter k 1291830421409 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1901: u = 224419 + 1901*262144 = 498560163, B = 287170653970, arrivals 116/146. -/
theorem cell17_arrivals :
    iter 116 287170653970 = 1 ∧ iter 146 2584535885729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287170653970 ↔ P 2584535885729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 145, value 2. -/
theorem cell17_meet : iter 145 287170653970 = iter 145 2584535885729 := by
  decide +kernel
/-- Cell 18 at j = 1901: u = 93347 + 1901*524288 = 996764835, B = 574136545042, arrivals 147/220. -/
theorem cell18_arrivals :
    iter 147 574136545042 = 1 ∧ iter 220 5167228905377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574136545042 ↔ P 5167228905377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 574136545042 ≠ iter k 5167228905377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1901: u = 409824419 + 1901*452984832 = 861533990051, B = 496243578269458, arrivals 122/309. -/
theorem cell28_arrivals :
    iter 122 496243578269458 = 1 ∧ iter 309 4466192204425121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496243578269458 ↔ P 4466192204425121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 496243578269458 ≠ iter k 4466192204425121 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1901: [0, 2, 4, 5, 11, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2190034 ≠ iter k 19710305 ∧
    iter k 8763922 ≠ iter k 78875297 ∧
    iter k 35050258 ≠ iter k 315452321 ∧
    iter k 70080274 ≠ iter k 630722465 ∧
    iter k 4485705490 ≠ iter k 40371349409 ∧
    iter k 35886755602 ≠ iter k 322980800417 ∧
    iter k 143536713490 ≠ iter k 1291830421409 ∧
    iter k 574136545042 ≠ iter k 5167228905377 ∧
    iter k 496243578269458 ≠ iter k 4466192204425121 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1901
