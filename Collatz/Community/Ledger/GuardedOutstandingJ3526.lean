set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3526.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3526, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3526 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3526.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3526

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










/-- Cell 0 at j = 3526: u = 0 + 3526*2 = 7052, B = 4062034, arrivals 76/168. -/
theorem cell0_arrivals :
    iter 76 4062034 = 1 ∧ iter 168 36558305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4062034 ↔ P 36558305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4062034 = iter 167 36558305 := by
  decide +kernel
/-- Cell 1 at j = 3526: u = 1 + 3526*4 = 14105, B = 8124562, arrivals 123/123. -/
theorem cell1_arrivals :
    iter 123 8124562 = 1 ∧ iter 123 73121057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8124562 ↔ P 73121057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 7247. -/
theorem cell1_meet : iter 45 8124562 = iter 45 73121057 := by
  decide +kernel
/-- Cell 2 at j = 3526: u = 7 + 3526*8 = 28215, B = 16251922, arrivals 132/178. -/
theorem cell2_arrivals :
    iter 132 16251922 = 1 ∧ iter 178 146267297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16251922 ↔ P 146267297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 16251922 = iter 177 146267297 := by
  decide +kernel
/-- Cell 3 at j = 3526: u = 11 + 3526*16 = 56427, B = 32502034, arrivals 117/152. -/
theorem cell3_arrivals :
    iter 117 32502034 = 1 ∧ iter 152 292518305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32502034 ↔ P 292518305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32502034 ≠ iter k 292518305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3526: u = 19 + 3526*32 = 112851, B = 65002258, arrivals 153/69. -/
theorem cell4_arrivals :
    iter 153 65002258 = 1 ∧ iter 69 585020321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65002258 ↔ P 585020321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 65002258 = iter 152 585020321 := by
  decide +kernel
/-- Cell 5 at j = 3526: u = 3 + 3526*64 = 225667, B = 129984274, arrivals 81/257. -/
theorem cell5_arrivals :
    iter 81 129984274 = 1 ∧ iter 257 1169858465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129984274 ↔ P 1169858465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 256, value 2. -/
theorem cell5_meet : iter 256 129984274 = iter 256 1169858465 := by
  decide +kernel
/-- Cell 6 at j = 3526: u = 99 + 3526*128 = 451427, B = 260022034, arrivals 136/220. -/
theorem cell6_arrivals :
    iter 136 260022034 = 1 ∧ iter 220 2340198305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260022034 ↔ P 2340198305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 219, value 2. -/
theorem cell6_meet : iter 219 260022034 = iter 219 2340198305 := by
  decide +kernel
/-- Cell 7 at j = 3526: u = 35 + 3526*256 = 902691, B = 519950098, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 519950098 = 1 ∧ iter 156 4679550881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519950098 ↔ P 4679550881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 59, value 61904. -/
theorem cell7_meet : iter 59 519950098 = iter 59 4679550881 := by
  decide +kernel
/-- Cell 8 at j = 3526: u = 419 + 3526*512 = 1805731, B = 1040101138, arrivals 176/168. -/
theorem cell8_arrivals :
    iter 176 1040101138 = 1 ∧ iter 168 9360910241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040101138 ↔ P 9360910241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 1040101138 = iter 175 9360910241 := by
  decide +kernel
/-- Cell 9 at j = 3526: u = 675 + 3526*1024 = 3611299, B = 2080108306, arrivals 196/196. -/
theorem cell9_arrivals :
    iter 196 2080108306 = 1 ∧ iter 196 18720974753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2080108306 ↔ P 18720974753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 86, value 79427. -/
theorem cell9_meet : iter 86 2080108306 = iter 86 18720974753 := by
  decide +kernel
/-- Cell 10 at j = 3526: u = 163 + 3526*2048 = 7221411, B = 4159532818, arrivals 121/186. -/
theorem cell10_arrivals :
    iter 121 4159532818 = 1 ∧ iter 186 37435795361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4159532818 ↔ P 37435795361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4159532818 ≠ iter k 37435795361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3526: u = 1187 + 3526*4096 = 14443683, B = 8319561490, arrivals 103/179. -/
theorem cell11_arrivals :
    iter 103 8319561490 = 1 ∧ iter 179 74876053409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8319561490 ↔ P 74876053409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 8319561490 = iter 178 74876053409 := by
  decide +kernel
/-- Cell 12 at j = 3526: u = 7331 + 3526*8192 = 28892323, B = 16641978130, arrivals 142/188. -/
theorem cell12_arrivals :
    iter 142 16641978130 = 1 ∧ iter 188 149777803169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16641978130 ↔ P 149777803169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 16641978130 = iter 187 149777803169 := by
  decide +kernel
/-- Cell 13 at j = 3526: u = 3235 + 3526*16384 = 57773219, B = 33277374226, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 33277374226 = 1 ∧ iter 143 299496368033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33277374226 ↔ P 299496368033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 5014190. -/
theorem cell13_meet : iter 65 33277374226 = iter 65 299496368033 := by
  decide +kernel
/-- Cell 14 at j = 3526: u = 11427 + 3526*32768 = 115551395, B = 66557603602, arrivals 182/190. -/
theorem cell14_arrivals :
    iter 182 66557603602 = 1 ∧ iter 190 599018432417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66557603602 ↔ P 599018432417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 66557603602 = iter 189 599018432417 := by
  decide +kernel
/-- Cell 16 at j = 3526: u = 27811 + 3526*131072 = 462187683, B = 266220105490, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 266220105490 = 1 ∧ iter 184 2395980949409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266220105490 ↔ P 2395980949409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 281413460. -/
theorem cell16_meet : iter 40 266220105490 = iter 40 2395980949409 := by
  decide +kernel
/-- Cell 17 at j = 3526: u = 224419 + 3526*262144 = 924544163, B = 532537437970, arrivals 109/193. -/
theorem cell17_arrivals :
    iter 109 532537437970 = 1 ∧ iter 193 4792836941729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532537437970 ↔ P 4792836941729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 532537437970 = iter 192 4792836941729 := by
  decide +kernel
/-- Cell 18 at j = 3526: u = 93347 + 3526*524288 = 1848732835, B = 1064870113042, arrivals 148/270. -/
theorem cell18_arrivals :
    iter 148 1064870113042 = 1 ∧ iter 270 9583831017377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064870113042 ↔ P 9583831017377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 269, value 2. -/
theorem cell18_meet : iter 269 1064870113042 = iter 269 9583831017377 := by
  decide +kernel
/-- Cell 28 at j = 3526: u = 409824419 + 3526*452984832 = 1597634342051, B = 920237381021458, arrivals 237/256. -/
theorem cell28_arrivals :
    iter 237 920237381021458 = 1 ∧ iter 256 8282136429193121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920237381021458 ↔ P 8282136429193121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 920237381021458 ≠ iter k 8282136429193121 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 3526: [3, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32502034 ≠ iter k 292518305 ∧
    iter k 4159532818 ≠ iter k 37435795361 ∧
    iter k 920237381021458 ≠ iter k 8282136429193121 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3526
