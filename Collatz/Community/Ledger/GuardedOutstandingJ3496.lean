set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3496.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3496, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3496 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3496.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3496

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










/-- Cell 0 at j = 3496: u = 0 + 3496*2 = 6992, B = 4027474, arrivals 141/68. -/
theorem cell0_arrivals :
    iter 141 4027474 = 1 ∧ iter 68 36247265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4027474 ↔ P 36247265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4027474 ≠ iter k 36247265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3496: u = 1 + 3496*4 = 13985, B = 8055442, arrivals 104/69. -/
theorem cell1_arrivals :
    iter 104 8055442 = 1 ∧ iter 69 72498977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8055442 ↔ P 72498977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8055442 ≠ iter k 72498977 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3496: u = 7 + 3496*8 = 27975, B = 16113682, arrivals 124/97. -/
theorem cell2_arrivals :
    iter 124 16113682 = 1 ∧ iter 97 145023137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16113682 ↔ P 145023137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16113682 ≠ iter k 145023137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3496: u = 11 + 3496*16 = 55947, B = 32225554, arrivals 98/98. -/
theorem cell3_arrivals :
    iter 98 32225554 = 1 ∧ iter 98 290029985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32225554 ↔ P 290029985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 517358. -/
theorem cell3_meet : iter 44 32225554 = iter 44 290029985 := by
  decide +kernel
/-- Cell 4 at j = 3496: u = 19 + 3496*32 = 111891, B = 64449298, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 64449298 = 1 ∧ iter 134 580043681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64449298 ↔ P 580043681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 12629. -/
theorem cell4_meet : iter 109 64449298 = iter 109 580043681 := by
  decide +kernel
/-- Cell 5 at j = 3496: u = 3 + 3496*64 = 223747, B = 128878354, arrivals 73/108. -/
theorem cell5_arrivals :
    iter 73 128878354 = 1 ∧ iter 108 1159905185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128878354 ↔ P 1159905185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 128878354 ≠ iter k 1159905185 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3496: u = 99 + 3496*128 = 447587, B = 257810194, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 257810194 = 1 ∧ iter 109 2320291745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257810194 ↔ P 2320291745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 6890474. -/
theorem cell6_meet : iter 29 257810194 = iter 29 2320291745 := by
  decide +kernel
/-- Cell 7 at j = 3496: u = 35 + 3496*256 = 895011, B = 515526418, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 515526418 = 1 ∧ iter 148 4639737761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515526418 ↔ P 4639737761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51610853. -/
theorem cell7_meet : iter 16 515526418 = iter 16 4639737761 := by
  decide +kernel
/-- Cell 8 at j = 3496: u = 419 + 3496*512 = 1790371, B = 1031253778, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 1031253778 = 1 ∧ iter 149 9281284001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031253778 ↔ P 9281284001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 77431367. -/
theorem cell8_meet : iter 18 1031253778 = iter 18 9281284001 := by
  decide +kernel
/-- Cell 9 at j = 3496: u = 675 + 3496*1024 = 3580579, B = 2062413586, arrivals 215/101. -/
theorem cell9_arrivals :
    iter 215 2062413586 = 1 ∧ iter 101 18561722273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2062413586 ↔ P 18561722273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 214, value 2. -/
theorem cell9_meet : iter 214 2062413586 = iter 214 18561722273 := by
  decide +kernel
/-- Cell 10 at j = 3496: u = 163 + 3496*2048 = 7159971, B = 4124143378, arrivals 113/140. -/
theorem cell10_arrivals :
    iter 113 4124143378 = 1 ∧ iter 140 37117290401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4124143378 ↔ P 37117290401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4124143378 ≠ iter k 37117290401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3496: u = 1187 + 3496*4096 = 14320803, B = 8248782610, arrivals 141/152. -/
theorem cell11_arrivals :
    iter 141 8248782610 = 1 ∧ iter 152 74239043489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8248782610 ↔ P 74239043489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8248782610 ≠ iter k 74239043489 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3496: u = 7331 + 3496*8192 = 28646563, B = 16500420370, arrivals 153/161. -/
theorem cell12_arrivals :
    iter 153 16500420370 = 1 ∧ iter 161 148503783329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16500420370 ↔ P 148503783329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 16500420370 = iter 160 148503783329 := by
  decide +kernel
/-- Cell 13 at j = 3496: u = 3235 + 3496*16384 = 57281699, B = 32994258706, arrivals 246/246. -/
theorem cell13_arrivals :
    iter 246 32994258706 = 1 ∧ iter 246 296948328353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32994258706 ↔ P 296948328353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 80, value 8958863. -/
theorem cell13_meet : iter 80 32994258706 = iter 80 296948328353 := by
  decide +kernel
/-- Cell 14 at j = 3496: u = 11427 + 3496*32768 = 114568355, B = 65991372562, arrivals 136/163. -/
theorem cell14_arrivals :
    iter 136 65991372562 = 1 ∧ iter 163 593922353057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65991372562 ↔ P 593922353057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65991372562 ≠ iter k 593922353057 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3496: u = 27811 + 3496*131072 = 458255523, B = 263955181330, arrivals 146/230. -/
theorem cell16_arrivals :
    iter 146 263955181330 = 1 ∧ iter 230 2375596631969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263955181330 ↔ P 2375596631969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 229, value 2. -/
theorem cell16_meet : iter 229 263955181330 = iter 229 2375596631969 := by
  decide +kernel
/-- Cell 17 at j = 3496: u = 224419 + 3496*262144 = 916679843, B = 528007589650, arrivals 112/131. -/
theorem cell17_arrivals :
    iter 112 528007589650 = 1 ∧ iter 131 4752068306849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528007589650 ↔ P 4752068306849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 528007589650 ≠ iter k 4752068306849 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3496: u = 93347 + 3496*524288 = 1833004195, B = 1055810416402, arrivals 224/148. -/
theorem cell18_arrivals :
    iter 224 1055810416402 = 1 ∧ iter 148 9502293747617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055810416402 ↔ P 9502293747617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1055810416402 = iter 223 9502293747617 := by
  decide +kernel
/-- Cell 28 at j = 3496: u = 409824419 + 3496*452984832 = 1584044797091, B = 912409803124498, arrivals 275/191. -/
theorem cell28_arrivals :
    iter 275 912409803124498 = 1 ∧ iter 191 8211688228120481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912409803124498 ↔ P 8211688228120481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 912409803124498 = iter 274 8211688228120481 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3496: [0, 1, 2, 5, 10, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4027474 ≠ iter k 36247265 ∧
    iter k 8055442 ≠ iter k 72498977 ∧
    iter k 16113682 ≠ iter k 145023137 ∧
    iter k 128878354 ≠ iter k 1159905185 ∧
    iter k 4124143378 ≠ iter k 37117290401 ∧
    iter k 8248782610 ≠ iter k 74239043489 ∧
    iter k 65991372562 ≠ iter k 593922353057 ∧
    iter k 528007589650 ≠ iter k 4752068306849 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3496
