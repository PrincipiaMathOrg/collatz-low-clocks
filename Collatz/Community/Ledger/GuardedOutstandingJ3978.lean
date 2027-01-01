set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3978.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3978, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3978 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3978.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3978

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










/-- Cell 0 at j = 3978: u = 0 + 3978*2 = 7956, B = 4582738, arrivals 89/130. -/
theorem cell0_arrivals :
    iter 89 4582738 = 1 ∧ iter 130 41244641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4582738 ↔ P 41244641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4582738 ≠ iter k 41244641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3978: u = 1 + 3978*4 = 15913, B = 9165970, arrivals 109/109. -/
theorem cell1_arrivals :
    iter 109 9165970 = 1 ∧ iter 109 82493729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9165970 ↔ P 82493729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 62, value 33149. -/
theorem cell1_meet : iter 62 9165970 = iter 62 82493729 := by
  decide +kernel
/-- Cell 2 at j = 3978: u = 7 + 3978*8 = 31831, B = 18334738, arrivals 91/140. -/
theorem cell2_arrivals :
    iter 91 18334738 = 1 ∧ iter 140 165012641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18334738 ↔ P 165012641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18334738 ≠ iter k 165012641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3978: u = 11 + 3978*16 = 63659, B = 36667666, arrivals 141/141. -/
theorem cell3_arrivals :
    iter 141 36667666 = 1 ∧ iter 141 330008993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36667666 ↔ P 330008993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 68, value 18650. -/
theorem cell3_meet : iter 68 36667666 = iter 68 330008993 := by
  decide +kernel
/-- Cell 4 at j = 3978: u = 19 + 3978*32 = 127315, B = 73333522, arrivals 77/112. -/
theorem cell4_arrivals :
    iter 77 73333522 = 1 ∧ iter 112 660001697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73333522 ↔ P 660001697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73333522 ≠ iter k 660001697 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3978: u = 3 + 3978*64 = 254595, B = 146646802, arrivals 124/113. -/
theorem cell5_arrivals :
    iter 124 146646802 = 1 ∧ iter 113 1319821217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146646802 ↔ P 1319821217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 146646802 ≠ iter k 1319821217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3978: u = 99 + 3978*128 = 509283, B = 293347090, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 293347090 = 1 ∧ iter 152 2640123809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293347090 ↔ P 2640123809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 68, value 5528. -/
theorem cell6_meet : iter 68 293347090 = iter 68 2640123809 := by
  decide +kernel
/-- Cell 7 at j = 3978: u = 35 + 3978*256 = 1018403, B = 586600210, arrivals 115/126. -/
theorem cell7_arrivals :
    iter 115 586600210 = 1 ∧ iter 126 5279401889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586600210 ↔ P 5279401889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 586600210 ≠ iter k 5279401889 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3978: u = 419 + 3978*512 = 2037155, B = 1173401362, arrivals 135/154. -/
theorem cell8_arrivals :
    iter 135 1173401362 = 1 ∧ iter 154 10560612257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1173401362 ↔ P 10560612257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1173401362 ≠ iter k 10560612257 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3978: u = 675 + 3978*1024 = 4074147, B = 2346708754, arrivals 174/174. -/
theorem cell9_arrivals :
    iter 174 2346708754 = 1 ∧ iter 174 21120378785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2346708754 ↔ P 21120378785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 60, value 3771722. -/
theorem cell9_meet : iter 60 2346708754 = iter 60 21120378785 := by
  decide +kernel
/-- Cell 10 at j = 3978: u = 163 + 3978*2048 = 8147107, B = 4692733714, arrivals 240/140. -/
theorem cell10_arrivals :
    iter 240 4692733714 = 1 ∧ iter 140 42234603425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4692733714 ↔ P 42234603425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 239, value 2. -/
theorem cell10_meet : iter 239 4692733714 = iter 239 42234603425 := by
  decide +kernel
/-- Cell 11 at j = 3978: u = 1187 + 3978*4096 = 16295075, B = 9385963282, arrivals 157/119. -/
theorem cell11_arrivals :
    iter 157 9385963282 = 1 ∧ iter 119 84473669537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9385963282 ↔ P 84473669537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 9385963282 = iter 156 84473669537 := by
  decide +kernel
/-- Cell 12 at j = 3978: u = 7331 + 3978*8192 = 32595107, B = 18774781714, arrivals 139/196. -/
theorem cell12_arrivals :
    iter 139 18774781714 = 1 ∧ iter 196 168973035425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18774781714 ↔ P 168973035425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18774781714 ≠ iter k 168973035425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3978: u = 3235 + 3978*16384 = 65178787, B = 37542981394, arrivals 102/121. -/
theorem cell13_arrivals :
    iter 102 37542981394 = 1 ∧ iter 121 337886832545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37542981394 ↔ P 337886832545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37542981394 ≠ iter k 337886832545 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3978: u = 11427 + 3978*32768 = 130362531, B = 75088817938, arrivals 217/198. -/
theorem cell14_arrivals :
    iter 217 75088817938 = 1 ∧ iter 198 675799361441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75088817938 ↔ P 675799361441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75088817938 ≠ iter k 675799361441 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3978: u = 27811 + 3978*131072 = 521432227, B = 300344962834, arrivals 162/181. -/
theorem cell16_arrivals :
    iter 162 300344962834 = 1 ∧ iter 181 2703104665505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300344962834 ↔ P 2703104665505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 300344962834 ≠ iter k 2703104665505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3978: u = 224419 + 3978*262144 = 1043033251, B = 600787152658, arrivals 106/174. -/
theorem cell17_arrivals :
    iter 106 600787152658 = 1 ∧ iter 174 5407084373921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600787152658 ↔ P 5407084373921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 600787152658 = iter 173 5407084373921 := by
  decide +kernel
/-- Cell 18 at j = 3978: u = 93347 + 3978*524288 = 2085711011, B = 1201369542418, arrivals 148/183. -/
theorem cell18_arrivals :
    iter 148 1201369542418 = 1 ∧ iter 183 10812325881761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1201369542418 ↔ P 10812325881761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1201369542418 ≠ iter k 10812325881761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3978: u = 409824419 + 3978*452984832 = 1802383486115, B = 1038172888002322, arrivals 215/207. -/
theorem cell28_arrivals :
    iter 215 1038172888002322 = 1 ∧ iter 207 9343555992020897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038172888002322 ↔ P 9343555992020897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 1038172888002322 = iter 214 9343555992020897 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3978: [0, 2, 4, 5, 7, 8, 12, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4582738 ≠ iter k 41244641 ∧
    iter k 18334738 ≠ iter k 165012641 ∧
    iter k 73333522 ≠ iter k 660001697 ∧
    iter k 146646802 ≠ iter k 1319821217 ∧
    iter k 586600210 ≠ iter k 5279401889 ∧
    iter k 1173401362 ≠ iter k 10560612257 ∧
    iter k 18774781714 ≠ iter k 168973035425 ∧
    iter k 37542981394 ≠ iter k 337886832545 ∧
    iter k 75088817938 ≠ iter k 675799361441 ∧
    iter k 300344962834 ≠ iter k 2703104665505 ∧
    iter k 1201369542418 ≠ iter k 10812325881761 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3978
