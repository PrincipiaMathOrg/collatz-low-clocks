set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4073.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4073, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4073 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4073.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4073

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










/-- Cell 0 at j = 4073: u = 0 + 4073*2 = 8146, B = 4692178, arrivals 89/89. -/
theorem cell0_arrivals :
    iter 89 4692178 = 1 ∧ iter 89 42229601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4692178 ↔ P 42229601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 125408. -/
theorem cell0_meet : iter 29 4692178 = iter 29 42229601 := by
  decide +kernel
/-- Cell 1 at j = 4073: u = 1 + 4073*4 = 16293, B = 9384850, arrivals 90/117. -/
theorem cell1_arrivals :
    iter 90 9384850 = 1 ∧ iter 117 84463649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9384850 ↔ P 84463649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9384850 ≠ iter k 84463649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4073: u = 7 + 4073*8 = 32591, B = 18772498, arrivals 91/213. -/
theorem cell2_arrivals :
    iter 91 18772498 = 1 ∧ iter 213 168952481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18772498 ↔ P 168952481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 18772498 = iter 212 168952481 := by
  decide +kernel
/-- Cell 3 at j = 4073: u = 11 + 4073*16 = 65179, B = 37543186, arrivals 92/130. -/
theorem cell3_arrivals :
    iter 92 37543186 = 1 ∧ iter 130 337888673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37543186 ↔ P 337888673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 2. -/
theorem cell3_meet : iter 129 37543186 = iter 129 337888673 := by
  decide +kernel
/-- Cell 4 at j = 4073: u = 19 + 4073*32 = 130355, B = 75084562, arrivals 215/120. -/
theorem cell4_arrivals :
    iter 215 75084562 = 1 ∧ iter 120 675761057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75084562 ↔ P 675761057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75084562 ≠ iter k 675761057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4073: u = 3 + 4073*64 = 260675, B = 150148882, arrivals 124/235. -/
theorem cell5_arrivals :
    iter 124 150148882 = 1 ∧ iter 235 1351339937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150148882 ↔ P 1351339937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 150148882 ≠ iter k 1351339937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4073: u = 99 + 4073*128 = 521443, B = 300351250, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 300351250 = 1 ∧ iter 141 2703161249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300351250 ↔ P 2703161249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 114168386. -/
theorem cell6_meet : iter 22 300351250 = iter 22 2703161249 := by
  decide +kernel
/-- Cell 7 at j = 4073: u = 35 + 4073*256 = 1042723, B = 600608530, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 600608530 = 1 ∧ iter 126 5405476769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600608530 ↔ P 5405476769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 90193007. -/
theorem cell7_meet : iter 17 600608530 = iter 17 5405476769 := by
  decide +kernel
/-- Cell 8 at j = 4073: u = 419 + 4073*512 = 2085795, B = 1201418002, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 1201418002 = 1 ∧ iter 97 10812762017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1201418002 ↔ P 10812762017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 67656071. -/
theorem cell8_meet : iter 20 1201418002 = iter 20 10812762017 := by
  decide +kernel
/-- Cell 9 at j = 4073: u = 675 + 4073*1024 = 4171427, B = 2402742034, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 2402742034 = 1 ∧ iter 98 21624678305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2402742034 ↔ P 21624678305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 67653425. -/
theorem cell9_meet : iter 21 2402742034 = iter 21 21624678305 := by
  decide +kernel
/-- Cell 10 at j = 4073: u = 163 + 4073*2048 = 8341667, B = 4804800274, arrivals 129/129. -/
theorem cell10_arrivals :
    iter 129 4804800274 = 1 ∧ iter 129 43243202465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4804800274 ↔ P 43243202465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 64, value 160886. -/
theorem cell10_meet : iter 64 4804800274 = iter 64 43243202465 := by
  decide +kernel
/-- Cell 11 at j = 4073: u = 1187 + 4073*4096 = 16684195, B = 9610096402, arrivals 222/222. -/
theorem cell11_arrivals :
    iter 222 9610096402 = 1 ∧ iter 222 86490867617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9610096402 ↔ P 86490867617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 433431506. -/
theorem cell11_meet : iter 33 9610096402 = iter 33 86490867617 := by
  decide +kernel
/-- Cell 12 at j = 4073: u = 7331 + 4073*8192 = 33373347, B = 19223047954, arrivals 147/139. -/
theorem cell12_arrivals :
    iter 147 19223047954 = 1 ∧ iter 139 173007431585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19223047954 ↔ P 173007431585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 146, value 2. -/
theorem cell12_meet : iter 146 19223047954 = iter 146 173007431585 := by
  decide +kernel
/-- Cell 13 at j = 4073: u = 3235 + 4073*16384 = 66735267, B = 38439513874, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 38439513874 = 1 ∧ iter 132 345955624865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38439513874 ↔ P 345955624865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 31, value 85614158. -/
theorem cell13_meet : iter 31 38439513874 = iter 31 345955624865 := by
  decide +kernel
/-- Cell 14 at j = 4073: u = 11427 + 4073*32768 = 133475491, B = 76881882898, arrivals 149/149. -/
theorem cell14_arrivals :
    iter 149 76881882898 = 1 ∧ iter 149 691936946081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76881882898 ↔ P 691936946081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 127, value 173. -/
theorem cell14_meet : iter 127 76881882898 = iter 127 691936946081 := by
  decide +kernel
/-- Cell 16 at j = 4073: u = 27811 + 4073*131072 = 533884067, B = 307517222674, arrivals 119/143. -/
theorem cell16_arrivals :
    iter 119 307517222674 = 1 ∧ iter 143 2767655004065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307517222674 ↔ P 2767655004065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 142, value 2. -/
theorem cell16_meet : iter 142 307517222674 = iter 142 2767655004065 := by
  decide +kernel
/-- Cell 17 at j = 4073: u = 224419 + 4073*262144 = 1067936931, B = 615131672338, arrivals 152/152. -/
theorem cell17_arrivals :
    iter 152 615131672338 = 1 ∧ iter 152 5536185051041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615131672338 ↔ P 5536185051041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 58061. -/
theorem cell17_meet : iter 101 615131672338 = iter 101 5536185051041 := by
  decide +kernel
/-- Cell 18 at j = 4073: u = 93347 + 4073*524288 = 2135518371, B = 1230058581778, arrivals 248/153. -/
theorem cell18_arrivals :
    iter 248 1230058581778 = 1 ∧ iter 153 11070527236001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230058581778 ↔ P 11070527236001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1230058581778 ≠ iter k 11070527236001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4073: u = 409824419 + 4073*452984832 = 1845417045155, B = 1062960218009362, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 1062960218009362 = 1 ∧ iter 196 9566641962084257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062960218009362 ↔ P 9566641962084257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 64, value 35592310784. -/
theorem cell28_meet : iter 64 1062960218009362 = iter 64 9566641962084257 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4073: [1, 4, 5, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9384850 ≠ iter k 84463649 ∧
    iter k 75084562 ≠ iter k 675761057 ∧
    iter k 150148882 ≠ iter k 1351339937 ∧
    iter k 1230058581778 ≠ iter k 11070527236001 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4073
