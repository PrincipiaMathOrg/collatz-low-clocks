set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1023.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1023, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1023 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1023.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1023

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










/-- Cell 0 at j = 1023: u = 0 + 1023*2 = 2046, B = 1178578, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 1178578 = 1 ∧ iter 87 10607201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1178578 ↔ P 10607201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 25229. -/
theorem cell0_meet : iter 42 1178578 = iter 42 10607201 := by
  decide +kernel
/-- Cell 1 at j = 1023: u = 1 + 1023*4 = 4093, B = 2357650, arrivals 99/191. -/
theorem cell1_arrivals :
    iter 99 2357650 = 1 ∧ iter 191 21218849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2357650 ↔ P 21218849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 190, value 2. -/
theorem cell1_meet : iter 190 2357650 = iter 190 21218849 := by
  decide +kernel
/-- Cell 2 at j = 1023: u = 7 + 1023*8 = 8191, B = 4718098, arrivals 127/89. -/
theorem cell2_arrivals :
    iter 127 4718098 = 1 ∧ iter 89 42462881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4718098 ↔ P 42462881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 4718098 = iter 126 42462881 := by
  decide +kernel
/-- Cell 3 at j = 1023: u = 11 + 1023*16 = 16379, B = 9434386, arrivals 90/109. -/
theorem cell3_arrivals :
    iter 90 9434386 = 1 ∧ iter 109 84909473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9434386 ↔ P 84909473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9434386 ≠ iter k 84909473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1023: u = 19 + 1023*32 = 32755, B = 18866962, arrivals 56/175. -/
theorem cell4_arrivals :
    iter 56 18866962 = 1 ∧ iter 175 169802657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18866962 ↔ P 169802657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18866962 ≠ iter k 169802657 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1023: u = 3 + 1023*64 = 65475, B = 37713682, arrivals 111/92. -/
theorem cell5_arrivals :
    iter 111 37713682 = 1 ∧ iter 92 339423137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37713682 ↔ P 339423137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 37713682 ≠ iter k 339423137 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1023: u = 99 + 1023*128 = 131043, B = 75480850, arrivals 120/58. -/
theorem cell6_arrivals :
    iter 120 75480850 = 1 ∧ iter 58 679327649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75480850 ↔ P 679327649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 119, value 2. -/
theorem cell6_meet : iter 119 75480850 = iter 119 679327649 := by
  decide +kernel
/-- Cell 7 at j = 1023: u = 35 + 1023*256 = 261923, B = 150867730, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 150867730 = 1 ∧ iter 178 1357809569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150867730 ↔ P 1357809569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 33983570. -/
theorem cell7_meet : iter 18 150867730 = iter 18 1357809569 := by
  decide +kernel
/-- Cell 8 at j = 1023: u = 419 + 1023*512 = 524195, B = 301936402, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 301936402 = 1 ∧ iter 133 2717427617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301936402 ↔ P 2717427617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 3586592. -/
theorem cell8_meet : iter 27 301936402 = iter 27 2717427617 := by
  decide +kernel
/-- Cell 9 at j = 1023: u = 675 + 1023*1024 = 1048227, B = 603778834, arrivals 180/115. -/
theorem cell9_arrivals :
    iter 180 603778834 = 1 ∧ iter 115 5434009505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603778834 ↔ P 5434009505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 603778834 ≠ iter k 5434009505 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1023: u = 163 + 1023*2048 = 2095267, B = 1206873874, arrivals 97/181. -/
theorem cell10_arrivals :
    iter 97 1206873874 = 1 ∧ iter 181 10861864865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1206873874 ↔ P 10861864865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 1206873874 = iter 180 10861864865 := by
  decide +kernel
/-- Cell 11 at j = 1023: u = 1187 + 1023*4096 = 4191395, B = 2414243602, arrivals 109/177. -/
theorem cell11_arrivals :
    iter 109 2414243602 = 1 ∧ iter 177 21728192417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2414243602 ↔ P 21728192417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 2414243602 = iter 176 21728192417 := by
  decide +kernel
/-- Cell 12 at j = 1023: u = 7331 + 1023*8192 = 8387747, B = 4831342354, arrivals 99/156. -/
theorem cell12_arrivals :
    iter 99 4831342354 = 1 ∧ iter 156 43482081185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4831342354 ↔ P 43482081185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4831342354 ≠ iter k 43482081185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1023: u = 3235 + 1023*16384 = 16764067, B = 9656102674, arrivals 157/165. -/
theorem cell13_arrivals :
    iter 157 9656102674 = 1 ∧ iter 165 86904924065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9656102674 ↔ P 86904924065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 9656102674 = iter 164 86904924065 := by
  decide +kernel
/-- Cell 14 at j = 1023: u = 11427 + 1023*32768 = 33533091, B = 19315060498, arrivals 158/261. -/
theorem cell14_arrivals :
    iter 158 19315060498 = 1 ∧ iter 261 173835544481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19315060498 ↔ P 173835544481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19315060498 ≠ iter k 173835544481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1023: u = 27811 + 1023*131072 = 134114467, B = 77249933074, arrivals 122/160. -/
theorem cell16_arrivals :
    iter 122 77249933074 = 1 ∧ iter 160 695249397665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77249933074 ↔ P 695249397665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 159, value 2. -/
theorem cell16_meet : iter 159 77249933074 = iter 159 695249397665 := by
  decide +kernel
/-- Cell 17 at j = 1023: u = 224419 + 1023*262144 = 268397731, B = 154597093138, arrivals 253/131. -/
theorem cell17_arrivals :
    iter 253 154597093138 = 1 ∧ iter 131 1391373838241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154597093138 ↔ P 1391373838241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 252, value 2. -/
theorem cell17_meet : iter 252 154597093138 = iter 252 1391373838241 := by
  decide +kernel
/-- Cell 18 at j = 1023: u = 93347 + 1023*524288 = 536439971, B = 308989423378, arrivals 208/135. -/
theorem cell18_arrivals :
    iter 208 308989423378 = 1 ∧ iter 135 2780904810401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308989423378 ↔ P 2780904810401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 308989423378 ≠ iter k 2780904810401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1023: u = 409824419 + 1023*452984832 = 463813307555, B = 267156465151762, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 267156465151762 = 1 ∧ iter 167 2404408186365857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267156465151762 ↔ P 2404408186365857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 121, value 473336. -/
theorem cell28_meet : iter 121 267156465151762 = iter 121 2404408186365857 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1023: [3, 4, 5, 9, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9434386 ≠ iter k 84909473 ∧
    iter k 18866962 ≠ iter k 169802657 ∧
    iter k 37713682 ≠ iter k 339423137 ∧
    iter k 603778834 ≠ iter k 5434009505 ∧
    iter k 4831342354 ≠ iter k 43482081185 ∧
    iter k 19315060498 ≠ iter k 173835544481 ∧
    iter k 308989423378 ≠ iter k 2780904810401 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1023
