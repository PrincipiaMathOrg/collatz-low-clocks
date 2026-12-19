set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 184.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 184, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 184 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 184.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ184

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










/-- Cell 0 at j = 184: u = 0 + 184*2 = 368, B = 212050, arrivals 113/159. -/
theorem cell0_arrivals :
    iter 113 212050 = 1 ∧ iter 159 1908449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212050 ↔ P 1908449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 158, value 2. -/
theorem cell0_meet : iter 158 212050 = iter 158 1908449 := by
  decide +kernel
/-- Cell 1 at j = 184: u = 1 + 184*4 = 737, B = 424594, arrivals 57/57. -/
theorem cell1_arrivals :
    iter 57 424594 = 1 ∧ iter 57 3821345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424594 ↔ P 3821345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 533. -/
theorem cell1_meet : iter 35 424594 = iter 35 3821345 := by
  decide +kernel
/-- Cell 2 at j = 184: u = 7 + 184*8 = 1479, B = 851986, arrivals 96/88. -/
theorem cell2_arrivals :
    iter 96 851986 = 1 ∧ iter 88 7667873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851986 ↔ P 7667873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 95, value 2. -/
theorem cell2_meet : iter 95 851986 = iter 95 7667873 := by
  decide +kernel
/-- Cell 3 at j = 184: u = 11 + 184*16 = 2955, B = 1702162, arrivals 124/86. -/
theorem cell3_arrivals :
    iter 124 1702162 = 1 ∧ iter 86 15319457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1702162 ↔ P 15319457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 2. -/
theorem cell3_meet : iter 123 1702162 = iter 123 15319457 := by
  decide +kernel
/-- Cell 4 at j = 184: u = 19 + 184*32 = 5907, B = 3402514, arrivals 60/79. -/
theorem cell4_arrivals :
    iter 60 3402514 = 1 ∧ iter 79 30622625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3402514 ↔ P 30622625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3402514 ≠ iter k 30622625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 184: u = 3 + 184*64 = 11779, B = 6784786, arrivals 164/164. -/
theorem cell5_arrivals :
    iter 164 6784786 = 1 ∧ iter 164 61063073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6784786 ↔ P 61063073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 76502. -/
theorem cell5_meet : iter 35 6784786 = iter 35 61063073 := by
  decide +kernel
/-- Cell 6 at j = 184: u = 99 + 184*128 = 23651, B = 13623058, arrivals 127/92. -/
theorem cell6_arrivals :
    iter 127 13623058 = 1 ∧ iter 92 122607521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13623058 ↔ P 122607521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 13623058 ≠ iter k 122607521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 184: u = 35 + 184*256 = 47139, B = 27152146, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 27152146 = 1 ∧ iter 120 244369313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27152146 ↔ P 244369313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2718281. -/
theorem cell7_meet : iter 16 27152146 = iter 16 244369313 := by
  decide +kernel
/-- Cell 8 at j = 184: u = 419 + 184*512 = 94627, B = 54505234, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 54505234 = 1 ∧ iter 167 490547105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54505234 ↔ P 490547105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 4092509. -/
theorem cell8_meet : iter 18 54505234 = iter 18 490547105 := by
  decide +kernel
/-- Cell 9 at j = 184: u = 675 + 184*1024 = 189091, B = 108916498, arrivals 92/122. -/
theorem cell9_arrivals :
    iter 92 108916498 = 1 ∧ iter 122 980248481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108916498 ↔ P 980248481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 121, value 2. -/
theorem cell9_meet : iter 121 108916498 = iter 121 980248481 := by
  decide +kernel
/-- Cell 10 at j = 184: u = 163 + 184*2048 = 376995, B = 217149202, arrivals 169/215. -/
theorem cell10_arrivals :
    iter 169 217149202 = 1 ∧ iter 215 1954342817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217149202 ↔ P 1954342817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 214, value 2. -/
theorem cell10_meet : iter 214 217149202 = iter 214 1954342817 := by
  decide +kernel
/-- Cell 11 at j = 184: u = 1187 + 184*4096 = 754851, B = 434794258, arrivals 208/208. -/
theorem cell11_arrivals :
    iter 208 434794258 = 1 ∧ iter 208 3913148321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434794258 ↔ P 3913148321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 64, value 43679. -/
theorem cell11_meet : iter 64 434794258 = iter 64 3913148321 := by
  decide +kernel
/-- Cell 12 at j = 184: u = 7331 + 184*8192 = 1514659, B = 872443666, arrivals 125/152. -/
theorem cell12_arrivals :
    iter 125 872443666 = 1 ∧ iter 152 7851992993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872443666 ↔ P 7851992993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 872443666 ≠ iter k 7851992993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 184: u = 3235 + 184*16384 = 3017891, B = 1738305298, arrivals 180/172. -/
theorem cell13_arrivals :
    iter 180 1738305298 = 1 ∧ iter 172 15644747681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1738305298 ↔ P 15644747681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 1738305298 = iter 179 15644747681 := by
  decide +kernel
/-- Cell 14 at j = 184: u = 11427 + 184*32768 = 6040739, B = 3479465746, arrivals 146/173. -/
theorem cell14_arrivals :
    iter 146 3479465746 = 1 ∧ iter 173 31315191713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3479465746 ↔ P 31315191713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3479465746 ≠ iter k 31315191713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 184: u = 27811 + 184*131072 = 24145059, B = 13907554066, arrivals 102/102. -/
theorem cell16_arrivals :
    iter 102 13907554066 = 1 ∧ iter 102 125167986593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13907554066 ↔ P 125167986593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 387632. -/
theorem cell16_meet : iter 50 13907554066 = iter 50 125167986593 := by
  decide +kernel
/-- Cell 17 at j = 184: u = 224419 + 184*262144 = 48458915, B = 27912335122, arrivals 222/138. -/
theorem cell17_arrivals :
    iter 222 27912335122 = 1 ∧ iter 138 251211016097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27912335122 ↔ P 251211016097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 27912335122 = iter 221 251211016097 := by
  decide +kernel
/-- Cell 18 at j = 184: u = 93347 + 184*524288 = 96562339, B = 55619907346, arrivals 158/123. -/
theorem cell18_arrivals :
    iter 158 55619907346 = 1 ∧ iter 123 500579166113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55619907346 ↔ P 500579166113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 55619907346 ≠ iter k 500579166113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 184: u = 409824419 + 184*452984832 = 83759033507, B = 48245203300114, arrivals 228/242. -/
theorem cell28_arrivals :
    iter 228 48245203300114 = 1 ∧ iter 242 434206829701025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48245203300114 ↔ P 434206829701025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 48245203300114 = iter 241 434206829701025 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 184: [4, 6, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3402514 ≠ iter k 30622625 ∧
    iter k 13623058 ≠ iter k 122607521 ∧
    iter k 872443666 ≠ iter k 7851992993 ∧
    iter k 3479465746 ≠ iter k 31315191713 ∧
    iter k 55619907346 ≠ iter k 500579166113 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ184
