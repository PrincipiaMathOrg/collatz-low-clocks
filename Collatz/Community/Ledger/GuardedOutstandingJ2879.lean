set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2879.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2879, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2879 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2879.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2879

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










/-- Cell 0 at j = 2879: u = 0 + 2879*2 = 5758, B = 3316690, arrivals 128/79. -/
theorem cell0_arrivals :
    iter 128 3316690 = 1 ∧ iter 79 29850209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3316690 ↔ P 29850209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3316690 ≠ iter k 29850209 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2879: u = 1 + 2879*4 = 11517, B = 6633874, arrivals 110/80. -/
theorem cell1_arrivals :
    iter 110 6633874 = 1 ∧ iter 80 59704865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6633874 ↔ P 59704865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6633874 = iter 109 59704865 := by
  decide +kernel
/-- Cell 2 at j = 2879: u = 7 + 2879*8 = 23039, B = 13270546, arrivals 184/184. -/
theorem cell2_arrivals :
    iter 184 13270546 = 1 ∧ iter 184 119434913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13270546 ↔ P 119434913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 88, value 3422. -/
theorem cell2_meet : iter 88 13270546 = iter 88 119434913 := by
  decide +kernel
/-- Cell 3 at j = 2879: u = 11 + 2879*16 = 46075, B = 26539282, arrivals 112/204. -/
theorem cell3_arrivals :
    iter 112 26539282 = 1 ∧ iter 204 238853537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26539282 ↔ P 238853537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 203, value 2. -/
theorem cell3_meet : iter 203 26539282 = iter 203 238853537 := by
  decide +kernel
/-- Cell 4 at j = 2879: u = 19 + 2879*32 = 92147, B = 53076754, arrivals 83/102. -/
theorem cell4_arrivals :
    iter 83 53076754 = 1 ∧ iter 102 477690785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53076754 ↔ P 477690785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53076754 ≠ iter k 477690785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2879: u = 3 + 2879*64 = 184259, B = 106133266, arrivals 244/206. -/
theorem cell5_arrivals :
    iter 244 106133266 = 1 ∧ iter 206 955199393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106133266 ↔ P 955199393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 243, value 2. -/
theorem cell5_meet : iter 243 106133266 = iter 243 955199393 := by
  decide +kernel
/-- Cell 6 at j = 2879: u = 99 + 2879*128 = 368611, B = 212320018, arrivals 131/188. -/
theorem cell6_arrivals :
    iter 131 212320018 = 1 ∧ iter 188 1910880161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212320018 ↔ P 1910880161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 212320018 ≠ iter k 1910880161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2879: u = 35 + 2879*256 = 737059, B = 424546066, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 424546066 = 1 ∧ iter 105 3820914593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424546066 ↔ P 3820914593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 95630726. -/
theorem cell7_meet : iter 18 424546066 = iter 18 3820914593 := by
  decide +kernel
/-- Cell 8 at j = 2879: u = 419 + 2879*512 = 1474467, B = 849293074, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 849293074 = 1 ∧ iter 185 7643637665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849293074 ↔ P 7643637665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 110, value 83207. -/
theorem cell8_meet : iter 110 849293074 = iter 110 7643637665 := by
  decide +kernel
/-- Cell 9 at j = 2879: u = 675 + 2879*1024 = 2948771, B = 1698492178, arrivals 107/210. -/
theorem cell9_arrivals :
    iter 107 1698492178 = 1 ∧ iter 210 15286429601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1698492178 ↔ P 15286429601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1698492178 ≠ iter k 15286429601 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2879: u = 163 + 2879*2048 = 5896355, B = 3396300562, arrivals 138/138. -/
theorem cell10_arrivals :
    iter 138 3396300562 = 1 ∧ iter 138 30566705057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3396300562 ↔ P 30566705057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 37, value 9573680. -/
theorem cell10_meet : iter 37 3396300562 = iter 37 30566705057 := by
  decide +kernel
/-- Cell 11 at j = 2879: u = 1187 + 2879*4096 = 11793571, B = 6793096978, arrivals 90/128. -/
theorem cell11_arrivals :
    iter 90 6793096978 = 1 ∧ iter 128 61137872801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6793096978 ↔ P 61137872801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 2. -/
theorem cell11_meet : iter 127 6793096978 = iter 127 61137872801 := by
  decide +kernel
/-- Cell 12 at j = 2879: u = 7331 + 2879*8192 = 23592099, B = 13589049106, arrivals 194/194. -/
theorem cell12_arrivals :
    iter 194 13589049106 = 1 ∧ iter 194 122301441953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13589049106 ↔ P 122301441953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 91, value 16220. -/
theorem cell12_meet : iter 91 13589049106 = iter 91 122301441953 := by
  decide +kernel
/-- Cell 13 at j = 2879: u = 3235 + 2879*16384 = 47172771, B = 27171516178, arrivals 138/138. -/
theorem cell13_arrivals :
    iter 138 27171516178 = 1 ∧ iter 138 244543645601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27171516178 ↔ P 244543645601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 103516724. -/
theorem cell13_meet : iter 54 27171516178 = iter 54 244543645601 := by
  decide +kernel
/-- Cell 14 at j = 2879: u = 11427 + 2879*32768 = 94350499, B = 54345887506, arrivals 150/253. -/
theorem cell14_arrivals :
    iter 150 54345887506 = 1 ∧ iter 253 489112987553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54345887506 ↔ P 489112987553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54345887506 ≠ iter k 489112987553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2879: u = 27811 + 2879*131072 = 377384099, B = 217373241106, arrivals 198/114. -/
theorem cell16_arrivals :
    iter 198 217373241106 = 1 ∧ iter 114 1956359169953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217373241106 ↔ P 1956359169953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 217373241106 = iter 197 1956359169953 := by
  decide +kernel
/-- Cell 17 at j = 2879: u = 224419 + 2879*262144 = 754936995, B = 434843709202, arrivals 126/142. -/
theorem cell17_arrivals :
    iter 126 434843709202 = 1 ∧ iter 142 3913593382817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434843709202 ↔ P 3913593382817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 2. -/
theorem cell17_meet : iter 141 434843709202 = iter 141 3913593382817 := by
  decide +kernel
/-- Cell 18 at j = 2879: u = 93347 + 2879*524288 = 1509518499, B = 869482655506, arrivals 257/219. -/
theorem cell18_arrivals :
    iter 257 869482655506 = 1 ∧ iter 219 7825343899553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869482655506 ↔ P 7825343899553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 256, value 2. -/
theorem cell18_meet : iter 256 869482655506 = iter 256 7825343899553 := by
  decide +kernel
/-- Cell 28 at j = 2879: u = 409824419 + 2879*452984832 = 1304553155747, B = 751422617710354, arrivals 224/232. -/
theorem cell28_arrivals :
    iter 224 751422617710354 = 1 ∧ iter 232 6762803559393185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751422617710354 ↔ P 6762803559393185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 751422617710354 = iter 231 6762803559393185 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2879: [0, 4, 6, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3316690 ≠ iter k 29850209 ∧
    iter k 53076754 ≠ iter k 477690785 ∧
    iter k 212320018 ≠ iter k 1910880161 ∧
    iter k 1698492178 ≠ iter k 15286429601 ∧
    iter k 54345887506 ≠ iter k 489112987553 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2879
