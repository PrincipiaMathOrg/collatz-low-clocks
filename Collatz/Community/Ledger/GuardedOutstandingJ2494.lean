set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2494.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2494, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2494 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2494.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2494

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










/-- Cell 0 at j = 2494: u = 0 + 2494*2 = 4988, B = 2873170, arrivals 85/85. -/
theorem cell0_arrivals :
    iter 85 2873170 = 1 ∧ iter 85 25858529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2873170 ↔ P 25858529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 27335. -/
theorem cell0_meet : iter 40 2873170 = iter 40 25858529 := by
  decide +kernel
/-- Cell 1 at j = 2494: u = 1 + 2494*4 = 9977, B = 5746834, arrivals 140/113. -/
theorem cell1_arrivals :
    iter 140 5746834 = 1 ∧ iter 113 51721505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5746834 ↔ P 51721505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5746834 ≠ iter k 51721505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2494: u = 7 + 2494*8 = 19959, B = 11496466, arrivals 114/136. -/
theorem cell2_arrivals :
    iter 114 11496466 = 1 ∧ iter 136 103468193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11496466 ↔ P 103468193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 11496466 = iter 135 103468193 := by
  decide +kernel
/-- Cell 3 at j = 2494: u = 11 + 2494*16 = 39915, B = 22991122, arrivals 161/161. -/
theorem cell3_arrivals :
    iter 161 22991122 = 1 ∧ iter 161 206920097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22991122 ↔ P 206920097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 345647. -/
theorem cell3_meet : iter 33 22991122 = iter 33 206920097 := by
  decide +kernel
/-- Cell 4 at j = 2494: u = 19 + 2494*32 = 79827, B = 45980434, arrivals 89/143. -/
theorem cell4_arrivals :
    iter 89 45980434 = 1 ∧ iter 143 413823905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45980434 ↔ P 413823905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 45980434 = iter 142 413823905 := by
  decide +kernel
/-- Cell 5 at j = 2494: u = 3 + 2494*64 = 159619, B = 91940626, arrivals 90/90. -/
theorem cell5_arrivals :
    iter 90 91940626 = 1 ∧ iter 90 827465633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91940626 ↔ P 827465633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 77, value 92. -/
theorem cell5_meet : iter 77 91940626 = iter 77 827465633 := by
  decide +kernel
/-- Cell 6 at j = 2494: u = 99 + 2494*128 = 319331, B = 183934738, arrivals 118/210. -/
theorem cell6_arrivals :
    iter 118 183934738 = 1 ∧ iter 210 1655412641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183934738 ↔ P 1655412641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 209, value 2. -/
theorem cell6_meet : iter 209 183934738 = iter 209 1655412641 := by
  decide +kernel
/-- Cell 7 at j = 2494: u = 35 + 2494*256 = 638499, B = 367775506, arrivals 173/62. -/
theorem cell7_arrivals :
    iter 173 367775506 = 1 ∧ iter 62 3309979553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367775506 ↔ P 3309979553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 367775506 ≠ iter k 3309979553 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2494: u = 419 + 2494*512 = 1277347, B = 735751954, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 735751954 = 1 ∧ iter 142 6621767585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735751954 ↔ P 6621767585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 82865558. -/
theorem cell8_meet : iter 19 735751954 = iter 19 6621767585 := by
  decide +kernel
/-- Cell 9 at j = 2494: u = 675 + 2494*1024 = 2554531, B = 1471409938, arrivals 167/167. -/
theorem cell9_arrivals :
    iter 167 1471409938 = 1 ∧ iter 167 13242689441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1471409938 ↔ P 13242689441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 388847. -/
theorem cell9_meet : iter 42 1471409938 = iter 42 13242689441 := by
  decide +kernel
/-- Cell 10 at j = 2494: u = 163 + 2494*2048 = 5107875, B = 2942136082, arrivals 160/130. -/
theorem cell10_arrivals :
    iter 160 2942136082 = 1 ∧ iter 130 26479224737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2942136082 ↔ P 26479224737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 2942136082 = iter 159 26479224737 := by
  decide +kernel
/-- Cell 11 at j = 2494: u = 1187 + 2494*4096 = 10216611, B = 5884768018, arrivals 169/131. -/
theorem cell11_arrivals :
    iter 169 5884768018 = 1 ∧ iter 131 52962912161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5884768018 ↔ P 52962912161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 5884768018 = iter 168 52962912161 := by
  decide +kernel
/-- Cell 12 at j = 2494: u = 7331 + 2494*8192 = 20438179, B = 11772391186, arrivals 146/132. -/
theorem cell12_arrivals :
    iter 146 11772391186 = 1 ∧ iter 132 105951520673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11772391186 ↔ P 105951520673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 2. -/
theorem cell12_meet : iter 145 11772391186 = iter 145 105951520673 := by
  decide +kernel
/-- Cell 13 at j = 2494: u = 3235 + 2494*16384 = 40864931, B = 23538200338, arrivals 179/125. -/
theorem cell13_arrivals :
    iter 179 23538200338 = 1 ∧ iter 125 211843803041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23538200338 ↔ P 211843803041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 23538200338 = iter 178 211843803041 := by
  decide +kernel
/-- Cell 14 at j = 2494: u = 11427 + 2494*32768 = 81734819, B = 47079255826, arrivals 126/126. -/
theorem cell14_arrivals :
    iter 126 47079255826 = 1 ∧ iter 126 423713302433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47079255826 ↔ P 423713302433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 104, value 1667. -/
theorem cell14_meet : iter 104 47079255826 = iter 104 423713302433 := by
  decide +kernel
/-- Cell 16 at j = 2494: u = 27811 + 2494*131072 = 326921379, B = 188306714386, arrivals 150/147. -/
theorem cell16_arrivals :
    iter 150 188306714386 = 1 ∧ iter 147 1694760429473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188306714386 ↔ P 1694760429473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 188306714386 ≠ iter k 1694760429473 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2494: u = 224419 + 2494*262144 = 654011555, B = 376710655762, arrivals 151/232. -/
theorem cell17_arrivals :
    iter 151 376710655762 = 1 ∧ iter 232 3390395901857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376710655762 ↔ P 3390395901857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 376710655762 ≠ iter k 3390395901857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2494: u = 93347 + 2494*524288 = 1307667619, B = 753216548626, arrivals 252/130. -/
theorem cell18_arrivals :
    iter 252 753216548626 = 1 ∧ iter 130 6778948937633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753216548626 ↔ P 6778948937633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 251, value 2. -/
theorem cell18_meet : iter 251 753216548626 = iter 251 6778948937633 := by
  decide +kernel
/-- Cell 28 at j = 2494: u = 409824419 + 2494*452984832 = 1130153995427, B = 650968701366034, arrivals 227/189. -/
theorem cell28_arrivals :
    iter 227 650968701366034 = 1 ∧ iter 189 5858718312294305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650968701366034 ↔ P 5858718312294305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 226, value 2. -/
theorem cell28_meet : iter 226 650968701366034 = iter 226 5858718312294305 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2494: [1, 7, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5746834 ≠ iter k 51721505 ∧
    iter k 367775506 ≠ iter k 3309979553 ∧
    iter k 188306714386 ≠ iter k 1694760429473 ∧
    iter k 376710655762 ≠ iter k 3390395901857 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2494
