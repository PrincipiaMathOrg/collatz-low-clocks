set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 500.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 500, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 500 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 500.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ500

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










/-- Cell 0 at j = 500: u = 0 + 500*2 = 1000, B = 576082, arrivals 116/119. -/
theorem cell0_arrivals :
    iter 116 576082 = 1 ∧ iter 119 5184737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576082 ↔ P 5184737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 576082 ≠ iter k 5184737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 500: u = 1 + 500*4 = 2001, B = 1152658, arrivals 125/98. -/
theorem cell1_arrivals :
    iter 125 1152658 = 1 ∧ iter 98 10373921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152658 ↔ P 10373921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1152658 ≠ iter k 10373921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 500: u = 7 + 500*8 = 4007, B = 2308114, arrivals 53/118. -/
theorem cell2_arrivals :
    iter 53 2308114 = 1 ∧ iter 118 20773025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2308114 ↔ P 20773025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2308114 ≠ iter k 20773025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 500: u = 11 + 500*16 = 8011, B = 4614418, arrivals 211/157. -/
theorem cell3_arrivals :
    iter 211 4614418 = 1 ∧ iter 157 41529761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4614418 ↔ P 41529761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 210, value 2. -/
theorem cell3_meet : iter 210 4614418 = iter 210 41529761 := by
  decide +kernel
/-- Cell 4 at j = 500: u = 19 + 500*32 = 16019, B = 9227026, arrivals 82/123. -/
theorem cell4_arrivals :
    iter 82 9227026 = 1 ∧ iter 123 83043233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9227026 ↔ P 83043233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9227026 ≠ iter k 83043233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 500: u = 3 + 500*64 = 32003, B = 18433810, arrivals 148/148. -/
theorem cell5_arrivals :
    iter 148 18433810 = 1 ∧ iter 148 165904289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18433810 ↔ P 165904289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 61, value 14816. -/
theorem cell5_meet : iter 61 18433810 = iter 61 165904289 := by
  decide +kernel
/-- Cell 6 at j = 500: u = 99 + 500*128 = 64099, B = 36921106, arrivals 73/84. -/
theorem cell6_arrivals :
    iter 73 36921106 = 1 ∧ iter 84 332289953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36921106 ↔ P 332289953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 36921106 ≠ iter k 332289953 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 500: u = 35 + 500*256 = 128035, B = 73748242, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 73748242 = 1 ∧ iter 131 663734177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73748242 ↔ P 663734177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7383152. -/
theorem cell7_meet : iter 16 73748242 = iter 16 663734177 := by
  decide +kernel
/-- Cell 8 at j = 500: u = 419 + 500*512 = 256419, B = 147697426, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 147697426 = 1 ∧ iter 127 1329276833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147697426 ↔ P 1329276833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 47, value 296399. -/
theorem cell8_meet : iter 47 147697426 = iter 47 1329276833 := by
  decide +kernel
/-- Cell 9 at j = 500: u = 675 + 500*1024 = 512675, B = 295300882, arrivals 152/128. -/
theorem cell9_arrivals :
    iter 152 295300882 = 1 ∧ iter 128 2657707937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295300882 ↔ P 2657707937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 151, value 2. -/
theorem cell9_meet : iter 151 295300882 = iter 151 2657707937 := by
  decide +kernel
/-- Cell 10 at j = 500: u = 163 + 500*2048 = 1024163, B = 589917970, arrivals 153/129. -/
theorem cell10_arrivals :
    iter 153 589917970 = 1 ∧ iter 129 5309261729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589917970 ↔ P 5309261729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 152, value 2. -/
theorem cell10_meet : iter 152 589917970 = iter 152 5309261729 := by
  decide +kernel
/-- Cell 11 at j = 500: u = 1187 + 500*4096 = 2049187, B = 1180331794, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 1180331794 = 1 ∧ iter 127 10622986145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180331794 ↔ P 10622986145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 12462869. -/
theorem cell11_meet : iter 24 1180331794 = iter 24 10622986145 := by
  decide +kernel
/-- Cell 12 at j = 500: u = 7331 + 500*8192 = 4103331, B = 2363518738, arrivals 128/147. -/
theorem cell12_arrivals :
    iter 128 2363518738 = 1 ∧ iter 147 21271668641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2363518738 ↔ P 21271668641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2363518738 ≠ iter k 21271668641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 500: u = 3235 + 500*16384 = 8195235, B = 4720455442, arrivals 132/267. -/
theorem cell13_arrivals :
    iter 132 4720455442 = 1 ∧ iter 267 42484098977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4720455442 ↔ P 42484098977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4720455442 ≠ iter k 42484098977 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 500: u = 11427 + 500*32768 = 16395427, B = 9443766034, arrivals 176/222. -/
theorem cell14_arrivals :
    iter 176 9443766034 = 1 ∧ iter 222 84993894305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9443766034 ↔ P 84993894305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 221, value 2. -/
theorem cell14_meet : iter 221 9443766034 = iter 221 84993894305 := by
  decide +kernel
/-- Cell 16 at j = 500: u = 27811 + 500*131072 = 65563811, B = 37764755218, arrivals 186/186. -/
theorem cell16_arrivals :
    iter 186 37764755218 = 1 ∧ iter 186 339882796961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37764755218 ↔ P 339882796961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 7993019. -/
theorem cell16_meet : iter 55 37764755218 = iter 55 339882796961 := by
  decide +kernel
/-- Cell 17 at j = 500: u = 224419 + 500*262144 = 131296419, B = 75626737426, arrivals 160/160. -/
theorem cell17_arrivals :
    iter 160 75626737426 = 1 ∧ iter 160 680640636833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75626737426 ↔ P 680640636833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 58, value 2000828. -/
theorem cell17_meet : iter 58 75626737426 = iter 58 680640636833 := by
  decide +kernel
/-- Cell 18 at j = 500: u = 93347 + 500*524288 = 262237347, B = 151048711954, arrivals 123/123. -/
theorem cell18_arrivals :
    iter 123 151048711954 = 1 ∧ iter 123 1359438407585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151048711954 ↔ P 1359438407585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 63, value 3371825. -/
theorem cell18_meet : iter 63 151048711954 = iter 63 1359438407585 := by
  decide +kernel
/-- Cell 28 at j = 500: u = 409824419 + 500*452984832 = 226902240419, B = 130695690481426, arrivals 158/258. -/
theorem cell28_arrivals :
    iter 158 130695690481426 = 1 ∧ iter 258 1176261214332833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130695690481426 ↔ P 1176261214332833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 257, value 2. -/
theorem cell28_meet : iter 257 130695690481426 = iter 257 1176261214332833 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 500: [0, 1, 2, 4, 6, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 576082 ≠ iter k 5184737 ∧
    iter k 1152658 ≠ iter k 10373921 ∧
    iter k 2308114 ≠ iter k 20773025 ∧
    iter k 9227026 ≠ iter k 83043233 ∧
    iter k 36921106 ≠ iter k 332289953 ∧
    iter k 2363518738 ≠ iter k 21271668641 ∧
    iter k 4720455442 ≠ iter k 42484098977 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ500
