set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 512.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 512, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 512 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 512.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ512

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










/-- Cell 0 at j = 512: u = 0 + 512*2 = 1024, B = 589906, arrivals 143/105. -/
theorem cell0_arrivals :
    iter 143 589906 = 1 ∧ iter 105 5309153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589906 ↔ P 5309153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 589906 = iter 142 5309153 := by
  decide +kernel
/-- Cell 1 at j = 512: u = 1 + 512*4 = 2049, B = 1180306, arrivals 68/87. -/
theorem cell1_arrivals :
    iter 68 1180306 = 1 ∧ iter 87 10622753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180306 ↔ P 10622753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1180306 ≠ iter k 10622753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 512: u = 7 + 512*8 = 4103, B = 2363410, arrivals 88/172. -/
theorem cell2_arrivals :
    iter 88 2363410 = 1 ∧ iter 172 21270689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2363410 ↔ P 21270689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 171, value 2. -/
theorem cell2_meet : iter 171 2363410 = iter 171 21270689 := by
  decide +kernel
/-- Cell 3 at j = 512: u = 11 + 512*16 = 8203, B = 4725010, arrivals 146/211. -/
theorem cell3_arrivals :
    iter 146 4725010 = 1 ∧ iter 211 42525089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4725010 ↔ P 42525089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4725010 ≠ iter k 42525089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 512: u = 19 + 512*32 = 16403, B = 9448210, arrivals 101/169. -/
theorem cell4_arrivals :
    iter 101 9448210 = 1 ∧ iter 169 85033889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9448210 ↔ P 85033889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 9448210 = iter 168 85033889 := by
  decide +kernel
/-- Cell 5 at j = 512: u = 3 + 512*64 = 32771, B = 18876178, arrivals 175/72. -/
theorem cell5_arrivals :
    iter 175 18876178 = 1 ∧ iter 72 169885601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18876178 ↔ P 169885601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 18876178 ≠ iter k 169885601 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 512: u = 99 + 512*128 = 65635, B = 37805842, arrivals 122/87. -/
theorem cell6_arrivals :
    iter 122 37805842 = 1 ∧ iter 87 340252577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37805842 ↔ P 340252577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 37805842 ≠ iter k 340252577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 512: u = 35 + 512*256 = 131107, B = 75517714, arrivals 188/188. -/
theorem cell7_arrivals :
    iter 188 75517714 = 1 ∧ iter 188 679659425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75517714 ↔ P 679659425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7560299. -/
theorem cell7_meet : iter 16 75517714 = iter 16 679659425 := by
  decide +kernel
/-- Cell 8 at j = 512: u = 419 + 512*512 = 262563, B = 151236370, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 151236370 = 1 ∧ iter 113 1361127329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151236370 ↔ P 1361127329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 11355536. -/
theorem cell8_meet : iter 18 151236370 = iter 18 1361127329 := by
  decide +kernel
/-- Cell 9 at j = 512: u = 675 + 512*1024 = 524963, B = 302378770, arrivals 152/125. -/
theorem cell9_arrivals :
    iter 152 302378770 = 1 ∧ iter 125 2721408929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302378770 ↔ P 2721408929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 302378770 ≠ iter k 2721408929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 512: u = 163 + 512*2048 = 1048739, B = 604073746, arrivals 77/161. -/
theorem cell10_arrivals :
    iter 77 604073746 = 1 ∧ iter 161 5436663713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604073746 ↔ P 5436663713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 160, value 2. -/
theorem cell10_meet : iter 160 604073746 = iter 160 5436663713 := by
  decide +kernel
/-- Cell 11 at j = 512: u = 1187 + 512*4096 = 2098339, B = 1208643346, arrivals 116/97. -/
theorem cell11_arrivals :
    iter 116 1208643346 = 1 ∧ iter 97 10877790113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208643346 ↔ P 10877790113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1208643346 ≠ iter k 10877790113 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 512: u = 7331 + 512*8192 = 4201635, B = 2420141842, arrivals 155/155. -/
theorem cell12_arrivals :
    iter 155 2420141842 = 1 ∧ iter 155 21781276577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2420141842 ↔ P 21781276577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 56, value 2305037. -/
theorem cell12_meet : iter 56 2420141842 = iter 56 21781276577 := by
  decide +kernel
/-- Cell 13 at j = 512: u = 3235 + 512*16384 = 8391843, B = 4833701650, arrivals 156/156. -/
theorem cell13_arrivals :
    iter 156 4833701650 = 1 ∧ iter 156 43503314849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4833701650 ↔ P 43503314849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 29100566. -/
theorem cell13_meet : iter 47 4833701650 = iter 47 43503314849 := by
  decide +kernel
/-- Cell 14 at j = 512: u = 11427 + 512*32768 = 16788643, B = 9670258450, arrivals 100/100. -/
theorem cell14_arrivals :
    iter 100 9670258450 = 1 ∧ iter 100 87032326049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9670258450 ↔ P 87032326049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 70, value 5060. -/
theorem cell14_meet : iter 70 9670258450 = iter 70 87032326049 := by
  decide +kernel
/-- Cell 16 at j = 512: u = 27811 + 512*131072 = 67136675, B = 38670724882, arrivals 186/186. -/
theorem cell16_arrivals :
    iter 186 38670724882 = 1 ∧ iter 186 348036523937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38670724882 ↔ P 348036523937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 11653706. -/
theorem cell16_meet : iter 64 38670724882 = iter 64 348036523937 := by
  decide +kernel
/-- Cell 17 at j = 512: u = 224419 + 512*262144 = 134442147, B = 77438676754, arrivals 122/187. -/
theorem cell17_arrivals :
    iter 122 77438676754 = 1 ∧ iter 187 696948090785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77438676754 ↔ P 696948090785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 77438676754 ≠ iter k 696948090785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 512: u = 93347 + 512*524288 = 268528803, B = 154672590610, arrivals 253/161. -/
theorem cell18_arrivals :
    iter 253 154672590610 = 1 ∧ iter 161 1392053315489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154672590610 ↔ P 1392053315489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 252, value 2. -/
theorem cell18_meet : iter 252 154672590610 = iter 252 1392053315489 := by
  decide +kernel
/-- Cell 28 at j = 512: u = 409824419 + 512*452984832 = 232338058403, B = 133826721640210, arrivals 188/296. -/
theorem cell28_arrivals :
    iter 188 133826721640210 = 1 ∧ iter 296 1204440494761889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133826721640210 ↔ P 1204440494761889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 295, value 2. -/
theorem cell28_meet : iter 295 133826721640210 = iter 295 1204440494761889 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 512: [1, 3, 5, 6, 9, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1180306 ≠ iter k 10622753 ∧
    iter k 4725010 ≠ iter k 42525089 ∧
    iter k 18876178 ≠ iter k 169885601 ∧
    iter k 37805842 ≠ iter k 340252577 ∧
    iter k 302378770 ≠ iter k 2721408929 ∧
    iter k 1208643346 ≠ iter k 10877790113 ∧
    iter k 77438676754 ≠ iter k 696948090785 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ512
