set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3095.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3095, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3095 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3095.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3095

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










/-- Cell 0 at j = 3095: u = 0 + 3095*2 = 6190, B = 3565522, arrivals 114/171. -/
theorem cell0_arrivals :
    iter 114 3565522 = 1 ∧ iter 171 32089697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3565522 ↔ P 32089697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3565522 ≠ iter k 32089697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3095: u = 1 + 3095*4 = 12381, B = 7131538, arrivals 107/115. -/
theorem cell1_arrivals :
    iter 107 7131538 = 1 ∧ iter 115 64183841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7131538 ↔ P 64183841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 114, value 2. -/
theorem cell1_meet : iter 114 7131538 = iter 114 64183841 := by
  decide +kernel
/-- Cell 2 at j = 3095: u = 7 + 3095*8 = 24767, B = 14265874, arrivals 116/116. -/
theorem cell2_arrivals :
    iter 116 14265874 = 1 ∧ iter 116 128392865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14265874 ↔ P 128392865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 92, value 692. -/
theorem cell2_meet : iter 92 14265874 = iter 92 128392865 := by
  decide +kernel
/-- Cell 3 at j = 3095: u = 11 + 3095*16 = 49531, B = 28529938, arrivals 117/109. -/
theorem cell3_arrivals :
    iter 117 28529938 = 1 ∧ iter 109 256769441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28529938 ↔ P 256769441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 28529938 = iter 116 256769441 := by
  decide +kernel
/-- Cell 4 at j = 3095: u = 19 + 3095*32 = 99059, B = 57058066, arrivals 118/186. -/
theorem cell4_arrivals :
    iter 118 57058066 = 1 ∧ iter 186 513522593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57058066 ↔ P 513522593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 185, value 2. -/
theorem cell4_meet : iter 185 57058066 = iter 185 513522593 := by
  decide +kernel
/-- Cell 5 at j = 3095: u = 3 + 3095*64 = 198083, B = 114095890, arrivals 87/87. -/
theorem cell5_arrivals :
    iter 87 114095890 = 1 ∧ iter 87 1026863009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114095890 ↔ P 1026863009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 50, value 772760. -/
theorem cell5_meet : iter 50 114095890 = iter 50 1026863009 := by
  decide +kernel
/-- Cell 6 at j = 3095: u = 99 + 3095*128 = 396259, B = 228245266, arrivals 177/112. -/
theorem cell6_arrivals :
    iter 177 228245266 = 1 ∧ iter 112 2054207393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228245266 ↔ P 2054207393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 228245266 ≠ iter k 2054207393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3095: u = 35 + 3095*256 = 792355, B = 456396562, arrivals 121/89. -/
theorem cell7_arrivals :
    iter 121 456396562 = 1 ∧ iter 89 4107569057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456396562 ↔ P 4107569057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 120, value 2. -/
theorem cell7_meet : iter 120 456396562 = iter 120 4107569057 := by
  decide +kernel
/-- Cell 8 at j = 3095: u = 419 + 3095*512 = 1585059, B = 912994066, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 912994066 = 1 ∧ iter 114 8216946593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912994066 ↔ P 8216946593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 16267682. -/
theorem cell8_meet : iter 28 912994066 = iter 28 8216946593 := by
  decide +kernel
/-- Cell 9 at j = 3095: u = 675 + 3095*1024 = 3169955, B = 1825894162, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1825894162 = 1 ∧ iter 115 16433047457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1825894162 ↔ P 16433047457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 6100067. -/
theorem cell9_meet : iter 32 1825894162 = iter 32 16433047457 := by
  decide +kernel
/-- Cell 10 at j = 3095: u = 163 + 3095*2048 = 6338723, B = 3651104530, arrivals 181/146. -/
theorem cell10_arrivals :
    iter 181 3651104530 = 1 ∧ iter 146 32859940769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3651104530 ↔ P 32859940769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3651104530 ≠ iter k 32859940769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3095: u = 1187 + 3095*4096 = 12678307, B = 7302704914, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 7302704914 = 1 ∧ iter 125 65724344225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7302704914 ↔ P 65724344225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 103, value 173. -/
theorem cell11_meet : iter 103 7302704914 = iter 103 65724344225 := by
  decide +kernel
/-- Cell 12 at j = 3095: u = 7331 + 3095*8192 = 25361571, B = 14608264978, arrivals 194/194. -/
theorem cell12_arrivals :
    iter 194 14608264978 = 1 ∧ iter 194 131474384801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14608264978 ↔ P 131474384801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 54, value 18551288. -/
theorem cell12_meet : iter 54 14608264978 = iter 54 131474384801 := by
  decide +kernel
/-- Cell 13 at j = 3095: u = 3235 + 3095*16384 = 50711715, B = 29209947922, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 29209947922 = 1 ∧ iter 127 262889531297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29209947922 ↔ P 262889531297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 105, value 173. -/
theorem cell13_meet : iter 105 29209947922 = iter 105 262889531297 := by
  decide +kernel
/-- Cell 14 at j = 3095: u = 11427 + 3095*32768 = 101428387, B = 58422750994, arrivals 128/150. -/
theorem cell14_arrivals :
    iter 128 58422750994 = 1 ∧ iter 150 525804758945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58422750994 ↔ P 525804758945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 58422750994 = iter 149 525804758945 := by
  decide +kernel
/-- Cell 16 at j = 3095: u = 27811 + 3095*131072 = 405695651, B = 233680695058, arrivals 130/198. -/
theorem cell16_arrivals :
    iter 130 233680695058 = 1 ∧ iter 198 2103126255521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233680695058 ↔ P 2103126255521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 233680695058 = iter 197 2103126255521 := by
  decide +kernel
/-- Cell 17 at j = 3095: u = 224419 + 3095*262144 = 811560099, B = 467458617106, arrivals 123/131. -/
theorem cell17_arrivals :
    iter 123 467458617106 = 1 ∧ iter 131 4207127553953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467458617106 ↔ P 4207127553953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 130, value 2. -/
theorem cell17_meet : iter 130 467458617106 = iter 130 4207127553953 := by
  decide +kernel
/-- Cell 18 at j = 3095: u = 93347 + 3095*524288 = 1622764707, B = 934712471314, arrivals 132/200. -/
theorem cell18_arrivals :
    iter 132 934712471314 = 1 ∧ iter 200 8412412241825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934712471314 ↔ P 8412412241825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 934712471314 = iter 199 8412412241825 := by
  decide +kernel
/-- Cell 28 at j = 3095: u = 409824419 + 3095*452984832 = 1402397879459, B = 807781178568466, arrivals 278/278. -/
theorem cell28_arrivals :
    iter 278 807781178568466 = 1 ∧ iter 278 7270030607116193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807781178568466 ↔ P 7270030607116193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 126501003335. -/
theorem cell28_meet : iter 38 807781178568466 = iter 38 7270030607116193 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3095: [0, 6, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3565522 ≠ iter k 32089697 ∧
    iter k 228245266 ≠ iter k 2054207393 ∧
    iter k 3651104530 ≠ iter k 32859940769 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3095
