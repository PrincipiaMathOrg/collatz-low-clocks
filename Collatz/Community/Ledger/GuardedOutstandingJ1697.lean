set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1697.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1697, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1697 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1697.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1697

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










/-- Cell 0 at j = 1697: u = 0 + 1697*2 = 3394, B = 1955026, arrivals 102/148. -/
theorem cell0_arrivals :
    iter 102 1955026 = 1 ∧ iter 148 17595233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1955026 ↔ P 17595233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 1955026 = iter 147 17595233 := by
  decide +kernel
/-- Cell 1 at j = 1697: u = 1 + 1697*4 = 6789, B = 3910546, arrivals 122/103. -/
theorem cell1_arrivals :
    iter 122 3910546 = 1 ∧ iter 103 35194913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3910546 ↔ P 35194913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3910546 ≠ iter k 35194913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1697: u = 7 + 1697*8 = 13583, B = 7823890, arrivals 66/134. -/
theorem cell2_arrivals :
    iter 66 7823890 = 1 ∧ iter 134 70415009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7823890 ↔ P 70415009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7823890 = iter 133 70415009 := by
  decide +kernel
/-- Cell 3 at j = 1697: u = 11 + 1697*16 = 27163, B = 15645970, arrivals 105/132. -/
theorem cell3_arrivals :
    iter 105 15645970 = 1 ∧ iter 132 140813729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15645970 ↔ P 140813729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15645970 ≠ iter k 140813729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1697: u = 19 + 1697*32 = 54323, B = 31290130, arrivals 144/144. -/
theorem cell4_arrivals :
    iter 144 31290130 = 1 ∧ iter 144 281611169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31290130 ↔ P 281611169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 12404. -/
theorem cell4_meet : iter 43 31290130 = iter 43 281611169 := by
  decide +kernel
/-- Cell 5 at j = 1697: u = 3 + 1697*64 = 108611, B = 62560018, arrivals 210/164. -/
theorem cell5_arrivals :
    iter 210 62560018 = 1 ∧ iter 164 563040161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62560018 ↔ P 563040161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 209, value 2. -/
theorem cell5_meet : iter 209 62560018 = iter 209 563040161 := by
  decide +kernel
/-- Cell 6 at j = 1697: u = 99 + 1697*128 = 217315, B = 125173522, arrivals 108/138. -/
theorem cell6_arrivals :
    iter 108 125173522 = 1 ∧ iter 138 1126561697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125173522 ↔ P 1126561697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 137, value 2. -/
theorem cell6_meet : iter 137 125173522 = iter 137 1126561697 := by
  decide +kernel
/-- Cell 7 at j = 1697: u = 35 + 1697*256 = 434467, B = 250253074, arrivals 212/212. -/
theorem cell7_arrivals :
    iter 212 250253074 = 1 ∧ iter 212 2252277665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250253074 ↔ P 2252277665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 37580348. -/
theorem cell7_meet : iter 17 250253074 = iter 17 2252277665 := by
  decide +kernel
/-- Cell 8 at j = 1697: u = 419 + 1697*512 = 869283, B = 500707090, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 500707090 = 1 ∧ iter 137 4506363809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500707090 ↔ P 4506363809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 63442298. -/
theorem cell8_meet : iter 22 500707090 = iter 22 4506363809 := by
  decide +kernel
/-- Cell 9 at j = 1697: u = 675 + 1697*1024 = 1738403, B = 1001320210, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 1001320210 = 1 ∧ iter 111 9011881889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001320210 ↔ P 9011881889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 418160. -/
theorem cell9_meet : iter 35 1001320210 = iter 35 9011881889 := by
  decide +kernel
/-- Cell 10 at j = 1697: u = 163 + 1697*2048 = 3475619, B = 2001956626, arrivals 131/207. -/
theorem cell10_arrivals :
    iter 131 2001956626 = 1 ∧ iter 207 18017609633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2001956626 ↔ P 18017609633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 206, value 2. -/
theorem cell10_meet : iter 206 2001956626 = iter 206 18017609633 := by
  decide +kernel
/-- Cell 11 at j = 1697: u = 1187 + 1697*4096 = 6952099, B = 4004409106, arrivals 151/151. -/
theorem cell11_arrivals :
    iter 151 4004409106 = 1 ∧ iter 151 36039681953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4004409106 ↔ P 36039681953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 16071959. -/
theorem cell11_meet : iter 46 4004409106 = iter 46 36039681953 := by
  decide +kernel
/-- Cell 12 at j = 1697: u = 7331 + 1697*8192 = 13909155, B = 8011673362, arrivals 79/179. -/
theorem cell12_arrivals :
    iter 79 8011673362 = 1 ∧ iter 179 72105060257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8011673362 ↔ P 72105060257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 8011673362 = iter 178 72105060257 := by
  decide +kernel
/-- Cell 13 at j = 1697: u = 3235 + 1697*16384 = 27806883, B = 16016764690, arrivals 256/218. -/
theorem cell13_arrivals :
    iter 256 16016764690 = 1 ∧ iter 218 144150882209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16016764690 ↔ P 144150882209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 255, value 2. -/
theorem cell13_meet : iter 255 16016764690 = iter 255 144150882209 := by
  decide +kernel
/-- Cell 14 at j = 1697: u = 11427 + 1697*32768 = 55618723, B = 32036384530, arrivals 173/181. -/
theorem cell14_arrivals :
    iter 173 32036384530 = 1 ∧ iter 181 288327460769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32036384530 ↔ P 288327460769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 2. -/
theorem cell14_meet : iter 180 32036384530 = iter 180 288327460769 := by
  decide +kernel
/-- Cell 16 at j = 1697: u = 27811 + 1697*131072 = 222456995, B = 128135229202, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 128135229202 = 1 ∧ iter 145 1153217062817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128135229202 ↔ P 1153217062817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 22574666. -/
theorem cell16_meet : iter 41 128135229202 = iter 41 1153217062817 := by
  decide +kernel
/-- Cell 17 at j = 1697: u = 224419 + 1697*262144 = 445082787, B = 256367685394, arrivals 146/146. -/
theorem cell17_arrivals :
    iter 146 256367685394 = 1 ∧ iter 146 2307309168545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256367685394 ↔ P 2307309168545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 85, value 26858. -/
theorem cell17_meet : iter 85 256367685394 = iter 85 2307309168545 := by
  decide +kernel
/-- Cell 18 at j = 1697: u = 93347 + 1697*524288 = 889810083, B = 512530607890, arrivals 223/223. -/
theorem cell18_arrivals :
    iter 223 512530607890 = 1 ∧ iter 223 4612775471009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512530607890 ↔ P 4612775471009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 24106349. -/
theorem cell18_meet : iter 54 512530607890 = iter 54 4612775471009 := by
  decide +kernel
/-- Cell 28 at j = 1697: u = 409824419 + 1697*452984832 = 769125084323, B = 443016048570130, arrivals 228/228. -/
theorem cell28_arrivals :
    iter 228 443016048570130 = 1 ∧ iter 228 3987144437131169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443016048570130 ↔ P 3987144437131169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 144, value 5528. -/
theorem cell28_meet : iter 144 443016048570130 = iter 144 3987144437131169 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1697: [1, 3]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3910546 ≠ iter k 35194913 ∧
    iter k 15645970 ≠ iter k 140813729 :=
  ⟨cell1_never_meet k, cell3_never_meet k⟩

end GuardedOutstandingJ1697
