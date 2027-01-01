set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1262.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1262, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1262 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1262.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1262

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










/-- Cell 0 at j = 1262: u = 0 + 1262*2 = 2524, B = 1453906, arrivals 138/119. -/
theorem cell0_arrivals :
    iter 138 1453906 = 1 ∧ iter 119 13085153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1453906 ↔ P 13085153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1453906 ≠ iter k 13085153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1262: u = 1 + 1262*4 = 5049, B = 2908306, arrivals 139/112. -/
theorem cell1_arrivals :
    iter 139 2908306 = 1 ∧ iter 112 26174753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2908306 ↔ P 26174753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2908306 ≠ iter k 26174753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1262: u = 7 + 1262*8 = 10103, B = 5819410, arrivals 178/178. -/
theorem cell2_arrivals :
    iter 178 5819410 = 1 ∧ iter 178 52374689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5819410 ↔ P 52374689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 79, value 3161. -/
theorem cell2_meet : iter 79 5819410 = iter 79 52374689 := by
  decide +kernel
/-- Cell 3 at j = 1262: u = 11 + 1262*16 = 20203, B = 11637010, arrivals 179/179. -/
theorem cell3_arrivals :
    iter 179 11637010 = 1 ∧ iter 179 104733089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11637010 ↔ P 104733089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 1049699. -/
theorem cell3_meet : iter 32 11637010 = iter 32 104733089 := by
  decide +kernel
/-- Cell 4 at j = 1262: u = 19 + 1262*32 = 40403, B = 23272210, arrivals 188/188. -/
theorem cell4_arrivals :
    iter 188 23272210 = 1 ∧ iter 188 209449889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23272210 ↔ P 209449889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 40, value 73802. -/
theorem cell4_meet : iter 40 23272210 = iter 40 209449889 := by
  decide +kernel
/-- Cell 5 at j = 1262: u = 3 + 1262*64 = 80771, B = 46524178, arrivals 78/78. -/
theorem cell5_arrivals :
    iter 78 46524178 = 1 ∧ iter 78 418717601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46524178 ↔ P 418717601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 2797760. -/
theorem cell5_meet : iter 31 46524178 = iter 31 418717601 := by
  decide +kernel
/-- Cell 6 at j = 1262: u = 99 + 1262*128 = 161635, B = 93101842, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 93101842 = 1 ∧ iter 136 837916577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93101842 ↔ P 837916577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 46, value 373673. -/
theorem cell6_meet : iter 46 93101842 = iter 46 837916577 := by
  decide +kernel
/-- Cell 7 at j = 1262: u = 35 + 1262*256 = 323107, B = 186109714, arrivals 145/164. -/
theorem cell7_arrivals :
    iter 145 186109714 = 1 ∧ iter 164 1674987425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186109714 ↔ P 1674987425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 186109714 ≠ iter k 1674987425 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1262: u = 419 + 1262*512 = 646563, B = 372420370, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 372420370 = 1 ∧ iter 192 3351783329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372420370 ↔ P 3351783329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 41944601. -/
theorem cell8_meet : iter 19 372420370 = iter 19 3351783329 := by
  decide +kernel
/-- Cell 9 at j = 1262: u = 675 + 1262*1024 = 1292963, B = 744746770, arrivals 212/193. -/
theorem cell9_arrivals :
    iter 212 744746770 = 1 ∧ iter 193 6702720929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744746770 ↔ P 6702720929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 744746770 ≠ iter k 6702720929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1262: u = 163 + 1262*2048 = 2584739, B = 1488809746, arrivals 83/213. -/
theorem cell10_arrivals :
    iter 83 1488809746 = 1 ∧ iter 213 13399287713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1488809746 ↔ P 13399287713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 1488809746 = iter 212 13399287713 := by
  decide +kernel
/-- Cell 11 at j = 1262: u = 1187 + 1262*4096 = 5170339, B = 2978115346, arrivals 271/160. -/
theorem cell11_arrivals :
    iter 271 2978115346 = 1 ∧ iter 160 26803038113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2978115346 ↔ P 26803038113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2978115346 ≠ iter k 26803038113 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1262: u = 7331 + 1262*8192 = 10345635, B = 5959085842, arrivals 150/188. -/
theorem cell12_arrivals :
    iter 150 5959085842 = 1 ∧ iter 188 53631772577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5959085842 ↔ P 53631772577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 5959085842 = iter 187 53631772577 := by
  decide +kernel
/-- Cell 13 at j = 1262: u = 3235 + 1262*16384 = 20679843, B = 11911589650, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 11911589650 = 1 ∧ iter 132 107204306849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11911589650 ↔ P 107204306849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 103, value 2531. -/
theorem cell13_meet : iter 103 11911589650 = iter 103 107204306849 := by
  decide +kernel
/-- Cell 14 at j = 1262: u = 11427 + 1262*32768 = 41364643, B = 23826034450, arrivals 114/274. -/
theorem cell14_arrivals :
    iter 114 23826034450 = 1 ∧ iter 274 214434310049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23826034450 ↔ P 214434310049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 273, value 2. -/
theorem cell14_meet : iter 273 23826034450 = iter 273 214434310049 := by
  decide +kernel
/-- Cell 16 at j = 1262: u = 27811 + 1262*131072 = 165440675, B = 95293828882, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 95293828882 = 1 ∧ iter 135 857644459937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95293828882 ↔ P 857644459937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 105, value 5060. -/
theorem cell16_meet : iter 105 95293828882 = iter 105 857644459937 := by
  decide +kernel
/-- Cell 17 at j = 1262: u = 224419 + 1262*262144 = 331050147, B = 190684884754, arrivals 147/220. -/
theorem cell17_arrivals :
    iter 147 190684884754 = 1 ∧ iter 220 1716163962785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190684884754 ↔ P 1716163962785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 190684884754 ≠ iter k 1716163962785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1262: u = 93347 + 1262*524288 = 661744803, B = 381165006610, arrivals 286/175. -/
theorem cell18_arrivals :
    iter 286 381165006610 = 1 ∧ iter 175 3430485059489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381165006610 ↔ P 3430485059489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 381165006610 ≠ iter k 3430485059489 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1262: u = 409824419 + 1262*452984832 = 572076682403, B = 329516169064210, arrivals 272/272. -/
theorem cell28_arrivals :
    iter 272 329516169064210 = 1 ∧ iter 272 2965645521577889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329516169064210 ↔ P 2965645521577889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 146948288825. -/
theorem cell28_meet : iter 46 329516169064210 = iter 46 2965645521577889 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1262: [0, 1, 7, 9, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1453906 ≠ iter k 13085153 ∧
    iter k 2908306 ≠ iter k 26174753 ∧
    iter k 186109714 ≠ iter k 1674987425 ∧
    iter k 744746770 ≠ iter k 6702720929 ∧
    iter k 2978115346 ≠ iter k 26803038113 ∧
    iter k 190684884754 ≠ iter k 1716163962785 ∧
    iter k 381165006610 ≠ iter k 3430485059489 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1262
