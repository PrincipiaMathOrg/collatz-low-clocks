set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 712.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 712, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 712 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 712.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ712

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










/-- Cell 0 at j = 712: u = 0 + 712*2 = 1424, B = 820306, arrivals 153/88. -/
theorem cell0_arrivals :
    iter 153 820306 = 1 ∧ iter 88 7382753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820306 ↔ P 7382753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 820306 ≠ iter k 7382753 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 712: u = 1 + 712*4 = 2849, B = 1641106, arrivals 108/116. -/
theorem cell1_arrivals :
    iter 108 1641106 = 1 ∧ iter 116 14769953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1641106 ↔ P 14769953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 1641106 = iter 115 14769953 := by
  decide +kernel
/-- Cell 2 at j = 712: u = 7 + 712*8 = 5703, B = 3285010, arrivals 128/228. -/
theorem cell2_arrivals :
    iter 128 3285010 = 1 ∧ iter 228 29565089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3285010 ↔ P 29565089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 227, value 2. -/
theorem cell2_meet : iter 227 3285010 = iter 227 29565089 := by
  decide +kernel
/-- Cell 3 at j = 712: u = 11 + 712*16 = 11403, B = 6568210, arrivals 148/129. -/
theorem cell3_arrivals :
    iter 148 6568210 = 1 ∧ iter 129 59113889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6568210 ↔ P 59113889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6568210 ≠ iter k 59113889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 712: u = 19 + 712*32 = 22803, B = 13134610, arrivals 111/111. -/
theorem cell4_arrivals :
    iter 111 13134610 = 1 ∧ iter 111 118211489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13134610 ↔ P 118211489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 155. -/
theorem cell4_meet : iter 56 13134610 = iter 56 118211489 := by
  decide +kernel
/-- Cell 5 at j = 712: u = 3 + 712*64 = 45571, B = 26248978, arrivals 177/158. -/
theorem cell5_arrivals :
    iter 177 26248978 = 1 ∧ iter 158 236240801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26248978 ↔ P 236240801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 26248978 ≠ iter k 236240801 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 712: u = 99 + 712*128 = 91235, B = 52551442, arrivals 205/205. -/
theorem cell6_arrivals :
    iter 205 52551442 = 1 ∧ iter 205 472962977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52551442 ↔ P 472962977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 1067777. -/
theorem cell6_meet : iter 50 52551442 = iter 50 472962977 := by
  decide +kernel
/-- Cell 7 at j = 712: u = 35 + 712*256 = 182307, B = 105008914, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 105008914 = 1 ∧ iter 160 945080225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105008914 ↔ P 945080225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10512749. -/
theorem cell7_meet : iter 16 105008914 = iter 16 945080225 := by
  decide +kernel
/-- Cell 8 at j = 712: u = 419 + 712*512 = 364963, B = 210218770, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 210218770 = 1 ∧ iter 118 1891968929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210218770 ↔ P 1891968929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 15784211. -/
theorem cell8_meet : iter 18 210218770 = iter 18 1891968929 := by
  decide +kernel
/-- Cell 9 at j = 712: u = 675 + 712*1024 = 729763, B = 420343570, arrivals 208/208. -/
theorem cell9_arrivals :
    iter 208 420343570 = 1 ∧ iter 208 3783092129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420343570 ↔ P 3783092129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 1872416. -/
theorem cell9_meet : iter 30 420343570 = iter 30 3783092129 := by
  decide +kernel
/-- Cell 10 at j = 712: u = 163 + 712*2048 = 1458339, B = 840003346, arrivals 71/182. -/
theorem cell10_arrivals :
    iter 71 840003346 = 1 ∧ iter 182 7560030113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840003346 ↔ P 7560030113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 840003346 ≠ iter k 7560030113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 712: u = 1187 + 712*4096 = 2917539, B = 1680502546, arrivals 118/164. -/
theorem cell11_arrivals :
    iter 118 1680502546 = 1 ∧ iter 164 15124522913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1680502546 ↔ P 15124522913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 1680502546 = iter 163 15124522913 := by
  decide +kernel
/-- Cell 12 at j = 712: u = 7331 + 712*8192 = 5840035, B = 3363860242, arrivals 119/138. -/
theorem cell12_arrivals :
    iter 119 3363860242 = 1 ∧ iter 138 30274742177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3363860242 ↔ P 30274742177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3363860242 ≠ iter k 30274742177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 712: u = 3235 + 712*16384 = 11668643, B = 6721138450, arrivals 193/155. -/
theorem cell13_arrivals :
    iter 193 6721138450 = 1 ∧ iter 155 60490246049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6721138450 ↔ P 60490246049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 6721138450 = iter 192 60490246049 := by
  decide +kernel
/-- Cell 14 at j = 712: u = 11427 + 712*32768 = 23342243, B = 13445132050, arrivals 140/140. -/
theorem cell14_arrivals :
    iter 140 13445132050 = 1 ∧ iter 140 121006188449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13445132050 ↔ P 121006188449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 134, value 20. -/
theorem cell14_meet : iter 134 13445132050 = iter 134 121006188449 := by
  decide +kernel
/-- Cell 16 at j = 712: u = 27811 + 712*131072 = 93351075, B = 53770219282, arrivals 196/177. -/
theorem cell16_arrivals :
    iter 196 53770219282 = 1 ∧ iter 177 483931973537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53770219282 ↔ P 483931973537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 53770219282 ≠ iter k 483931973537 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 712: u = 224419 + 712*262144 = 186870947, B = 107637665554, arrivals 127/216. -/
theorem cell17_arrivals :
    iter 127 107637665554 = 1 ∧ iter 216 968738989985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107637665554 ↔ P 968738989985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 107637665554 ≠ iter k 968738989985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 712: u = 93347 + 712*524288 = 373386403, B = 215070568210, arrivals 144/144. -/
theorem cell18_arrivals :
    iter 144 215070568210 = 1 ∧ iter 144 1935635113889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215070568210 ↔ P 1935635113889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 62, value 355628. -/
theorem cell18_meet : iter 62 215070568210 = iter 62 1935635113889 := by
  decide +kernel
/-- Cell 28 at j = 712: u = 409824419 + 712*452984832 = 322935024803, B = 186010574286610, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 186010574286610 = 1 ∧ iter 222 1674095168579489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186010574286610 ↔ P 1674095168579489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 58259649773. -/
theorem cell28_meet : iter 37 186010574286610 = iter 37 1674095168579489 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 712: [0, 3, 5, 10, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 820306 ≠ iter k 7382753 ∧
    iter k 6568210 ≠ iter k 59113889 ∧
    iter k 26248978 ≠ iter k 236240801 ∧
    iter k 840003346 ≠ iter k 7560030113 ∧
    iter k 3363860242 ≠ iter k 30274742177 ∧
    iter k 53770219282 ≠ iter k 483931973537 ∧
    iter k 107637665554 ≠ iter k 968738989985 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ712
