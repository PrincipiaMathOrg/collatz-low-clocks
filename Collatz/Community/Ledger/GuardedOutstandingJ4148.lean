set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4148.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4148, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4148 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4148.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4148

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










/-- Cell 0 at j = 4148: u = 0 + 4148*2 = 8296, B = 4778578, arrivals 97/173. -/
theorem cell0_arrivals :
    iter 97 4778578 = 1 ∧ iter 173 43007201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4778578 ↔ P 43007201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 4778578 = iter 172 43007201 := by
  decide +kernel
/-- Cell 1 at j = 4148: u = 1 + 4148*4 = 16593, B = 9557650, arrivals 98/71. -/
theorem cell1_arrivals :
    iter 98 9557650 = 1 ∧ iter 71 86018849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9557650 ↔ P 86018849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9557650 ≠ iter k 86018849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4148: u = 7 + 4148*8 = 33191, B = 19118098, arrivals 213/156. -/
theorem cell2_arrivals :
    iter 213 19118098 = 1 ∧ iter 156 172062881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19118098 ↔ P 172062881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19118098 ≠ iter k 172062881 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4148: u = 11 + 4148*16 = 66379, B = 38234386, arrivals 138/176. -/
theorem cell3_arrivals :
    iter 138 38234386 = 1 ∧ iter 176 344109473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38234386 ↔ P 344109473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 38234386 = iter 175 344109473 := by
  decide +kernel
/-- Cell 4 at j = 4148: u = 19 + 4148*32 = 132755, B = 76466962, arrivals 101/139. -/
theorem cell4_arrivals :
    iter 101 76466962 = 1 ∧ iter 139 688202657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76466962 ↔ P 688202657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 76466962 = iter 138 688202657 := by
  decide +kernel
/-- Cell 5 at j = 4148: u = 3 + 4148*64 = 265475, B = 152913682, arrivals 216/178. -/
theorem cell5_arrivals :
    iter 216 152913682 = 1 ∧ iter 178 1376223137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152913682 ↔ P 1376223137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 215, value 2. -/
theorem cell5_meet : iter 215 152913682 = iter 215 1376223137 := by
  decide +kernel
/-- Cell 6 at j = 4148: u = 99 + 4148*128 = 531043, B = 305880850, arrivals 76/133. -/
theorem cell6_arrivals :
    iter 76 305880850 = 1 ∧ iter 133 2752927649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305880850 ↔ P 2752927649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 305880850 ≠ iter k 2752927649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4148: u = 35 + 4148*256 = 1061923, B = 611667730, arrivals 77/77. -/
theorem cell7_arrivals :
    iter 77 611667730 = 1 ∧ iter 77 5505009569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611667730 ↔ P 5505009569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61235840. -/
theorem cell7_meet : iter 16 611667730 = iter 16 5505009569 := by
  decide +kernel
/-- Cell 8 at j = 4148: u = 419 + 4148*512 = 2124195, B = 1223536402, arrivals 143/181. -/
theorem cell8_arrivals :
    iter 143 1223536402 = 1 ∧ iter 181 11011827617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1223536402 ↔ P 11011827617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 1223536402 = iter 180 11011827617 := by
  decide +kernel
/-- Cell 9 at j = 4148: u = 675 + 4148*1024 = 4248227, B = 2446978834, arrivals 106/220. -/
theorem cell9_arrivals :
    iter 106 2446978834 = 1 ∧ iter 220 22022809505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2446978834 ↔ P 22022809505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 219, value 2. -/
theorem cell9_meet : iter 219 2446978834 = iter 219 22022809505 := by
  decide +kernel
/-- Cell 10 at j = 4148: u = 163 + 4148*2048 = 8495267, B = 4893273874, arrivals 107/156. -/
theorem cell10_arrivals :
    iter 107 4893273874 = 1 ∧ iter 156 44039464865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4893273874 ↔ P 44039464865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4893273874 ≠ iter k 44039464865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4148: u = 1187 + 4148*4096 = 16991395, B = 9787043602, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 9787043602 = 1 ∧ iter 184 88083392417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9787043602 ↔ P 88083392417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 103339280. -/
theorem cell11_meet : iter 24 9787043602 = iter 24 88083392417 := by
  decide +kernel
/-- Cell 12 at j = 4148: u = 7331 + 4148*8192 = 33987747, B = 19576942354, arrivals 82/269. -/
theorem cell12_arrivals :
    iter 82 19576942354 = 1 ∧ iter 269 176192481185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19576942354 ↔ P 176192481185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19576942354 ≠ iter k 176192481185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4148: u = 3235 + 4148*16384 = 67964067, B = 39147302674, arrivals 186/194. -/
theorem cell13_arrivals :
    iter 186 39147302674 = 1 ∧ iter 194 352325724065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39147302674 ↔ P 352325724065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 39147302674 = iter 193 352325724065 := by
  decide +kernel
/-- Cell 14 at j = 4148: u = 11427 + 4148*32768 = 135933091, B = 78297460498, arrivals 149/225. -/
theorem cell14_arrivals :
    iter 149 78297460498 = 1 ∧ iter 225 704677144481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78297460498 ↔ P 704677144481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 78297460498 = iter 224 704677144481 := by
  decide +kernel
/-- Cell 16 at j = 4148: u = 27811 + 4148*131072 = 543714467, B = 313179533074, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 313179533074 = 1 ∧ iter 189 2818615797665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313179533074 ↔ P 2818615797665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 93, value 10388. -/
theorem cell16_meet : iter 93 313179533074 = iter 93 2818615797665 := by
  decide +kernel
/-- Cell 17 at j = 4148: u = 224419 + 4148*262144 = 1087597731, B = 626456293138, arrivals 106/228. -/
theorem cell17_arrivals :
    iter 106 626456293138 = 1 ∧ iter 228 5638106638241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626456293138 ↔ P 5638106638241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 626456293138 = iter 227 5638106638241 := by
  decide +kernel
/-- Cell 18 at j = 4148: u = 93347 + 4148*524288 = 2174839971, B = 1252707823378, arrivals 199/275. -/
theorem cell18_arrivals :
    iter 199 1252707823378 = 1 ∧ iter 275 11274370410401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1252707823378 ↔ P 11274370410401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 274, value 2. -/
theorem cell18_meet : iter 274 1252707823378 = iter 274 11274370410401 := by
  decide +kernel
/-- Cell 28 at j = 4148: u = 409824419 + 4148*452984832 = 1879390907555, B = 1082529162751762, arrivals 299/299. -/
theorem cell28_arrivals :
    iter 299 1082529162751762 = 1 ∧ iter 299 9742762464765857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082529162751762 ↔ P 9742762464765857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 74, value 25805147771. -/
theorem cell28_meet : iter 74 1082529162751762 = iter 74 9742762464765857 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4148: [1, 2, 6, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9557650 ≠ iter k 86018849 ∧
    iter k 19118098 ≠ iter k 172062881 ∧
    iter k 305880850 ≠ iter k 2752927649 ∧
    iter k 4893273874 ≠ iter k 44039464865 ∧
    iter k 19576942354 ≠ iter k 176192481185 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ4148
