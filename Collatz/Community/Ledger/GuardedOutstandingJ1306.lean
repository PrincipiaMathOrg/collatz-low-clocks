set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1306.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1306, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1306 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1306.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1306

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










/-- Cell 0 at j = 1306: u = 0 + 1306*2 = 2612, B = 1504594, arrivals 184/157. -/
theorem cell0_arrivals :
    iter 184 1504594 = 1 ∧ iter 157 13541345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1504594 ↔ P 13541345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1504594 ≠ iter k 13541345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1306: u = 1 + 1306*4 = 5225, B = 3009682, arrivals 93/158. -/
theorem cell1_arrivals :
    iter 93 3009682 = 1 ∧ iter 158 27087137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3009682 ↔ P 27087137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3009682 ≠ iter k 27087137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1306: u = 7 + 1306*8 = 10455, B = 6022162, arrivals 91/167. -/
theorem cell2_arrivals :
    iter 91 6022162 = 1 ∧ iter 167 54199457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6022162 ↔ P 54199457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 6022162 = iter 166 54199457 := by
  decide +kernel
/-- Cell 3 at j = 1306: u = 11 + 1306*16 = 20907, B = 12042514, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 12042514 = 1 ∧ iter 168 108382625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12042514 ↔ P 108382625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 321860. -/
theorem cell3_meet : iter 29 12042514 = iter 29 108382625 := by
  decide +kernel
/-- Cell 4 at j = 1306: u = 19 + 1306*32 = 41811, B = 24083218, arrivals 96/150. -/
theorem cell4_arrivals :
    iter 96 24083218 = 1 ∧ iter 150 216748961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24083218 ↔ P 216748961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 24083218 = iter 149 216748961 := by
  decide +kernel
/-- Cell 5 at j = 1306: u = 3 + 1306*64 = 83587, B = 48146194, arrivals 105/151. -/
theorem cell5_arrivals :
    iter 105 48146194 = 1 ∧ iter 151 433315745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48146194 ↔ P 433315745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 48146194 = iter 150 433315745 := by
  decide +kernel
/-- Cell 6 at j = 1306: u = 99 + 1306*128 = 167267, B = 96345874, arrivals 182/182. -/
theorem cell6_arrivals :
    iter 182 96345874 = 1 ∧ iter 182 867112865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96345874 ↔ P 867112865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 76, value 1255709. -/
theorem cell6_meet : iter 76 96345874 = iter 76 867112865 := by
  decide +kernel
/-- Cell 7 at j = 1306: u = 35 + 1306*256 = 334371, B = 192597778, arrivals 153/237. -/
theorem cell7_arrivals :
    iter 153 192597778 = 1 ∧ iter 237 1733380001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192597778 ↔ P 1733380001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 236, value 2. -/
theorem cell7_meet : iter 236 192597778 = iter 236 1733380001 := by
  decide +kernel
/-- Cell 8 at j = 1306: u = 419 + 1306*512 = 669091, B = 385396498, arrivals 173/238. -/
theorem cell8_arrivals :
    iter 173 385396498 = 1 ∧ iter 238 3468568481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385396498 ↔ P 3468568481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 385396498 ≠ iter k 3468568481 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1306: u = 675 + 1306*1024 = 1338019, B = 770699026, arrivals 155/147. -/
theorem cell9_arrivals :
    iter 155 770699026 = 1 ∧ iter 147 6936291233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770699026 ↔ P 6936291233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 770699026 = iter 154 6936291233 := by
  decide +kernel
/-- Cell 10 at j = 1306: u = 163 + 1306*2048 = 2674851, B = 1540714258, arrivals 118/167. -/
theorem cell10_arrivals :
    iter 118 1540714258 = 1 ∧ iter 167 13866428321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1540714258 ↔ P 13866428321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1540714258 ≠ iter k 13866428321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1306: u = 1187 + 1306*4096 = 5350563, B = 3081924370, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 3081924370 = 1 ∧ iter 103 27737319329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3081924370 ↔ P 27737319329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 1221680. -/
theorem cell11_meet : iter 43 3081924370 = iter 43 27737319329 := by
  decide +kernel
/-- Cell 12 at j = 1306: u = 7331 + 1306*8192 = 10706083, B = 6166703890, arrivals 158/158. -/
theorem cell12_arrivals :
    iter 158 6166703890 = 1 ∧ iter 158 55500335009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6166703890 ↔ P 55500335009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 143, value 38. -/
theorem cell12_meet : iter 143 6166703890 = iter 143 55500335009 := by
  decide +kernel
/-- Cell 13 at j = 1306: u = 3235 + 1306*16384 = 21400739, B = 12326825746, arrivals 113/159. -/
theorem cell13_arrivals :
    iter 113 12326825746 = 1 ∧ iter 159 110941431713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12326825746 ↔ P 110941431713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 12326825746 = iter 158 110941431713 := by
  decide +kernel
/-- Cell 14 at j = 1306: u = 11427 + 1306*32768 = 42806435, B = 24656506642, arrivals 190/160. -/
theorem cell14_arrivals :
    iter 190 24656506642 = 1 ∧ iter 160 221908559777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24656506642 ↔ P 221908559777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 24656506642 = iter 189 221908559777 := by
  decide +kernel
/-- Cell 16 at j = 1306: u = 27811 + 1306*131072 = 171207843, B = 98615717650, arrivals 192/124. -/
theorem cell16_arrivals :
    iter 192 98615717650 = 1 ∧ iter 124 887541458849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98615717650 ↔ P 887541458849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 98615717650 = iter 191 887541458849 := by
  decide +kernel
/-- Cell 17 at j = 1306: u = 224419 + 1306*262144 = 342584483, B = 197328662290, arrivals 182/201. -/
theorem cell17_arrivals :
    iter 182 197328662290 = 1 ∧ iter 201 1775957960609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197328662290 ↔ P 1775957960609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 197328662290 ≠ iter k 1775957960609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1306: u = 93347 + 1306*524288 = 684813475, B = 394452561682, arrivals 94/221. -/
theorem cell18_arrivals :
    iter 94 394452561682 = 1 ∧ iter 221 3550073055137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394452561682 ↔ P 3550073055137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 394452561682 ≠ iter k 3550073055137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1306: u = 409824419 + 1306*452984832 = 592008015011, B = 340996616646418, arrivals 280/131. -/
theorem cell28_arrivals :
    iter 280 340996616646418 = 1 ∧ iter 131 3068969549817761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340996616646418 ↔ P 3068969549817761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 340996616646418 ≠ iter k 3068969549817761 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1306: [0, 1, 8, 10, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1504594 ≠ iter k 13541345 ∧
    iter k 3009682 ≠ iter k 27087137 ∧
    iter k 385396498 ≠ iter k 3468568481 ∧
    iter k 1540714258 ≠ iter k 13866428321 ∧
    iter k 197328662290 ≠ iter k 1775957960609 ∧
    iter k 394452561682 ≠ iter k 3550073055137 ∧
    iter k 340996616646418 ≠ iter k 3068969549817761 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1306
