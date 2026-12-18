set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 298.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 298, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 298 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 298.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ298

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










/-- Cell 0 at j = 298: u = 0 + 298*2 = 596, B = 343378, arrivals 139/71. -/
theorem cell0_arrivals :
    iter 139 343378 = 1 ∧ iter 71 3090401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343378 ↔ P 3090401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 343378 = iter 138 3090401 := by
  decide +kernel
/-- Cell 1 at j = 298: u = 1 + 298*4 = 1193, B = 687250, arrivals 72/148. -/
theorem cell1_arrivals :
    iter 72 687250 = 1 ∧ iter 148 6185249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687250 ↔ P 6185249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 687250 = iter 147 6185249 := by
  decide +kernel
/-- Cell 2 at j = 298: u = 7 + 298*8 = 2391, B = 1377298, arrivals 46/122. -/
theorem cell2_arrivals :
    iter 46 1377298 = 1 ∧ iter 122 12395681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1377298 ↔ P 12395681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 1377298 = iter 121 12395681 := by
  decide +kernel
/-- Cell 3 at j = 298: u = 11 + 298*16 = 4779, B = 2752786, arrivals 104/115. -/
theorem cell3_arrivals :
    iter 104 2752786 = 1 ∧ iter 115 24775073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2752786 ↔ P 24775073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2752786 ≠ iter k 24775073 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 298: u = 19 + 298*32 = 9555, B = 5503762, arrivals 132/94. -/
theorem cell4_arrivals :
    iter 132 5503762 = 1 ∧ iter 94 49533857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5503762 ↔ P 49533857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 5503762 = iter 131 49533857 := by
  decide +kernel
/-- Cell 5 at j = 298: u = 3 + 298*64 = 19075, B = 10987282, arrivals 114/79. -/
theorem cell5_arrivals :
    iter 114 10987282 = 1 ∧ iter 79 98885537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10987282 ↔ P 98885537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 10987282 ≠ iter k 98885537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 298: u = 99 + 298*128 = 38243, B = 22028050, arrivals 172/172. -/
theorem cell6_arrivals :
    iter 172 22028050 = 1 ∧ iter 172 198252449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22028050 ↔ P 198252449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 1860716. -/
theorem cell6_meet : iter 21 22028050 = iter 21 198252449 := by
  decide +kernel
/-- Cell 7 at j = 298: u = 35 + 298*256 = 76323, B = 43962130, arrivals 116/78. -/
theorem cell7_arrivals :
    iter 116 43962130 = 1 ∧ iter 78 395659169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43962130 ↔ P 395659169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 115, value 2. -/
theorem cell7_meet : iter 115 43962130 = iter 115 395659169 := by
  decide +kernel
/-- Cell 8 at j = 298: u = 419 + 298*512 = 152995, B = 88125202, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 88125202 = 1 ∧ iter 136 793126817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88125202 ↔ P 793126817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 22331882. -/
theorem cell8_meet : iter 21 88125202 = iter 21 793126817 := by
  decide +kernel
/-- Cell 9 at j = 298: u = 675 + 298*1024 = 305827, B = 176156434, arrivals 118/175. -/
theorem cell9_arrivals :
    iter 118 176156434 = 1 ∧ iter 175 1585407905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176156434 ↔ P 1585407905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 176156434 ≠ iter k 1585407905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 298: u = 163 + 298*2048 = 610467, B = 351629074, arrivals 146/206. -/
theorem cell10_arrivals :
    iter 146 351629074 = 1 ∧ iter 206 3164661665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351629074 ↔ P 3164661665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 351629074 = iter 205 3164661665 := by
  decide +kernel
/-- Cell 11 at j = 298: u = 1187 + 298*4096 = 1221795, B = 703754002, arrivals 120/204. -/
theorem cell11_arrivals :
    iter 120 703754002 = 1 ∧ iter 204 6333786017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703754002 ↔ P 6333786017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 703754002 = iter 203 6333786017 := by
  decide +kernel
/-- Cell 12 at j = 298: u = 7331 + 298*8192 = 2448547, B = 1410363154, arrivals 113/232. -/
theorem cell12_arrivals :
    iter 113 1410363154 = 1 ∧ iter 232 12693268385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1410363154 ↔ P 12693268385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1410363154 ≠ iter k 12693268385 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 298: u = 3235 + 298*16384 = 4885667, B = 2814144274, arrivals 171/309. -/
theorem cell13_arrivals :
    iter 171 2814144274 = 1 ∧ iter 309 25327298465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2814144274 ↔ P 25327298465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 308, value 2. -/
theorem cell13_meet : iter 308 2814144274 = iter 308 25327298465 := by
  decide +kernel
/-- Cell 14 at j = 298: u = 11427 + 298*32768 = 9776291, B = 5631143698, arrivals 153/137. -/
theorem cell14_arrivals :
    iter 153 5631143698 = 1 ∧ iter 137 50680293281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5631143698 ↔ P 50680293281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 2. -/
theorem cell14_meet : iter 152 5631143698 = iter 152 50680293281 := by
  decide +kernel
/-- Cell 16 at j = 298: u = 27811 + 298*131072 = 39087267, B = 22514265874, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 22514265874 = 1 ∧ iter 155 202628392865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22514265874 ↔ P 202628392865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 5949794. -/
theorem cell16_meet : iter 42 22514265874 = iter 42 202628392865 := by
  decide +kernel
/-- Cell 17 at j = 298: u = 224419 + 298*262144 = 78343331, B = 45125758738, arrivals 126/183. -/
theorem cell17_arrivals :
    iter 126 45125758738 = 1 ∧ iter 183 406131828641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45125758738 ↔ P 406131828641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 45125758738 ≠ iter k 406131828641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 298: u = 93347 + 298*524288 = 156331171, B = 90046754578, arrivals 184/127. -/
theorem cell18_arrivals :
    iter 184 90046754578 = 1 ∧ iter 127 810420791201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90046754578 ↔ P 810420791201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 90046754578 ≠ iter k 810420791201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 298: u = 409824419 + 298*452984832 = 135399304355, B = 77989999308562, arrivals 170/243. -/
theorem cell28_arrivals :
    iter 170 77989999308562 = 1 ∧ iter 243 701909993777057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77989999308562 ↔ P 701909993777057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 77989999308562 ≠ iter k 701909993777057 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 298: [3, 5, 9, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2752786 ≠ iter k 24775073 ∧
    iter k 10987282 ≠ iter k 98885537 ∧
    iter k 176156434 ≠ iter k 1585407905 ∧
    iter k 1410363154 ≠ iter k 12693268385 ∧
    iter k 45125758738 ≠ iter k 406131828641 ∧
    iter k 90046754578 ≠ iter k 810420791201 ∧
    iter k 77989999308562 ≠ iter k 701909993777057 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ298
