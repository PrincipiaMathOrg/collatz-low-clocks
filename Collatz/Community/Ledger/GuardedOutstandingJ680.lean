set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 680.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 680, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 680 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 680.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ680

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










/-- Cell 0 at j = 680: u = 0 + 680*2 = 1360, B = 783442, arrivals 126/145. -/
theorem cell0_arrivals :
    iter 126 783442 = 1 ∧ iter 145 7050977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783442 ↔ P 7050977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 783442 ≠ iter k 7050977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 680: u = 1 + 680*4 = 2721, B = 1567378, arrivals 146/127. -/
theorem cell1_arrivals :
    iter 146 1567378 = 1 ∧ iter 127 14106401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1567378 ↔ P 14106401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1567378 ≠ iter k 14106401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 680: u = 7 + 680*8 = 5447, B = 3137554, arrivals 90/166. -/
theorem cell2_arrivals :
    iter 90 3137554 = 1 ∧ iter 166 28237985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3137554 ↔ P 28237985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 165, value 2. -/
theorem cell2_meet : iter 165 3137554 = iter 165 28237985 := by
  decide +kernel
/-- Cell 3 at j = 680: u = 11 + 680*16 = 10891, B = 6273298, arrivals 129/121. -/
theorem cell3_arrivals :
    iter 129 6273298 = 1 ∧ iter 121 56459681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6273298 ↔ P 56459681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 2. -/
theorem cell3_meet : iter 128 6273298 = iter 128 56459681 := by
  decide +kernel
/-- Cell 4 at j = 680: u = 19 + 680*32 = 21779, B = 12544786, arrivals 92/149. -/
theorem cell4_arrivals :
    iter 92 12544786 = 1 ∧ iter 149 112903073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12544786 ↔ P 112903073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12544786 ≠ iter k 112903073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 680: u = 3 + 680*64 = 43523, B = 25069330, arrivals 120/93. -/
theorem cell5_arrivals :
    iter 120 25069330 = 1 ∧ iter 93 225623969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25069330 ↔ P 225623969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 25069330 ≠ iter k 225623969 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 680: u = 99 + 680*128 = 87139, B = 50192146, arrivals 94/94. -/
theorem cell6_arrivals :
    iter 94 50192146 = 1 ∧ iter 94 451729313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50192146 ↔ P 451729313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 51, value 2099. -/
theorem cell6_meet : iter 51 50192146 = iter 51 451729313 := by
  decide +kernel
/-- Cell 7 at j = 680: u = 35 + 680*256 = 174115, B = 100290322, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 100290322 = 1 ∧ iter 122 902612897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100290322 ↔ P 902612897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10040357. -/
theorem cell7_meet : iter 16 100290322 = iter 16 902612897 := by
  decide +kernel
/-- Cell 8 at j = 680: u = 419 + 680*512 = 348579, B = 200781586, arrivals 199/199. -/
theorem cell8_arrivals :
    iter 199 200781586 = 1 ∧ iter 199 1807034273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200781586 ↔ P 1807034273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 15075623. -/
theorem cell8_meet : iter 18 200781586 = iter 18 1807034273 := by
  decide +kernel
/-- Cell 9 at j = 680: u = 675 + 680*1024 = 696995, B = 401469202, arrivals 200/200. -/
theorem cell9_arrivals :
    iter 200 401469202 = 1 ∧ iter 200 3613222817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401469202 ↔ P 3613222817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 28613432. -/
theorem cell9_meet : iter 26 401469202 = iter 26 3613222817 := by
  decide +kernel
/-- Cell 10 at j = 680: u = 163 + 680*2048 = 1392803, B = 802254610, arrivals 136/98. -/
theorem cell10_arrivals :
    iter 136 802254610 = 1 ∧ iter 98 7220291489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802254610 ↔ P 7220291489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 802254610 = iter 135 7220291489 := by
  decide +kernel
/-- Cell 11 at j = 680: u = 1187 + 680*4096 = 2786467, B = 1605005074, arrivals 99/99. -/
theorem cell11_arrivals :
    iter 99 1605005074 = 1 ∧ iter 99 14445045665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1605005074 ↔ P 14445045665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 14298950. -/
theorem cell11_meet : iter 29 1605005074 = iter 29 14445045665 := by
  decide +kernel
/-- Cell 12 at j = 680: u = 7331 + 680*8192 = 5577891, B = 3212865298, arrivals 100/100. -/
theorem cell12_arrivals :
    iter 100 3212865298 = 1 ∧ iter 100 28915787681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3212865298 ↔ P 28915787681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 78, value 533. -/
theorem cell12_meet : iter 78 3212865298 = iter 78 28915787681 := by
  decide +kernel
/-- Cell 13 at j = 680: u = 3235 + 680*16384 = 11144355, B = 6419148562, arrivals 158/204. -/
theorem cell13_arrivals :
    iter 158 6419148562 = 1 ∧ iter 204 57772337057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6419148562 ↔ P 57772337057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 203, value 2. -/
theorem cell13_meet : iter 203 6419148562 = iter 203 57772337057 := by
  decide +kernel
/-- Cell 14 at j = 680: u = 11427 + 680*32768 = 22293667, B = 12841152274, arrivals 132/205. -/
theorem cell14_arrivals :
    iter 132 12841152274 = 1 ∧ iter 205 115570370465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12841152274 ↔ P 115570370465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12841152274 ≠ iter k 115570370465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 680: u = 27811 + 680*131072 = 89156771, B = 51354300178, arrivals 134/207. -/
theorem cell16_arrivals :
    iter 134 51354300178 = 1 ∧ iter 207 462188701601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51354300178 ↔ P 462188701601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 51354300178 ≠ iter k 462188701601 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 680: u = 224419 + 680*262144 = 178482339, B = 102805827346, arrivals 135/189. -/
theorem cell17_arrivals :
    iter 135 102805827346 = 1 ∧ iter 189 925252446113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102805827346 ↔ P 925252446113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 188, value 2. -/
theorem cell17_meet : iter 188 102805827346 = iter 188 925252446113 := by
  decide +kernel
/-- Cell 18 at j = 680: u = 93347 + 680*524288 = 356609187, B = 205406891794, arrivals 163/144. -/
theorem cell18_arrivals :
    iter 163 205406891794 = 1 ∧ iter 144 1848662026145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205406891794 ↔ P 1848662026145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 205406891794 ≠ iter k 1848662026145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 680: u = 409824419 + 680*452984832 = 308439510179, B = 177661157863186, arrivals 279/214. -/
theorem cell28_arrivals :
    iter 279 177661157863186 = 1 ∧ iter 214 1598950420768673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177661157863186 ↔ P 1598950420768673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 177661157863186 ≠ iter k 1598950420768673 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 680: [0, 1, 4, 5, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 783442 ≠ iter k 7050977 ∧
    iter k 1567378 ≠ iter k 14106401 ∧
    iter k 12544786 ≠ iter k 112903073 ∧
    iter k 25069330 ≠ iter k 225623969 ∧
    iter k 12841152274 ≠ iter k 115570370465 ∧
    iter k 51354300178 ≠ iter k 462188701601 ∧
    iter k 205406891794 ≠ iter k 1848662026145 ∧
    iter k 177661157863186 ≠ iter k 1598950420768673 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ680
