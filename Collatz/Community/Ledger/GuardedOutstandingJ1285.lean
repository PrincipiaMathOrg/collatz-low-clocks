set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1285.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1285, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1285 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1285.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1285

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










/-- Cell 0 at j = 1285: u = 0 + 1285*2 = 2570, B = 1480402, arrivals 111/81. -/
theorem cell0_arrivals :
    iter 111 1480402 = 1 ∧ iter 81 13323617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1480402 ↔ P 13323617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 1480402 = iter 110 13323617 := by
  decide +kernel
/-- Cell 1 at j = 1285: u = 1 + 1285*4 = 5141, B = 2961298, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 2961298 = 1 ∧ iter 112 26651681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2961298 ↔ P 26651681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 47, value 1982. -/
theorem cell1_meet : iter 47 2961298 = iter 47 26651681 := by
  decide +kernel
/-- Cell 2 at j = 1285: u = 7 + 1285*8 = 10287, B = 5925394, arrivals 83/213. -/
theorem cell2_arrivals :
    iter 83 5925394 = 1 ∧ iter 213 53328545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5925394 ↔ P 53328545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 5925394 = iter 212 53328545 := by
  decide +kernel
/-- Cell 3 at j = 1285: u = 11 + 1285*16 = 20571, B = 11848978, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 11848978 = 1 ∧ iter 87 106640801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11848978 ↔ P 106640801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 801614. -/
theorem cell3_meet : iter 34 11848978 = iter 34 106640801 := by
  decide +kernel
/-- Cell 4 at j = 1285: u = 19 + 1285*32 = 41139, B = 23696146, arrivals 131/99. -/
theorem cell4_arrivals :
    iter 131 23696146 = 1 ∧ iter 99 213265313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23696146 ↔ P 213265313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 23696146 = iter 130 213265313 := by
  decide +kernel
/-- Cell 5 at j = 1285: u = 3 + 1285*64 = 82243, B = 47372050, arrivals 105/154. -/
theorem cell5_arrivals :
    iter 105 47372050 = 1 ∧ iter 154 426348449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47372050 ↔ P 426348449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 47372050 ≠ iter k 426348449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1285: u = 99 + 1285*128 = 164579, B = 94797586, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 94797586 = 1 ∧ iter 90 853178273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94797586 ↔ P 853178273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 30403775. -/
theorem cell6_meet : iter 27 94797586 = iter 27 853178273 := by
  decide +kernel
/-- Cell 7 at j = 1285: u = 35 + 1285*256 = 328995, B = 189501202, arrivals 88/156. -/
theorem cell7_arrivals :
    iter 88 189501202 = 1 ∧ iter 156 1705510817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189501202 ↔ P 1705510817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 155, value 2. -/
theorem cell7_meet : iter 155 189501202 = iter 155 1705510817 := by
  decide +kernel
/-- Cell 8 at j = 1285: u = 419 + 1285*512 = 658339, B = 379203346, arrivals 192/119. -/
theorem cell8_arrivals :
    iter 192 379203346 = 1 ∧ iter 119 3412830113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379203346 ↔ P 3412830113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 379203346 ≠ iter k 3412830113 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1285: u = 675 + 1285*1024 = 1316515, B = 758312722, arrivals 120/193. -/
theorem cell9_arrivals :
    iter 120 758312722 = 1 ∧ iter 193 6824814497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758312722 ↔ P 6824814497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 758312722 ≠ iter k 6824814497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1285: u = 163 + 1285*2048 = 2631843, B = 1515941650, arrivals 91/232. -/
theorem cell10_arrivals :
    iter 91 1515941650 = 1 ∧ iter 232 13643474849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1515941650 ↔ P 13643474849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1515941650 ≠ iter k 13643474849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1285: u = 1187 + 1285*4096 = 5264547, B = 3032379154, arrivals 222/222. -/
theorem cell11_arrivals :
    iter 222 3032379154 = 1 ∧ iter 222 27291412385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3032379154 ↔ P 27291412385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 25643513. -/
theorem cell11_meet : iter 37 3032379154 = iter 37 27291412385 := by
  decide +kernel
/-- Cell 12 at j = 1285: u = 7331 + 1285*8192 = 10534051, B = 6067613458, arrivals 107/177. -/
theorem cell12_arrivals :
    iter 107 6067613458 = 1 ∧ iter 177 54608521121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6067613458 ↔ P 54608521121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 6067613458 = iter 176 54608521121 := by
  decide +kernel
/-- Cell 13 at j = 1285: u = 3235 + 1285*16384 = 21056675, B = 12128644882, arrivals 94/124. -/
theorem cell13_arrivals :
    iter 94 12128644882 = 1 ∧ iter 124 109157803937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12128644882 ↔ P 109157803937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 123, value 2. -/
theorem cell13_meet : iter 123 12128644882 = iter 123 109157803937 := by
  decide +kernel
/-- Cell 14 at j = 1285: u = 11427 + 1285*32768 = 42118307, B = 24260144914, arrivals 225/225. -/
theorem cell14_arrivals :
    iter 225 24260144914 = 1 ∧ iter 225 218341304225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24260144914 ↔ P 218341304225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 52, value 13692611. -/
theorem cell14_meet : iter 52 24260144914 = iter 52 218341304225 := by
  decide +kernel
/-- Cell 16 at j = 1285: u = 27811 + 1285*131072 = 168455331, B = 97030270738, arrivals 227/165. -/
theorem cell16_arrivals :
    iter 227 97030270738 = 1 ∧ iter 165 873272436641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97030270738 ↔ P 873272436641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 97030270738 = iter 226 873272436641 := by
  decide +kernel
/-- Cell 17 at j = 1285: u = 224419 + 1285*262144 = 337079459, B = 194157768466, arrivals 144/166. -/
theorem cell17_arrivals :
    iter 144 194157768466 = 1 ∧ iter 166 1747419916193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194157768466 ↔ P 1747419916193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 194157768466 = iter 165 1747419916193 := by
  decide +kernel
/-- Cell 18 at j = 1285: u = 93347 + 1285*524288 = 673803427, B = 388110774034, arrivals 99/183. -/
theorem cell18_arrivals :
    iter 99 388110774034 = 1 ∧ iter 183 3492996966305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388110774034 ↔ P 3492996966305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 388110774034 = iter 182 3492996966305 := by
  decide +kernel
/-- Cell 28 at j = 1285: u = 409824419 + 1285*452984832 = 582495333539, B = 335517312118546, arrivals 283/283. -/
theorem cell28_arrivals :
    iter 283 335517312118546 = 1 ∧ iter 283 3019655809066913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335517312118546 ↔ P 3019655809066913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 16624945406. -/
theorem cell28_meet : iter 46 335517312118546 = iter 46 3019655809066913 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1285: [5, 8, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 47372050 ≠ iter k 426348449 ∧
    iter k 379203346 ≠ iter k 3412830113 ∧
    iter k 758312722 ≠ iter k 6824814497 ∧
    iter k 1515941650 ≠ iter k 13643474849 :=
  ⟨cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1285
