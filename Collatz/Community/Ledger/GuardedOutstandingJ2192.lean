set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2192.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2192, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2192 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2192.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2192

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










/-- Cell 0 at j = 2192: u = 0 + 2192*2 = 4384, B = 2525266, arrivals 72/72. -/
theorem cell0_arrivals :
    iter 72 2525266 = 1 ∧ iter 72 22727393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2525266 ↔ P 22727393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 46, value 10136. -/
theorem cell0_meet : iter 46 2525266 = iter 46 22727393 := by
  decide +kernel
/-- Cell 1 at j = 2192: u = 1 + 2192*4 = 8769, B = 5051026, arrivals 154/73. -/
theorem cell1_arrivals :
    iter 154 5051026 = 1 ∧ iter 73 45459233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5051026 ↔ P 45459233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5051026 ≠ iter k 45459233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2192: u = 7 + 2192*8 = 17543, B = 10104850, arrivals 90/90. -/
theorem cell2_arrivals :
    iter 90 10104850 = 1 ∧ iter 90 90943649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10104850 ↔ P 90943649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 63, value 18272. -/
theorem cell2_meet : iter 63 10104850 = iter 63 90943649 := by
  decide +kernel
/-- Cell 3 at j = 2192: u = 11 + 2192*16 = 35083, B = 20207890, arrivals 118/118. -/
theorem cell3_arrivals :
    iter 118 20207890 = 1 ∧ iter 118 181871009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20207890 ↔ P 181871009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 4614023. -/
theorem cell3_meet : iter 37 20207890 = iter 37 181871009 := by
  decide +kernel
/-- Cell 4 at j = 2192: u = 19 + 2192*32 = 70163, B = 40413970, arrivals 76/76. -/
theorem cell4_arrivals :
    iter 76 40413970 = 1 ∧ iter 76 363725729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40413970 ↔ P 363725729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 45, value 973226. -/
theorem cell4_meet : iter 45 40413970 = iter 45 363725729 := by
  decide +kernel
/-- Cell 5 at j = 2192: u = 3 + 2192*64 = 140291, B = 80807698, arrivals 158/77. -/
theorem cell5_arrivals :
    iter 158 80807698 = 1 ∧ iter 77 727269281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80807698 ↔ P 727269281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 80807698 ≠ iter k 727269281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2192: u = 99 + 2192*128 = 280675, B = 161668882, arrivals 121/140. -/
theorem cell6_arrivals :
    iter 121 161668882 = 1 ∧ iter 140 1455019937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161668882 ↔ P 1455019937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 161668882 ≠ iter k 1455019937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2192: u = 35 + 2192*256 = 561187, B = 323243794, arrivals 206/206. -/
theorem cell7_arrivals :
    iter 206 323243794 = 1 ∧ iter 206 2909194145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323243794 ↔ P 2909194145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32360879. -/
theorem cell7_meet : iter 16 323243794 = iter 16 2909194145 := by
  decide +kernel
/-- Cell 8 at j = 2192: u = 419 + 2192*512 = 1122723, B = 646688530, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 646688530 = 1 ∧ iter 96 5820196769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646688530 ↔ P 5820196769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 48556406. -/
theorem cell8_meet : iter 18 646688530 = iter 18 5820196769 := by
  decide +kernel
/-- Cell 9 at j = 2192: u = 675 + 2192*1024 = 2245283, B = 1293283090, arrivals 113/124. -/
theorem cell9_arrivals :
    iter 113 1293283090 = 1 ∧ iter 124 11639547809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1293283090 ↔ P 11639547809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1293283090 ≠ iter k 11639547809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2192: u = 163 + 2192*2048 = 4489379, B = 2585882386, arrivals 163/255. -/
theorem cell10_arrivals :
    iter 163 2585882386 = 1 ∧ iter 255 23272941473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2585882386 ↔ P 23272941473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 254, value 2. -/
theorem cell10_meet : iter 254 2585882386 = iter 254 23272941473 := by
  decide +kernel
/-- Cell 11 at j = 2192: u = 1187 + 2192*4096 = 8979619, B = 5172260626, arrivals 164/256. -/
theorem cell11_arrivals :
    iter 164 5172260626 = 1 ∧ iter 256 46550345633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5172260626 ↔ P 46550345633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 255, value 2. -/
theorem cell11_meet : iter 255 5172260626 = iter 255 46550345633 := by
  decide +kernel
/-- Cell 12 at j = 2192: u = 7331 + 2192*8192 = 17964195, B = 10347376402, arrivals 100/127. -/
theorem cell12_arrivals :
    iter 100 10347376402 = 1 ∧ iter 127 93126387617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10347376402 ↔ P 93126387617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10347376402 ≠ iter k 93126387617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2192: u = 3235 + 2192*16384 = 35916963, B = 20688170770, arrivals 166/258. -/
theorem cell13_arrivals :
    iter 166 20688170770 = 1 ∧ iter 258 186193536929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20688170770 ↔ P 186193536929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 257, value 2. -/
theorem cell13_meet : iter 257 20688170770 = iter 257 186193536929 := by
  decide +kernel
/-- Cell 14 at j = 2192: u = 11427 + 2192*32768 = 71838883, B = 41379196690, arrivals 86/86. -/
theorem cell14_arrivals :
    iter 86 41379196690 = 1 ∧ iter 86 372412770209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41379196690 ↔ P 372412770209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 155522612. -/
theorem cell14_meet : iter 35 41379196690 = iter 35 372412770209 := by
  decide +kernel
/-- Cell 16 at j = 2192: u = 27811 + 2192*131072 = 287337635, B = 165506477842, arrivals 172/188. -/
theorem cell16_arrivals :
    iter 172 165506477842 = 1 ∧ iter 188 1489558300577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165506477842 ↔ P 1489558300577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 187, value 2. -/
theorem cell16_meet : iter 187 165506477842 = iter 187 1489558300577 := by
  decide +kernel
/-- Cell 17 at j = 2192: u = 224419 + 2192*262144 = 574844067, B = 331110182674, arrivals 105/170. -/
theorem cell17_arrivals :
    iter 105 331110182674 = 1 ∧ iter 170 2979991644065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331110182674 ↔ P 2979991644065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 331110182674 ≠ iter k 2979991644065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2192: u = 93347 + 2192*524288 = 1149332643, B = 662015602450, arrivals 179/198. -/
theorem cell18_arrivals :
    iter 179 662015602450 = 1 ∧ iter 198 5958140422049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662015602450 ↔ P 5958140422049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 662015602450 ≠ iter k 5958140422049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2192: u = 409824419 + 2192*452984832 = 993352576163, B = 572171083869970, arrivals 268/268. -/
theorem cell28_arrivals :
    iter 268 572171083869970 = 1 ∧ iter 268 5149539754829729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572171083869970 ↔ P 5149539754829729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 134, value 2435771. -/
theorem cell28_meet : iter 134 572171083869970 = iter 134 5149539754829729 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2192: [1, 5, 6, 9, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5051026 ≠ iter k 45459233 ∧
    iter k 80807698 ≠ iter k 727269281 ∧
    iter k 161668882 ≠ iter k 1455019937 ∧
    iter k 1293283090 ≠ iter k 11639547809 ∧
    iter k 10347376402 ≠ iter k 93126387617 ∧
    iter k 331110182674 ≠ iter k 2979991644065 ∧
    iter k 662015602450 ≠ iter k 5958140422049 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2192
