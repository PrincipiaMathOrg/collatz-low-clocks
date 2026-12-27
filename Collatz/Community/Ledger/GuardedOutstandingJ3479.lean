set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3479.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3479, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3479 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3479.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3479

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










/-- Cell 0 at j = 3479: u = 0 + 3479*2 = 6958, B = 4007890, arrivals 141/111. -/
theorem cell0_arrivals :
    iter 141 4007890 = 1 ∧ iter 111 36071009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4007890 ↔ P 36071009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 4007890 = iter 140 36071009 := by
  decide +kernel
/-- Cell 1 at j = 3479: u = 1 + 3479*4 = 13917, B = 8016274, arrivals 80/142. -/
theorem cell1_arrivals :
    iter 80 8016274 = 1 ∧ iter 142 72146465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8016274 ↔ P 72146465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 8016274 = iter 141 72146465 := by
  decide +kernel
/-- Cell 2 at j = 3479: u = 7 + 3479*8 = 27839, B = 16035346, arrivals 113/97. -/
theorem cell2_arrivals :
    iter 113 16035346 = 1 ∧ iter 97 144318113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16035346 ↔ P 144318113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 16035346 = iter 112 144318113 := by
  decide +kernel
/-- Cell 3 at j = 3479: u = 11 + 3479*16 = 55675, B = 32068882, arrivals 82/190. -/
theorem cell3_arrivals :
    iter 82 32068882 = 1 ∧ iter 190 288619937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32068882 ↔ P 288619937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 189, value 2. -/
theorem cell3_meet : iter 189 32068882 = iter 189 288619937 := by
  decide +kernel
/-- Cell 4 at j = 3479: u = 19 + 3479*32 = 111347, B = 64135954, arrivals 88/115. -/
theorem cell4_arrivals :
    iter 88 64135954 = 1 ∧ iter 115 577223585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64135954 ↔ P 577223585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64135954 ≠ iter k 577223585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3479: u = 3 + 3479*64 = 222659, B = 128251666, arrivals 84/211. -/
theorem cell5_arrivals :
    iter 84 128251666 = 1 ∧ iter 211 1154264993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128251666 ↔ P 1154264993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 128251666 ≠ iter k 1154264993 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3479: u = 99 + 3479*128 = 445411, B = 256556818, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 256556818 = 1 ∧ iter 117 2309011361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256556818 ↔ P 2309011361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 79, value 1721. -/
theorem cell6_meet : iter 79 256556818 = iter 79 2309011361 := by
  decide +kernel
/-- Cell 7 at j = 3479: u = 35 + 3479*256 = 890659, B = 513019666, arrivals 213/118. -/
theorem cell7_arrivals :
    iter 213 513019666 = 1 ∧ iter 118 4617176993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513019666 ↔ P 4617176993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 513019666 ≠ iter k 4617176993 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3479: u = 419 + 3479*512 = 1781667, B = 1026240274, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1026240274 = 1 ∧ iter 119 9236162465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026240274 ↔ P 9236162465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 97, value 173. -/
theorem cell8_meet : iter 97 1026240274 = iter 97 9236162465 := by
  decide +kernel
/-- Cell 9 at j = 3479: u = 675 + 3479*1024 = 3563171, B = 2052386578, arrivals 88/177. -/
theorem cell9_arrivals :
    iter 88 2052386578 = 1 ∧ iter 177 18471479201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2052386578 ↔ P 18471479201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2052386578 ≠ iter k 18471479201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3479: u = 163 + 3479*2048 = 7125155, B = 4104089362, arrivals 121/205. -/
theorem cell10_arrivals :
    iter 121 4104089362 = 1 ∧ iter 205 36936804257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4104089362 ↔ P 36936804257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 4104089362 = iter 204 36936804257 := by
  decide +kernel
/-- Cell 11 at j = 3479: u = 1187 + 3479*4096 = 14251171, B = 8208674578, arrivals 190/198. -/
theorem cell11_arrivals :
    iter 190 8208674578 = 1 ∧ iter 198 73878071201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8208674578 ↔ P 73878071201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 8208674578 = iter 197 73878071201 := by
  decide +kernel
/-- Cell 12 at j = 3479: u = 7331 + 3479*8192 = 28507299, B = 16420204306, arrivals 161/264. -/
theorem cell12_arrivals :
    iter 161 16420204306 = 1 ∧ iter 264 147781838753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16420204306 ↔ P 147781838753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16420204306 ≠ iter k 147781838753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3479: u = 3235 + 3479*16384 = 57003171, B = 32833826578, arrivals 97/208. -/
theorem cell13_arrivals :
    iter 97 32833826578 = 1 ∧ iter 208 295504439201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32833826578 ↔ P 295504439201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32833826578 ≠ iter k 295504439201 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3479: u = 11427 + 3479*32768 = 114011299, B = 65670508306, arrivals 247/163. -/
theorem cell14_arrivals :
    iter 247 65670508306 = 1 ∧ iter 163 591034574753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65670508306 ↔ P 591034574753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 65670508306 = iter 246 591034574753 := by
  decide +kernel
/-- Cell 16 at j = 3479: u = 27811 + 3479*131072 = 456027299, B = 262671724306, arrivals 211/184. -/
theorem cell16_arrivals :
    iter 211 262671724306 = 1 ∧ iter 184 2364045518753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262671724306 ↔ P 2364045518753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 262671724306 ≠ iter k 2364045518753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3479: u = 224419 + 3479*262144 = 912223395, B = 525440675602, arrivals 269/196. -/
theorem cell17_arrivals :
    iter 269 525440675602 = 1 ∧ iter 196 4728966080417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525440675602 ↔ P 4728966080417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 525440675602 ≠ iter k 4728966080417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3479: u = 93347 + 3479*524288 = 1824091299, B = 1050676588306, arrivals 102/224. -/
theorem cell18_arrivals :
    iter 102 1050676588306 = 1 ∧ iter 224 9456089294753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050676588306 ↔ P 9456089294753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1050676588306 = iter 223 9456089294753 := by
  decide +kernel
/-- Cell 28 at j = 3479: u = 409824419 + 3479*452984832 = 1576344054947, B = 907974175649554, arrivals 275/172. -/
theorem cell28_arrivals :
    iter 275 907974175649554 = 1 ∧ iter 172 8171767580845985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907974175649554 ↔ P 8171767580845985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 907974175649554 ≠ iter k 8171767580845985 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3479: [4, 5, 7, 9, 12, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 64135954 ≠ iter k 577223585 ∧
    iter k 128251666 ≠ iter k 1154264993 ∧
    iter k 513019666 ≠ iter k 4617176993 ∧
    iter k 2052386578 ≠ iter k 18471479201 ∧
    iter k 16420204306 ≠ iter k 147781838753 ∧
    iter k 32833826578 ≠ iter k 295504439201 ∧
    iter k 262671724306 ≠ iter k 2364045518753 ∧
    iter k 525440675602 ≠ iter k 4728966080417 ∧
    iter k 907974175649554 ≠ iter k 8171767580845985 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3479
