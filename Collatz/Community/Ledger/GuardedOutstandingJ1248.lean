set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1248.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1248, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1248 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1248.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1248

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










/-- Cell 0 at j = 1248: u = 0 + 1248*2 = 2496, B = 1437778, arrivals 138/165. -/
theorem cell0_arrivals :
    iter 138 1437778 = 1 ∧ iter 165 12940001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1437778 ↔ P 12940001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1437778 ≠ iter k 12940001 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1248: u = 1 + 1248*4 = 4993, B = 2876050, arrivals 139/139. -/
theorem cell1_arrivals :
    iter 139 2876050 = 1 ∧ iter 139 25884449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2876050 ↔ P 25884449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 64, value 290. -/
theorem cell1_meet : iter 64 2876050 = iter 64 25884449 := by
  decide +kernel
/-- Cell 2 at j = 1248: u = 7 + 1248*8 = 9991, B = 5754898, arrivals 159/86. -/
theorem cell2_arrivals :
    iter 159 5754898 = 1 ∧ iter 86 51794081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5754898 ↔ P 51794081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5754898 ≠ iter k 51794081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1248: u = 11 + 1248*16 = 19979, B = 11507986, arrivals 141/141. -/
theorem cell3_arrivals :
    iter 141 11507986 = 1 ∧ iter 141 103571873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11507986 ↔ P 103571873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 1230293. -/
theorem cell3_meet : iter 27 11507986 = iter 27 103571873 := by
  decide +kernel
/-- Cell 4 at j = 1248: u = 19 + 1248*32 = 39955, B = 23014162, arrivals 85/142. -/
theorem cell4_arrivals :
    iter 85 23014162 = 1 ∧ iter 142 207127457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23014162 ↔ P 207127457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23014162 ≠ iter k 207127457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1248: u = 3 + 1248*64 = 79875, B = 46008082, arrivals 124/200. -/
theorem cell5_arrivals :
    iter 124 46008082 = 1 ∧ iter 200 414072737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46008082 ↔ P 414072737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 46008082 = iter 199 414072737 := by
  decide +kernel
/-- Cell 6 at j = 1248: u = 99 + 1248*128 = 159843, B = 92069650, arrivals 163/247. -/
theorem cell6_arrivals :
    iter 163 92069650 = 1 ∧ iter 247 828626849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92069650 ↔ P 828626849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 246, value 2. -/
theorem cell6_meet : iter 246 92069650 = iter 246 828626849 := by
  decide +kernel
/-- Cell 7 at j = 1248: u = 35 + 1248*256 = 319523, B = 184045330, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 184045330 = 1 ∧ iter 145 1656407969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184045330 ↔ P 1656407969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18425315. -/
theorem cell7_meet : iter 16 184045330 = iter 16 1656407969 := by
  decide +kernel
/-- Cell 8 at j = 1248: u = 419 + 1248*512 = 639395, B = 368291602, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 368291602 = 1 ∧ iter 89 3314624417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368291602 ↔ P 3314624417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 27653060. -/
theorem cell8_meet : iter 18 368291602 = iter 18 3314624417 := by
  decide +kernel
/-- Cell 9 at j = 1248: u = 675 + 1248*1024 = 1278627, B = 736489234, arrivals 93/185. -/
theorem cell9_arrivals :
    iter 93 736489234 = 1 ∧ iter 185 6628403105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736489234 ↔ P 6628403105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 736489234 = iter 184 6628403105 := by
  decide +kernel
/-- Cell 10 at j = 1248: u = 163 + 1248*2048 = 2556067, B = 1472294674, arrivals 148/213. -/
theorem cell10_arrivals :
    iter 148 1472294674 = 1 ∧ iter 213 13250652065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1472294674 ↔ P 13250652065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1472294674 ≠ iter k 13250652065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1248: u = 1187 + 1248*4096 = 5112995, B = 2945085202, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 2945085202 = 1 ∧ iter 168 26505766817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2945085202 ↔ P 26505766817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 1639856. -/
theorem cell11_meet : iter 33 2945085202 = iter 33 26505766817 := by
  decide +kernel
/-- Cell 12 at j = 1248: u = 7331 + 1248*8192 = 10230947, B = 5893025554, arrivals 85/188. -/
theorem cell12_arrivals :
    iter 85 5893025554 = 1 ∧ iter 188 53037229985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5893025554 ↔ P 53037229985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5893025554 ≠ iter k 53037229985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1248: u = 3235 + 1248*16384 = 20450467, B = 11779469074, arrivals 97/216. -/
theorem cell13_arrivals :
    iter 97 11779469074 = 1 ∧ iter 216 106015221665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11779469074 ↔ P 106015221665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11779469074 ≠ iter k 106015221665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1248: u = 11427 + 1248*32768 = 40905891, B = 23561793298, arrivals 171/171. -/
theorem cell14_arrivals :
    iter 171 23561793298 = 1 ∧ iter 171 212056139681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23561793298 ↔ P 212056139681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 74719442. -/
theorem cell14_meet : iter 40 23561793298 = iter 40 212056139681 := by
  decide +kernel
/-- Cell 16 at j = 1248: u = 27811 + 1248*131072 = 163605667, B = 94236864274, arrivals 219/173. -/
theorem cell16_arrivals :
    iter 219 94236864274 = 1 ∧ iter 173 848131778465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94236864274 ↔ P 848131778465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 94236864274 = iter 218 848131778465 := by
  decide +kernel
/-- Cell 17 at j = 1248: u = 224419 + 1248*262144 = 327380131, B = 188570955538, arrivals 174/220. -/
theorem cell17_arrivals :
    iter 174 188570955538 = 1 ∧ iter 220 1697138599841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188570955538 ↔ P 1697138599841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 188570955538 = iter 219 1697138599841 := by
  decide +kernel
/-- Cell 18 at j = 1248: u = 93347 + 1248*524288 = 654404771, B = 376937148178, arrivals 102/183. -/
theorem cell18_arrivals :
    iter 102 376937148178 = 1 ∧ iter 183 3392434333601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376937148178 ↔ P 3392434333601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 376937148178 ≠ iter k 3392434333601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1248: u = 409824419 + 1248*452984832 = 565734894755, B = 325863299378962, arrivals 218/291. -/
theorem cell28_arrivals :
    iter 218 325863299378962 = 1 ∧ iter 291 2932769694410657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325863299378962 ↔ P 2932769694410657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 325863299378962 ≠ iter k 2932769694410657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1248: [0, 2, 4, 10, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1437778 ≠ iter k 12940001 ∧
    iter k 5754898 ≠ iter k 51794081 ∧
    iter k 23014162 ≠ iter k 207127457 ∧
    iter k 1472294674 ≠ iter k 13250652065 ∧
    iter k 5893025554 ≠ iter k 53037229985 ∧
    iter k 11779469074 ≠ iter k 106015221665 ∧
    iter k 376937148178 ≠ iter k 3392434333601 ∧
    iter k 325863299378962 ≠ iter k 2932769694410657 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1248
