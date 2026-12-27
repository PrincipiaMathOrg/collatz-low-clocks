set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1158.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1158, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1158 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1158.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1158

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










/-- Cell 0 at j = 1158: u = 0 + 1158*2 = 2316, B = 1334098, arrivals 95/195. -/
theorem cell0_arrivals :
    iter 95 1334098 = 1 ∧ iter 195 12006881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1334098 ↔ P 12006881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 194, value 2. -/
theorem cell0_meet : iter 194 1334098 = iter 194 12006881 := by
  decide +kernel
/-- Cell 1 at j = 1158: u = 1 + 1158*4 = 4633, B = 2668690, arrivals 104/69. -/
theorem cell1_arrivals :
    iter 104 2668690 = 1 ∧ iter 69 24018209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2668690 ↔ P 24018209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2668690 ≠ iter k 24018209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1158: u = 7 + 1158*8 = 9271, B = 5340178, arrivals 67/113. -/
theorem cell2_arrivals :
    iter 67 5340178 = 1 ∧ iter 113 48061601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5340178 ↔ P 48061601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 5340178 = iter 112 48061601 := by
  decide +kernel
/-- Cell 3 at j = 1158: u = 11 + 1158*16 = 18539, B = 10678546, arrivals 171/171. -/
theorem cell3_arrivals :
    iter 171 10678546 = 1 ∧ iter 171 96106913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10678546 ↔ P 96106913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 93, value 776. -/
theorem cell3_meet : iter 93 10678546 = iter 93 96106913 := by
  decide +kernel
/-- Cell 4 at j = 1158: u = 19 + 1158*32 = 37075, B = 21355282, arrivals 210/153. -/
theorem cell4_arrivals :
    iter 210 21355282 = 1 ∧ iter 153 192197537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21355282 ↔ P 192197537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21355282 ≠ iter k 192197537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1158: u = 3 + 1158*64 = 74115, B = 42690322, arrivals 200/184. -/
theorem cell5_arrivals :
    iter 200 42690322 = 1 ∧ iter 184 384212897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42690322 ↔ P 384212897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 42690322 = iter 199 384212897 := by
  decide +kernel
/-- Cell 6 at j = 1158: u = 99 + 1158*128 = 148323, B = 85434130, arrivals 174/101. -/
theorem cell6_arrivals :
    iter 174 85434130 = 1 ∧ iter 101 768907169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85434130 ↔ P 768907169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 85434130 ≠ iter k 768907169 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1158: u = 35 + 1158*256 = 296483, B = 170774290, arrivals 175/110. -/
theorem cell7_arrivals :
    iter 175 170774290 = 1 ∧ iter 110 1536968609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170774290 ↔ P 1536968609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 170774290 ≠ iter k 1536968609 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1158: u = 419 + 1158*512 = 593315, B = 341749522, arrivals 103/176. -/
theorem cell8_arrivals :
    iter 103 341749522 = 1 ∧ iter 176 3075745697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341749522 ↔ P 3075745697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 341749522 ≠ iter k 3075745697 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1158: u = 675 + 1158*1024 = 1186467, B = 683405074, arrivals 120/104. -/
theorem cell9_arrivals :
    iter 120 683405074 = 1 ∧ iter 104 6150645665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683405074 ↔ P 6150645665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 119, value 2. -/
theorem cell9_meet : iter 119 683405074 = iter 119 6150645665 := by
  decide +kernel
/-- Cell 10 at j = 1158: u = 163 + 1158*2048 = 2371747, B = 1366126354, arrivals 140/89. -/
theorem cell10_arrivals :
    iter 140 1366126354 = 1 ∧ iter 89 12295137185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1366126354 ↔ P 12295137185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1366126354 ≠ iter k 12295137185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1158: u = 1187 + 1158*4096 = 4744355, B = 2732748562, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 2732748562 = 1 ∧ iter 122 24594737057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2732748562 ↔ P 24594737057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 80, value 1019. -/
theorem cell11_meet : iter 80 2732748562 = iter 80 24594737057 := by
  decide +kernel
/-- Cell 12 at j = 1158: u = 7331 + 1158*8192 = 9493667, B = 5468352274, arrivals 77/123. -/
theorem cell12_arrivals :
    iter 77 5468352274 = 1 ∧ iter 123 49215170465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5468352274 ↔ P 49215170465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 2. -/
theorem cell12_meet : iter 122 5468352274 = iter 122 49215170465 := by
  decide +kernel
/-- Cell 13 at j = 1158: u = 3235 + 1158*16384 = 18975907, B = 10930122514, arrivals 92/146. -/
theorem cell13_arrivals :
    iter 92 10930122514 = 1 ∧ iter 146 98371102625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10930122514 ↔ P 98371102625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 10930122514 = iter 145 98371102625 := by
  decide +kernel
/-- Cell 14 at j = 1158: u = 11427 + 1158*32768 = 37956771, B = 21863100178, arrivals 209/247. -/
theorem cell14_arrivals :
    iter 209 21863100178 = 1 ∧ iter 247 196767901601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21863100178 ↔ P 196767901601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 21863100178 = iter 246 196767901601 := by
  decide +kernel
/-- Cell 16 at j = 1158: u = 27811 + 1158*131072 = 151809187, B = 87442091794, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 87442091794 = 1 ∧ iter 195 786978826145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87442091794 ↔ P 786978826145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 1776707318. -/
theorem cell16_meet : iter 50 87442091794 = iter 50 786978826145 := by
  decide +kernel
/-- Cell 17 at j = 1158: u = 224419 + 1158*262144 = 303787171, B = 174981410578, arrivals 223/212. -/
theorem cell17_arrivals :
    iter 223 174981410578 = 1 ∧ iter 212 1574832695201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174981410578 ↔ P 1574832695201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 174981410578 ≠ iter k 1574832695201 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1158: u = 93347 + 1158*524288 = 607218851, B = 349758058258, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 349758058258 = 1 ∧ iter 151 3147822524321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349758058258 ↔ P 3147822524321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 87, value 82439. -/
theorem cell18_meet : iter 87 349758058258 = iter 87 3147822524321 := by
  decide +kernel
/-- Cell 28 at j = 1158: u = 409824419 + 1158*452984832 = 524966259875, B = 302380565688082, arrivals 199/156. -/
theorem cell28_arrivals :
    iter 199 302380565688082 = 1 ∧ iter 156 2721425091192737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302380565688082 ↔ P 2721425091192737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 302380565688082 ≠ iter k 2721425091192737 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1158: [1, 4, 6, 7, 8, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2668690 ≠ iter k 24018209 ∧
    iter k 21355282 ≠ iter k 192197537 ∧
    iter k 85434130 ≠ iter k 768907169 ∧
    iter k 170774290 ≠ iter k 1536968609 ∧
    iter k 341749522 ≠ iter k 3075745697 ∧
    iter k 1366126354 ≠ iter k 12295137185 ∧
    iter k 174981410578 ≠ iter k 1574832695201 ∧
    iter k 302380565688082 ≠ iter k 2721425091192737 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1158
