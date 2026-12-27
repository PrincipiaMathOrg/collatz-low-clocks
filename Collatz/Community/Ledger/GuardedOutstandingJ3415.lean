set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3415.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3415, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3415 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3415.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3415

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










/-- Cell 0 at j = 3415: u = 0 + 3415*2 = 6830, B = 3934162, arrivals 114/76. -/
theorem cell0_arrivals :
    iter 114 3934162 = 1 ∧ iter 76 35407457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3934162 ↔ P 35407457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 3934162 = iter 113 35407457 := by
  decide +kernel
/-- Cell 1 at j = 3415: u = 1 + 3415*4 = 13661, B = 7868818, arrivals 123/123. -/
theorem cell1_arrivals :
    iter 123 7868818 = 1 ∧ iter 123 70819361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7868818 ↔ P 70819361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 20. -/
theorem cell1_meet : iter 117 7868818 = iter 117 70819361 := by
  decide +kernel
/-- Cell 2 at j = 3415: u = 7 + 3415*8 = 27327, B = 15740434, arrivals 78/100. -/
theorem cell2_arrivals :
    iter 78 15740434 = 1 ∧ iter 100 141663905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15740434 ↔ P 141663905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 15740434 = iter 99 141663905 := by
  decide +kernel
/-- Cell 3 at j = 3415: u = 11 + 3415*16 = 54651, B = 31479058, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 31479058 = 1 ∧ iter 163 283311521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31479058 ↔ P 283311521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 84, value 43274. -/
theorem cell3_meet : iter 84 31479058 = iter 84 283311521 := by
  decide +kernel
/-- Cell 4 at j = 3415: u = 19 + 3415*32 = 109299, B = 62956306, arrivals 88/80. -/
theorem cell4_arrivals :
    iter 88 62956306 = 1 ∧ iter 80 566606753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62956306 ↔ P 566606753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 87, value 2. -/
theorem cell4_meet : iter 87 62956306 = iter 87 566606753 := by
  decide +kernel
/-- Cell 5 at j = 3415: u = 3 + 3415*64 = 218563, B = 125892370, arrivals 187/187. -/
theorem cell5_arrivals :
    iter 187 125892370 = 1 ∧ iter 187 1133031329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125892370 ↔ P 1133031329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 13458863. -/
theorem cell5_meet : iter 27 125892370 = iter 27 1133031329 := by
  decide +kernel
/-- Cell 6 at j = 3415: u = 99 + 3415*128 = 437219, B = 251838226, arrivals 185/104. -/
theorem cell6_arrivals :
    iter 185 251838226 = 1 ∧ iter 104 2266544033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251838226 ↔ P 2266544033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 251838226 ≠ iter k 2266544033 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3415: u = 35 + 3415*256 = 874275, B = 503582482, arrivals 167/91. -/
theorem cell7_arrivals :
    iter 167 503582482 = 1 ∧ iter 91 4532242337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503582482 ↔ P 4532242337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 503582482 = iter 166 4532242337 := by
  decide +kernel
/-- Cell 8 at j = 3415: u = 419 + 3415*512 = 1748899, B = 1007365906, arrivals 187/168. -/
theorem cell8_arrivals :
    iter 187 1007365906 = 1 ∧ iter 168 9066293153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007365906 ↔ P 9066293153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1007365906 ≠ iter k 9066293153 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3415: u = 675 + 3415*1024 = 3497635, B = 2014637842, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 2014637842 = 1 ∧ iter 112 18131740577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2014637842 ↔ P 18131740577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 15954095. -/
theorem cell9_meet : iter 26 2014637842 = iter 26 18131740577 := by
  decide +kernel
/-- Cell 10 at j = 3415: u = 163 + 3415*2048 = 6994083, B = 4028591890, arrivals 113/108. -/
theorem cell10_arrivals :
    iter 113 4028591890 = 1 ∧ iter 108 36257327009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4028591890 ↔ P 36257327009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4028591890 ≠ iter k 36257327009 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3415: u = 1187 + 3415*4096 = 13989027, B = 8057679634, arrivals 171/133. -/
theorem cell11_arrivals :
    iter 171 8057679634 = 1 ∧ iter 133 72519116705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8057679634 ↔ P 72519116705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 2. -/
theorem cell11_meet : iter 170 8057679634 = iter 170 72519116705 := by
  decide +kernel
/-- Cell 12 at j = 3415: u = 7331 + 3415*8192 = 27983011, B = 16118214418, arrivals 199/199. -/
theorem cell12_arrivals :
    iter 199 16118214418 = 1 ∧ iter 199 145063929761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16118214418 ↔ P 145063929761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 38, value 68152367. -/
theorem cell12_meet : iter 38 16118214418 = iter 38 145063929761 := by
  decide +kernel
/-- Cell 13 at j = 3415: u = 3235 + 3415*16384 = 55954595, B = 32229846802, arrivals 200/195. -/
theorem cell13_arrivals :
    iter 200 32229846802 = 1 ∧ iter 195 290068621217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32229846802 ↔ P 290068621217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32229846802 ≠ iter k 290068621217 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3415: u = 11427 + 3415*32768 = 111914147, B = 64462548754, arrivals 117/136. -/
theorem cell14_arrivals :
    iter 117 64462548754 = 1 ∧ iter 136 580162938785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64462548754 ↔ P 580162938785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64462548754 ≠ iter k 580162938785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3415: u = 27811 + 3415*131072 = 447638691, B = 257839886098, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 257839886098 = 1 ∧ iter 203 2320558974881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257839886098 ↔ P 2320558974881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 16169645. -/
theorem cell16_meet : iter 52 257839886098 = iter 52 2320558974881 := by
  decide +kernel
/-- Cell 17 at j = 3415: u = 224419 + 3415*262144 = 895446179, B = 515776999186, arrivals 93/215. -/
theorem cell17_arrivals :
    iter 93 515776999186 = 1 ∧ iter 215 4641992992673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515776999186 ↔ P 4641992992673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 515776999186 = iter 214 4641992992673 := by
  decide +kernel
/-- Cell 18 at j = 3415: u = 93347 + 3415*524288 = 1790536867, B = 1031349235474, arrivals 300/178. -/
theorem cell18_arrivals :
    iter 300 1031349235474 = 1 ∧ iter 178 9282143119265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031349235474 ↔ P 9282143119265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 299, value 2. -/
theorem cell18_meet : iter 299 1031349235474 = iter 299 9282143119265 := by
  decide +kernel
/-- Cell 28 at j = 3415: u = 409824419 + 3415*452984832 = 1547353025699, B = 891275342802706, arrivals 340/121. -/
theorem cell28_arrivals :
    iter 340 891275342802706 = 1 ∧ iter 121 8021478085224353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891275342802706 ↔ P 8021478085224353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 891275342802706 ≠ iter k 8021478085224353 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3415: [6, 8, 10, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 251838226 ≠ iter k 2266544033 ∧
    iter k 1007365906 ≠ iter k 9066293153 ∧
    iter k 4028591890 ≠ iter k 36257327009 ∧
    iter k 32229846802 ≠ iter k 290068621217 ∧
    iter k 64462548754 ≠ iter k 580162938785 ∧
    iter k 891275342802706 ≠ iter k 8021478085224353 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3415
