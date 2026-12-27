set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2923.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2923, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2923 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2923.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2923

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










/-- Cell 0 at j = 2923: u = 0 + 2923*2 = 5846, B = 3367378, arrivals 74/155. -/
theorem cell0_arrivals :
    iter 74 3367378 = 1 ∧ iter 155 30306401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3367378 ↔ P 30306401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3367378 ≠ iter k 30306401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2923: u = 1 + 2923*4 = 11693, B = 6735250, arrivals 91/91. -/
theorem cell1_arrivals :
    iter 91 6735250 = 1 ∧ iter 91 60617249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6735250 ↔ P 60617249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 14240. -/
theorem cell1_meet : iter 39 6735250 = iter 39 60617249 := by
  decide +kernel
/-- Cell 2 at j = 2923: u = 7 + 2923*8 = 23391, B = 13473298, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 13473298 = 1 ∧ iter 92 121259681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13473298 ↔ P 121259681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 59, value 14438. -/
theorem cell2_meet : iter 59 13473298 = iter 59 121259681 := by
  decide +kernel
/-- Cell 3 at j = 2923: u = 11 + 2923*16 = 46779, B = 26944786, arrivals 93/139. -/
theorem cell3_arrivals :
    iter 93 26944786 = 1 ∧ iter 139 242503073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26944786 ↔ P 242503073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 26944786 = iter 138 242503073 := by
  decide +kernel
/-- Cell 4 at j = 2923: u = 19 + 2923*32 = 93555, B = 53887762, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 53887762 = 1 ∧ iter 121 484989857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53887762 ↔ P 484989857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 61661. -/
theorem cell4_meet : iter 70 53887762 = iter 70 484989857 := by
  decide +kernel
/-- Cell 5 at j = 2923: u = 3 + 2923*64 = 187075, B = 107755282, arrivals 95/111. -/
theorem cell5_arrivals :
    iter 95 107755282 = 1 ∧ iter 111 969797537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107755282 ↔ P 969797537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 110, value 2. -/
theorem cell5_meet : iter 110 107755282 = iter 110 969797537 := by
  decide +kernel
/-- Cell 6 at j = 2923: u = 99 + 2923*128 = 374243, B = 215564050, arrivals 180/180. -/
theorem cell6_arrivals :
    iter 180 215564050 = 1 ∧ iter 180 1940076449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215564050 ↔ P 1940076449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 73, value 92495. -/
theorem cell6_meet : iter 73 215564050 = iter 73 1940076449 := by
  decide +kernel
/-- Cell 7 at j = 2923: u = 35 + 2923*256 = 748323, B = 431034130, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 431034130 = 1 ∧ iter 181 3879307169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431034130 ↔ P 3879307169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 218457425. -/
theorem cell7_meet : iter 20 431034130 = iter 20 3879307169 := by
  decide +kernel
/-- Cell 8 at j = 2923: u = 419 + 2923*512 = 1496995, B = 862269202, arrivals 114/98. -/
theorem cell8_arrivals :
    iter 114 862269202 = 1 ∧ iter 98 7760422817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862269202 ↔ P 7760422817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 113, value 2. -/
theorem cell8_meet : iter 113 862269202 = iter 113 7760422817 := by
  decide +kernel
/-- Cell 9 at j = 2923: u = 675 + 2923*1024 = 2993827, B = 1724444434, arrivals 145/256. -/
theorem cell9_arrivals :
    iter 145 1724444434 = 1 ∧ iter 256 15519999905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1724444434 ↔ P 15519999905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1724444434 ≠ iter k 15519999905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2923: u = 163 + 2923*2048 = 5986467, B = 3448205074, arrivals 116/203. -/
theorem cell10_arrivals :
    iter 116 3448205074 = 1 ∧ iter 203 31033845665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3448205074 ↔ P 31033845665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3448205074 ≠ iter k 31033845665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2923: u = 1187 + 2923*4096 = 11973795, B = 6896906002, arrivals 101/258. -/
theorem cell11_arrivals :
    iter 101 6896906002 = 1 ∧ iter 258 62072154017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6896906002 ↔ P 62072154017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6896906002 ≠ iter k 62072154017 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2923: u = 7331 + 2923*8192 = 23952547, B = 13796667154, arrivals 259/259. -/
theorem cell12_arrivals :
    iter 259 13796667154 = 1 ∧ iter 259 124170004385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13796667154 ↔ P 124170004385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 3863. -/
theorem cell12_meet : iter 166 13796667154 = iter 166 124170004385 := by
  decide +kernel
/-- Cell 13 at j = 2923: u = 3235 + 2923*16384 = 47893667, B = 27586752274, arrivals 206/206. -/
theorem cell13_arrivals :
    iter 206 27586752274 = 1 ∧ iter 206 248280770465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27586752274 ↔ P 248280770465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 35032889. -/
theorem cell13_meet : iter 54 27586752274 = iter 54 248280770465 := by
  decide +kernel
/-- Cell 14 at j = 2923: u = 11427 + 2923*32768 = 95792291, B = 55176359698, arrivals 104/120. -/
theorem cell14_arrivals :
    iter 104 55176359698 = 1 ∧ iter 120 496587237281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55176359698 ↔ P 496587237281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 119, value 2. -/
theorem cell14_meet : iter 119 55176359698 = iter 119 496587237281 := by
  decide +kernel
/-- Cell 16 at j = 2923: u = 27811 + 2923*131072 = 383151267, B = 220695129874, arrivals 125/122. -/
theorem cell16_arrivals :
    iter 125 220695129874 = 1 ∧ iter 122 1986256168865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220695129874 ↔ P 1986256168865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 220695129874 ≠ iter k 1986256168865 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2923: u = 224419 + 2923*262144 = 766471331, B = 441487486738, arrivals 107/264. -/
theorem cell17_arrivals :
    iter 107 441487486738 = 1 ∧ iter 264 3973387380641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441487486738 ↔ P 3973387380641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 441487486738 ≠ iter k 3973387380641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2923: u = 93347 + 2923*524288 = 1532587171, B = 882770210578, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 882770210578 = 1 ∧ iter 173 7944931895201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882770210578 ↔ P 7944931895201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 96, value 10973. -/
theorem cell18_meet : iter 96 882770210578 = iter 96 7944931895201 := by
  decide +kernel
/-- Cell 28 at j = 2923: u = 409824419 + 2923*452984832 = 1324484488355, B = 762903065292562, arrivals 197/270. -/
theorem cell28_arrivals :
    iter 197 762903065292562 = 1 ∧ iter 270 6866127587633057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762903065292562 ↔ P 6866127587633057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 762903065292562 ≠ iter k 6866127587633057 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2923: [0, 9, 10, 11, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3367378 ≠ iter k 30306401 ∧
    iter k 1724444434 ≠ iter k 15519999905 ∧
    iter k 3448205074 ≠ iter k 31033845665 ∧
    iter k 6896906002 ≠ iter k 62072154017 ∧
    iter k 220695129874 ≠ iter k 1986256168865 ∧
    iter k 441487486738 ≠ iter k 3973387380641 ∧
    iter k 762903065292562 ≠ iter k 6866127587633057 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2923
