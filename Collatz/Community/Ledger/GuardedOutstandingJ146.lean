set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 146.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 146, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 146 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 146.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ146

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










/-- Cell 0 at j = 146: u = 0 + 146*2 = 292, B = 168274, arrivals 92/62. -/
theorem cell0_arrivals :
    iter 92 168274 = 1 ∧ iter 62 1514465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168274 ↔ P 1514465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 91, value 2. -/
theorem cell0_meet : iter 91 168274 = iter 91 1514465 := by
  decide +kernel
/-- Cell 1 at j = 146: u = 1 + 146*4 = 585, B = 337042, arrivals 58/58. -/
theorem cell1_arrivals :
    iter 58 337042 = 1 ∧ iter 58 3033377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337042 ↔ P 3033377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 20270. -/
theorem cell1_meet : iter 31 337042 = iter 31 3033377 := by
  decide +kernel
/-- Cell 2 at j = 146: u = 7 + 146*8 = 1175, B = 676882, arrivals 59/110. -/
theorem cell2_arrivals :
    iter 59 676882 = 1 ∧ iter 110 6091937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676882 ↔ P 6091937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 676882 ≠ iter k 6091937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 146: u = 11 + 146*16 = 2347, B = 1351954, arrivals 244/60. -/
theorem cell3_arrivals :
    iter 244 1351954 = 1 ∧ iter 60 12167585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1351954 ↔ P 12167585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 243, value 2. -/
theorem cell3_meet : iter 243 1351954 = iter 243 12167585 := by
  decide +kernel
/-- Cell 4 at j = 146: u = 19 + 146*32 = 4691, B = 2702098, arrivals 61/93. -/
theorem cell4_arrivals :
    iter 61 2702098 = 1 ∧ iter 93 24318881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2702098 ↔ P 24318881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 92, value 2. -/
theorem cell4_meet : iter 92 2702098 = iter 92 24318881 := by
  decide +kernel
/-- Cell 5 at j = 146: u = 3 + 146*64 = 9347, B = 5383954, arrivals 97/151. -/
theorem cell5_arrivals :
    iter 97 5383954 = 1 ∧ iter 151 48455585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5383954 ↔ P 48455585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 5383954 = iter 150 48455585 := by
  decide +kernel
/-- Cell 6 at j = 146: u = 99 + 146*128 = 18787, B = 10821394, arrivals 152/117. -/
theorem cell6_arrivals :
    iter 152 10821394 = 1 ∧ iter 117 97392545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10821394 ↔ P 97392545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 10821394 ≠ iter k 97392545 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 146: u = 35 + 146*256 = 37411, B = 21548818, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 21548818 = 1 ∧ iter 153 193939361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21548818 ↔ P 193939361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 40, value 22781. -/
theorem cell7_meet : iter 40 21548818 = iter 40 193939361 := by
  decide +kernel
/-- Cell 8 at j = 146: u = 419 + 146*512 = 75171, B = 43298578, arrivals 81/81. -/
theorem cell8_arrivals :
    iter 81 43298578 = 1 ∧ iter 81 389687201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43298578 ↔ P 389687201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 7314887. -/
theorem cell8_meet : iter 20 43298578 = iter 20 389687201 := by
  decide +kernel
/-- Cell 9 at j = 146: u = 675 + 146*1024 = 150179, B = 86503186, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 86503186 = 1 ∧ iter 155 778528673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86503186 ↔ P 778528673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 2740106. -/
theorem cell9_meet : iter 24 86503186 = iter 24 778528673 := by
  decide +kernel
/-- Cell 10 at j = 146: u = 163 + 146*2048 = 299171, B = 172322578, arrivals 72/156. -/
theorem cell10_arrivals :
    iter 72 172322578 = 1 ∧ iter 156 1550903201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172322578 ↔ P 1550903201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 172322578 = iter 155 1550903201 := by
  decide +kernel
/-- Cell 11 at j = 146: u = 1187 + 146*4096 = 599203, B = 345141010, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 345141010 = 1 ∧ iter 149 3106269089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345141010 ↔ P 3106269089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 3891611. -/
theorem cell11_meet : iter 35 345141010 = iter 35 3106269089 := by
  decide +kernel
/-- Cell 12 at j = 146: u = 7331 + 146*8192 = 1203363, B = 693137170, arrivals 139/185. -/
theorem cell12_arrivals :
    iter 139 693137170 = 1 ∧ iter 185 6238234529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693137170 ↔ P 6238234529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 693137170 = iter 184 6238234529 := by
  decide +kernel
/-- Cell 13 at j = 146: u = 3235 + 146*16384 = 2395299, B = 1379692306, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 1379692306 = 1 ∧ iter 159 12417230753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1379692306 ↔ P 12417230753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 146009. -/
theorem cell13_meet : iter 56 1379692306 = iter 56 12417230753 := by
  decide +kernel
/-- Cell 14 at j = 146: u = 11427 + 146*32768 = 4795555, B = 2762239762, arrivals 114/103. -/
theorem cell14_arrivals :
    iter 114 2762239762 = 1 ∧ iter 103 24860157857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2762239762 ↔ P 24860157857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2762239762 ≠ iter k 24860157857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 146: u = 27811 + 146*131072 = 19164323, B = 11038650130, arrivals 162/108. -/
theorem cell16_arrivals :
    iter 162 11038650130 = 1 ∧ iter 108 99347851169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11038650130 ↔ P 99347851169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 11038650130 = iter 161 99347851169 := by
  decide +kernel
/-- Cell 17 at j = 146: u = 224419 + 146*262144 = 38497443, B = 22174527250, arrivals 125/74. -/
theorem cell17_arrivals :
    iter 125 22174527250 = 1 ∧ iter 74 199570745249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22174527250 ↔ P 199570745249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 22174527250 ≠ iter k 199570745249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 146: u = 93347 + 146*524288 = 76639395, B = 44144291602, arrivals 221/267. -/
theorem cell18_arrivals :
    iter 221 44144291602 = 1 ∧ iter 267 397298624417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44144291602 ↔ P 397298624417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 266, value 2. -/
theorem cell18_meet : iter 266 44144291602 = iter 266 397298624417 := by
  decide +kernel
/-- Cell 28 at j = 146: u = 409824419 + 146*452984832 = 66545609891, B = 38330271297298, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 38330271297298 = 1 ∧ iter 215 344972441675681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38330271297298 ↔ P 344972441675681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 2403766244. -/
theorem cell28_meet : iter 52 38330271297298 = iter 52 344972441675681 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 146: [2, 6, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 676882 ≠ iter k 6091937 ∧
    iter k 10821394 ≠ iter k 97392545 ∧
    iter k 2762239762 ≠ iter k 24860157857 ∧
    iter k 22174527250 ≠ iter k 199570745249 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ146
