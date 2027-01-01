set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 581.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 581, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 581 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 581.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ581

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










/-- Cell 0 at j = 581: u = 0 + 581*2 = 1162, B = 669394, arrivals 121/110. -/
theorem cell0_arrivals :
    iter 121 669394 = 1 ∧ iter 110 6024545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669394 ↔ P 6024545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 669394 ≠ iter k 6024545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 581: u = 1 + 581*4 = 2325, B = 1339282, arrivals 122/168. -/
theorem cell1_arrivals :
    iter 122 1339282 = 1 ∧ iter 168 12053537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1339282 ↔ P 12053537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 167, value 2. -/
theorem cell1_meet : iter 167 1339282 = iter 167 12053537 := by
  decide +kernel
/-- Cell 2 at j = 581: u = 7 + 581*8 = 4655, B = 2681362, arrivals 96/150. -/
theorem cell2_arrivals :
    iter 96 2681362 = 1 ∧ iter 150 24132257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2681362 ↔ P 24132257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 2681362 = iter 149 24132257 := by
  decide +kernel
/-- Cell 3 at j = 581: u = 11 + 581*16 = 9307, B = 5360914, arrivals 94/97. -/
theorem cell3_arrivals :
    iter 94 5360914 = 1 ∧ iter 97 48248225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5360914 ↔ P 48248225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5360914 ≠ iter k 48248225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 581: u = 19 + 581*32 = 18611, B = 10720018, arrivals 152/98. -/
theorem cell4_arrivals :
    iter 152 10720018 = 1 ∧ iter 98 96480161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10720018 ↔ P 96480161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 10720018 = iter 151 96480161 := by
  decide +kernel
/-- Cell 5 at j = 581: u = 3 + 581*64 = 37187, B = 21419794, arrivals 172/172. -/
theorem cell5_arrivals :
    iter 172 21419794 = 1 ∧ iter 172 192778145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21419794 ↔ P 192778145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 74, value 10050176. -/
theorem cell5_meet : iter 74 21419794 = iter 74 192778145 := by
  decide +kernel
/-- Cell 6 at j = 581: u = 99 + 581*128 = 74467, B = 42893074, arrivals 173/219. -/
theorem cell6_arrivals :
    iter 173 42893074 = 1 ∧ iter 219 386037665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42893074 ↔ P 386037665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 218, value 2. -/
theorem cell6_meet : iter 218 42893074 = iter 218 386037665 := by
  decide +kernel
/-- Cell 7 at j = 581: u = 35 + 581*256 = 148771, B = 85692178, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 85692178 = 1 ∧ iter 117 771229601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85692178 ↔ P 771229601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 93, value 692. -/
theorem cell7_meet : iter 93 85692178 = iter 93 771229601 := by
  decide +kernel
/-- Cell 8 at j = 581: u = 419 + 581*512 = 297891, B = 171585298, arrivals 91/91. -/
theorem cell8_arrivals :
    iter 91 171585298 = 1 ∧ iter 91 1544267681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171585298 ↔ P 1544267681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 1836452. -/
theorem cell8_meet : iter 43 171585298 = iter 43 1544267681 := by
  decide +kernel
/-- Cell 9 at j = 581: u = 675 + 581*1024 = 595619, B = 343076626, arrivals 103/119. -/
theorem cell9_arrivals :
    iter 103 343076626 = 1 ∧ iter 119 3087689633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343076626 ↔ P 3087689633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 118, value 2. -/
theorem cell9_meet : iter 118 343076626 = iter 118 3087689633 := by
  decide +kernel
/-- Cell 10 at j = 581: u = 163 + 581*2048 = 1190051, B = 685469458, arrivals 177/196. -/
theorem cell10_arrivals :
    iter 177 685469458 = 1 ∧ iter 196 6169225121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685469458 ↔ P 6169225121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 685469458 ≠ iter k 6169225121 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 581: u = 1187 + 581*4096 = 2380963, B = 1371434770, arrivals 178/178. -/
theorem cell11_arrivals :
    iter 178 1371434770 = 1 ∧ iter 178 12342912929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1371434770 ↔ P 12342912929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 30927008. -/
theorem cell11_meet : iter 34 1371434770 = iter 34 12342912929 := by
  decide +kernel
/-- Cell 12 at j = 581: u = 7331 + 581*8192 = 4766883, B = 2745724690, arrivals 179/255. -/
theorem cell12_arrivals :
    iter 179 2745724690 = 1 ∧ iter 255 24711522209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2745724690 ↔ P 24711522209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 254, value 2. -/
theorem cell12_meet : iter 254 2745724690 = iter 254 24711522209 := by
  decide +kernel
/-- Cell 13 at j = 581: u = 3235 + 581*16384 = 9522339, B = 5484867346, arrivals 123/180. -/
theorem cell13_arrivals :
    iter 123 5484867346 = 1 ∧ iter 180 49363806113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5484867346 ↔ P 49363806113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5484867346 ≠ iter k 49363806113 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 581: u = 11427 + 581*32768 = 19049635, B = 10972589842, arrivals 181/181. -/
theorem cell14_arrivals :
    iter 181 10972589842 = 1 ∧ iter 181 98753308577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10972589842 ↔ P 98753308577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 104, value 389. -/
theorem cell14_meet : iter 104 10972589842 = iter 104 98753308577 := by
  decide +kernel
/-- Cell 16 at j = 581: u = 27811 + 581*131072 = 76180643, B = 43880050450, arrivals 94/194. -/
theorem cell16_arrivals :
    iter 94 43880050450 = 1 ∧ iter 194 394920454049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43880050450 ↔ P 394920454049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 193, value 2. -/
theorem cell16_meet : iter 193 43880050450 = iter 193 394920454049 := by
  decide +kernel
/-- Cell 17 at j = 581: u = 224419 + 581*262144 = 152530083, B = 87857327890, arrivals 130/306. -/
theorem cell17_arrivals :
    iter 130 87857327890 = 1 ∧ iter 306 790715951009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87857327890 ↔ P 790715951009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 305, value 2. -/
theorem cell17_meet : iter 305 87857327890 = iter 305 790715951009 := by
  decide +kernel
/-- Cell 18 at j = 581: u = 93347 + 581*524288 = 304704675, B = 175509892882, arrivals 96/128. -/
theorem cell18_arrivals :
    iter 96 175509892882 = 1 ∧ iter 128 1579589035937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175509892882 ↔ P 1579589035937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 127, value 2. -/
theorem cell18_meet : iter 127 175509892882 = iter 127 1579589035937 := by
  decide +kernel
/-- Cell 28 at j = 581: u = 409824419 + 581*452984832 = 263594011811, B = 151830150803218, arrivals 236/171. -/
theorem cell28_arrivals :
    iter 236 151830150803218 = 1 ∧ iter 171 1366471357228961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151830150803218 ↔ P 1366471357228961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 151830150803218 ≠ iter k 1366471357228961 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 581: [0, 3, 10, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 669394 ≠ iter k 6024545 ∧
    iter k 5360914 ≠ iter k 48248225 ∧
    iter k 685469458 ≠ iter k 6169225121 ∧
    iter k 5484867346 ≠ iter k 49363806113 ∧
    iter k 151830150803218 ≠ iter k 1366471357228961 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell10_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ581
