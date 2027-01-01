set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2271.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2271, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2271 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2271.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2271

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










/-- Cell 0 at j = 2271: u = 0 + 2271*2 = 4542, B = 2616274, arrivals 69/131. -/
theorem cell0_arrivals :
    iter 69 2616274 = 1 ∧ iter 131 23546465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2616274 ↔ P 23546465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 2616274 = iter 130 23546465 := by
  decide +kernel
/-- Cell 1 at j = 2271: u = 1 + 2271*4 = 9085, B = 5233042, arrivals 67/116. -/
theorem cell1_arrivals :
    iter 67 5233042 = 1 ∧ iter 116 47097377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5233042 ↔ P 47097377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5233042 ≠ iter k 47097377 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2271: u = 7 + 2271*8 = 18175, B = 10468882, arrivals 144/71. -/
theorem cell2_arrivals :
    iter 144 10468882 = 1 ∧ iter 71 94219937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10468882 ↔ P 94219937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10468882 ≠ iter k 94219937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2271: u = 11 + 2271*16 = 36347, B = 20935954, arrivals 107/164. -/
theorem cell3_arrivals :
    iter 107 20935954 = 1 ∧ iter 164 188423585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20935954 ↔ P 188423585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20935954 ≠ iter k 188423585 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2271: u = 19 + 2271*32 = 72691, B = 41870098, arrivals 165/108. -/
theorem cell4_arrivals :
    iter 165 41870098 = 1 ∧ iter 108 376830881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41870098 ↔ P 376830881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41870098 ≠ iter k 376830881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2271: u = 3 + 2271*64 = 145347, B = 83719954, arrivals 212/74. -/
theorem cell5_arrivals :
    iter 212 83719954 = 1 ∧ iter 74 753479585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83719954 ↔ P 753479585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 211, value 2. -/
theorem cell5_meet : iter 211 83719954 = iter 211 753479585 := by
  decide +kernel
/-- Cell 6 at j = 2271: u = 99 + 2271*128 = 290787, B = 167493394, arrivals 110/110. -/
theorem cell6_arrivals :
    iter 110 167493394 = 1 ∧ iter 110 1507440545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167493394 ↔ P 1507440545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 11937557. -/
theorem cell6_meet : iter 26 167493394 = iter 26 1507440545 := by
  decide +kernel
/-- Cell 7 at j = 2271: u = 35 + 2271*256 = 581411, B = 334892818, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 334892818 = 1 ∧ iter 111 3014035361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334892818 ↔ P 3014035361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 75435968. -/
theorem cell7_meet : iter 18 334892818 = iter 18 3014035361 := by
  decide +kernel
/-- Cell 8 at j = 2271: u = 419 + 2271*512 = 1163171, B = 669986578, arrivals 66/196. -/
theorem cell8_arrivals :
    iter 66 669986578 = 1 ∧ iter 196 6029879201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669986578 ↔ P 6029879201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 195, value 2. -/
theorem cell8_meet : iter 195 669986578 = iter 195 6029879201 := by
  decide +kernel
/-- Cell 9 at j = 2271: u = 675 + 2271*1024 = 2326179, B = 1339879186, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1339879186 = 1 ∧ iter 140 12058912673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1339879186 ↔ P 12058912673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 35810849. -/
theorem cell9_meet : iter 29 1339879186 = iter 29 12058912673 := by
  decide +kernel
/-- Cell 10 at j = 2271: u = 163 + 2271*2048 = 4651171, B = 2679074578, arrivals 190/141. -/
theorem cell10_arrivals :
    iter 190 2679074578 = 1 ∧ iter 141 24111671201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2679074578 ↔ P 24111671201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2679074578 ≠ iter k 24111671201 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2271: u = 1187 + 2271*4096 = 9303203, B = 5358645010, arrivals 77/115. -/
theorem cell11_arrivals :
    iter 77 5358645010 = 1 ∧ iter 115 48227805089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5358645010 ↔ P 48227805089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 114, value 2. -/
theorem cell11_meet : iter 114 5358645010 = iter 114 48227805089 := by
  decide +kernel
/-- Cell 12 at j = 2271: u = 7331 + 2271*8192 = 18611363, B = 10720145170, arrivals 81/219. -/
theorem cell12_arrivals :
    iter 81 10720145170 = 1 ∧ iter 219 96481306529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10720145170 ↔ P 96481306529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 218, value 2. -/
theorem cell12_meet : iter 218 10720145170 = iter 218 96481306529 := by
  decide +kernel
/-- Cell 13 at j = 2271: u = 3235 + 2271*16384 = 37211299, B = 21433708306, arrivals 144/182. -/
theorem cell13_arrivals :
    iter 144 21433708306 = 1 ∧ iter 182 192903374753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21433708306 ↔ P 192903374753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 181, value 2. -/
theorem cell13_meet : iter 181 21433708306 = iter 181 192903374753 := by
  decide +kernel
/-- Cell 14 at j = 2271: u = 11427 + 2271*32768 = 74427555, B = 42870271762, arrivals 202/259. -/
theorem cell14_arrivals :
    iter 202 42870271762 = 1 ∧ iter 259 385832445857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42870271762 ↔ P 385832445857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42870271762 ≠ iter k 385832445857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2271: u = 27811 + 2271*131072 = 297692323, B = 171470778130, arrivals 120/185. -/
theorem cell16_arrivals :
    iter 120 171470778130 = 1 ∧ iter 185 1543237003169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171470778130 ↔ P 1543237003169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 171470778130 ≠ iter k 1543237003169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2271: u = 224419 + 2271*262144 = 595553443, B = 343038783250, arrivals 121/205. -/
theorem cell17_arrivals :
    iter 121 343038783250 = 1 ∧ iter 205 3087349049249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343038783250 ↔ P 3087349049249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 204, value 2. -/
theorem cell17_meet : iter 204 343038783250 = iter 204 3087349049249 := by
  decide +kernel
/-- Cell 18 at j = 2271: u = 93347 + 2271*524288 = 1190751395, B = 685872803602, arrivals 122/149. -/
theorem cell18_arrivals :
    iter 122 685872803602 = 1 ∧ iter 149 6172855232417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685872803602 ↔ P 6172855232417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 685872803602 ≠ iter k 6172855232417 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2271: u = 409824419 + 2271*452984832 = 1029138377891, B = 592783705665298, arrivals 341/631. -/
theorem cell28_arrivals :
    iter 341 592783705665298 = 1 ∧ iter 631 5335053350987681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592783705665298 ↔ P 5335053350987681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 630, value 2. -/
theorem cell28_meet : iter 630 592783705665298 = iter 630 5335053350987681 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2271: [1, 2, 3, 4, 10, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5233042 ≠ iter k 47097377 ∧
    iter k 10468882 ≠ iter k 94219937 ∧
    iter k 20935954 ≠ iter k 188423585 ∧
    iter k 41870098 ≠ iter k 376830881 ∧
    iter k 2679074578 ≠ iter k 24111671201 ∧
    iter k 42870271762 ≠ iter k 385832445857 ∧
    iter k 171470778130 ≠ iter k 1543237003169 ∧
    iter k 685872803602 ≠ iter k 6172855232417 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2271
