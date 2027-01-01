set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3918.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3918, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3918 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3918.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3918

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










/-- Cell 0 at j = 3918: u = 0 + 3918*2 = 7836, B = 4513618, arrivals 146/108. -/
theorem cell0_arrivals :
    iter 146 4513618 = 1 ∧ iter 108 40622561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4513618 ↔ P 40622561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4513618 = iter 145 40622561 := by
  decide +kernel
/-- Cell 1 at j = 3918: u = 1 + 3918*4 = 15673, B = 9027730, arrivals 147/120. -/
theorem cell1_arrivals :
    iter 147 9027730 = 1 ∧ iter 120 81249569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9027730 ↔ P 81249569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9027730 ≠ iter k 81249569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3918: u = 7 + 3918*8 = 31351, B = 18058258, arrivals 102/178. -/
theorem cell2_arrivals :
    iter 102 18058258 = 1 ∧ iter 178 162524321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18058258 ↔ P 162524321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 18058258 = iter 177 162524321 := by
  decide +kernel
/-- Cell 3 at j = 3918: u = 11 + 3918*16 = 62699, B = 36114706, arrivals 176/103. -/
theorem cell3_arrivals :
    iter 176 36114706 = 1 ∧ iter 103 325032353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36114706 ↔ P 325032353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36114706 ≠ iter k 325032353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3918: u = 19 + 3918*32 = 125395, B = 72227602, arrivals 96/112. -/
theorem cell4_arrivals :
    iter 96 72227602 = 1 ∧ iter 112 650048417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72227602 ↔ P 650048417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 72227602 = iter 111 650048417 := by
  decide +kernel
/-- Cell 5 at j = 3918: u = 3 + 3918*64 = 250755, B = 144434962, arrivals 113/246. -/
theorem cell5_arrivals :
    iter 113 144434962 = 1 ∧ iter 246 1299914657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144434962 ↔ P 1299914657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 144434962 ≠ iter k 1299914657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3918: u = 99 + 3918*128 = 501603, B = 288923410, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 288923410 = 1 ∧ iter 114 2600310689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288923410 ↔ P 2600310689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 1739420. -/
theorem cell6_meet : iter 47 288923410 = iter 47 2600310689 := by
  decide +kernel
/-- Cell 7 at j = 3918: u = 35 + 3918*256 = 1003043, B = 577752850, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 577752850 = 1 ∧ iter 126 5199775649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577752850 ↔ P 5199775649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 8133824. -/
theorem cell7_meet : iter 22 577752850 = iter 22 5199775649 := by
  decide +kernel
/-- Cell 8 at j = 3918: u = 419 + 3918*512 = 2006435, B = 1155706642, arrivals 211/211. -/
theorem cell8_arrivals :
    iter 211 1155706642 = 1 ∧ iter 211 10401359777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1155706642 ↔ P 10401359777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 130163807. -/
theorem cell8_meet : iter 19 1155706642 = iter 19 10401359777 := by
  decide +kernel
/-- Cell 9 at j = 3918: u = 675 + 3918*1024 = 4012707, B = 2311319314, arrivals 193/155. -/
theorem cell9_arrivals :
    iter 193 2311319314 = 1 ∧ iter 155 20801873825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2311319314 ↔ P 20801873825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 2311319314 = iter 192 20801873825 := by
  decide +kernel
/-- Cell 10 at j = 3918: u = 163 + 3918*2048 = 8024227, B = 4621954834, arrivals 118/175. -/
theorem cell10_arrivals :
    iter 118 4621954834 = 1 ∧ iter 175 41597593505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4621954834 ↔ P 41597593505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4621954834 ≠ iter k 41597593505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3918: u = 1187 + 3918*4096 = 16049315, B = 9244405522, arrivals 157/119. -/
theorem cell11_arrivals :
    iter 157 9244405522 = 1 ∧ iter 119 83199649697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9244405522 ↔ P 83199649697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 9244405522 = iter 156 83199649697 := by
  decide +kernel
/-- Cell 12 at j = 3918: u = 7331 + 3918*8192 = 32103587, B = 18491666194, arrivals 112/158. -/
theorem cell12_arrivals :
    iter 112 18491666194 = 1 ∧ iter 158 166424995745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18491666194 ↔ P 166424995745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 18491666194 = iter 157 166424995745 := by
  decide +kernel
/-- Cell 13 at j = 3918: u = 3235 + 3918*16384 = 64195747, B = 36976750354, arrivals 170/205. -/
theorem cell13_arrivals :
    iter 170 36976750354 = 1 ∧ iter 205 332790753185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36976750354 ↔ P 332790753185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36976750354 ≠ iter k 332790753185 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3918: u = 11427 + 3918*32768 = 128396451, B = 73956355858, arrivals 114/160. -/
theorem cell14_arrivals :
    iter 114 73956355858 = 1 ∧ iter 160 665607202721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73956355858 ↔ P 665607202721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 159, value 2. -/
theorem cell14_meet : iter 159 73956355858 = iter 159 665607202721 := by
  decide +kernel
/-- Cell 16 at j = 3918: u = 27811 + 3918*131072 = 513567907, B = 295815114514, arrivals 181/192. -/
theorem cell16_arrivals :
    iter 181 295815114514 = 1 ∧ iter 192 2662336030625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295815114514 ↔ P 2662336030625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 295815114514 ≠ iter k 2662336030625 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3918: u = 224419 + 3918*262144 = 1027304611, B = 591727456018, arrivals 117/250. -/
theorem cell17_arrivals :
    iter 117 591727456018 = 1 ∧ iter 250 5325547104161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591727456018 ↔ P 5325547104161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 591727456018 ≠ iter k 5325547104161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3918: u = 93347 + 3918*524288 = 2054253731, B = 1183250149138, arrivals 164/248. -/
theorem cell18_arrivals :
    iter 164 1183250149138 = 1 ∧ iter 248 10649251342241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1183250149138 ↔ P 10649251342241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1183250149138 = iter 247 10649251342241 := by
  decide +kernel
/-- Cell 28 at j = 3918: u = 409824419 + 3918*452984832 = 1775204396195, B = 1022517732208402, arrivals 169/291. -/
theorem cell28_arrivals :
    iter 169 1022517732208402 = 1 ∧ iter 291 9202659589875617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022517732208402 ↔ P 9202659589875617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 290, value 2. -/
theorem cell28_meet : iter 290 1022517732208402 = iter 290 9202659589875617 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3918: [1, 3, 5, 10, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9027730 ≠ iter k 81249569 ∧
    iter k 36114706 ≠ iter k 325032353 ∧
    iter k 144434962 ≠ iter k 1299914657 ∧
    iter k 4621954834 ≠ iter k 41597593505 ∧
    iter k 36976750354 ≠ iter k 332790753185 ∧
    iter k 295815114514 ≠ iter k 2662336030625 ∧
    iter k 591727456018 ≠ iter k 5325547104161 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3918
