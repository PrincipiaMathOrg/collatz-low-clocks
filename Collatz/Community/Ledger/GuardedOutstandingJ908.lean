set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 908.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 908, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 908 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 908.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ908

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










/-- Cell 0 at j = 908: u = 0 + 908*2 = 1816, B = 1046098, arrivals 147/212. -/
theorem cell0_arrivals :
    iter 147 1046098 = 1 ∧ iter 212 9414881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046098 ↔ P 9414881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1046098 ≠ iter k 9414881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 908: u = 1 + 908*4 = 3633, B = 2092690, arrivals 91/102. -/
theorem cell1_arrivals :
    iter 91 2092690 = 1 ∧ iter 102 18834209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2092690 ↔ P 18834209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2092690 ≠ iter k 18834209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 908: u = 7 + 908*8 = 7271, B = 4188178, arrivals 92/195. -/
theorem cell2_arrivals :
    iter 92 4188178 = 1 ∧ iter 195 37693601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4188178 ↔ P 37693601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4188178 ≠ iter k 37693601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 908: u = 11 + 908*16 = 14539, B = 8374546, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 8374546 = 1 ∧ iter 93 75370913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8374546 ↔ P 75370913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 895304. -/
theorem cell3_meet : iter 27 8374546 = iter 27 75370913 := by
  decide +kernel
/-- Cell 4 at j = 908: u = 19 + 908*32 = 29075, B = 16747282, arrivals 94/94. -/
theorem cell4_arrivals :
    iter 94 16747282 = 1 ∧ iter 94 150725537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16747282 ↔ P 150725537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 1510670. -/
theorem cell4_meet : iter 32 16747282 = iter 32 150725537 := by
  decide +kernel
/-- Cell 5 at j = 908: u = 3 + 908*64 = 58115, B = 33474322, arrivals 95/95. -/
theorem cell5_arrivals :
    iter 95 33474322 = 1 ∧ iter 95 301268897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33474322 ↔ P 301268897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 73, value 533. -/
theorem cell5_meet : iter 73 33474322 = iter 73 301268897 := by
  decide +kernel
/-- Cell 6 at j = 908: u = 99 + 908*128 = 116323, B = 67002130, arrivals 96/96. -/
theorem cell6_arrivals :
    iter 96 67002130 = 1 ∧ iter 96 603019169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67002130 ↔ P 603019169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 3773126. -/
theorem cell6_meet : iter 20 67002130 = iter 20 603019169 := by
  decide +kernel
/-- Cell 7 at j = 908: u = 35 + 908*256 = 232483, B = 133910290, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 133910290 = 1 ∧ iter 97 1205192609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133910290 ↔ P 1205192609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13406150. -/
theorem cell7_meet : iter 16 133910290 = iter 16 1205192609 := by
  decide +kernel
/-- Cell 8 at j = 908: u = 419 + 908*512 = 465315, B = 268021522, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 268021522 = 1 ∧ iter 98 2412193697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268021522 ↔ P 2412193697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 35417. -/
theorem cell8_meet : iter 43 268021522 = iter 43 2412193697 := by
  decide +kernel
/-- Cell 9 at j = 908: u = 675 + 908*1024 = 930467, B = 535949074, arrivals 156/175. -/
theorem cell9_arrivals :
    iter 156 535949074 = 1 ∧ iter 175 4823541665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535949074 ↔ P 4823541665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 535949074 ≠ iter k 4823541665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 908: u = 163 + 908*2048 = 1859747, B = 1071214354, arrivals 100/130. -/
theorem cell10_arrivals :
    iter 100 1071214354 = 1 ∧ iter 130 9640929185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071214354 ↔ P 9640929185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 1071214354 = iter 129 9640929185 := by
  decide +kernel
/-- Cell 11 at j = 908: u = 1187 + 908*4096 = 3720355, B = 2142924562, arrivals 112/104. -/
theorem cell11_arrivals :
    iter 112 2142924562 = 1 ∧ iter 104 19286321057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2142924562 ↔ P 19286321057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 111, value 2. -/
theorem cell11_meet : iter 111 2142924562 = iter 111 19286321057 := by
  decide +kernel
/-- Cell 12 at j = 908: u = 7331 + 908*8192 = 7445667, B = 4288704274, arrivals 178/224. -/
theorem cell12_arrivals :
    iter 178 4288704274 = 1 ∧ iter 224 38598338465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4288704274 ↔ P 38598338465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 4288704274 = iter 223 38598338465 := by
  decide +kernel
/-- Cell 13 at j = 908: u = 3235 + 908*16384 = 14879907, B = 8570826514, arrivals 206/206. -/
theorem cell13_arrivals :
    iter 206 8570826514 = 1 ∧ iter 206 77137438625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8570826514 ↔ P 77137438625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 155324. -/
theorem cell13_meet : iter 95 8570826514 = iter 95 77137438625 := by
  decide +kernel
/-- Cell 14 at j = 908: u = 11427 + 908*32768 = 29764771, B = 17144508178, arrivals 107/107. -/
theorem cell14_arrivals :
    iter 107 17144508178 = 1 ∧ iter 107 154300573601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17144508178 ↔ P 154300573601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 34058. -/
theorem cell14_meet : iter 76 17144508178 = iter 76 154300573601 := by
  decide +kernel
/-- Cell 16 at j = 908: u = 27811 + 908*131072 = 119041187, B = 68567723794, arrivals 217/217. -/
theorem cell16_arrivals :
    iter 217 68567723794 = 1 ∧ iter 217 617109514145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68567723794 ↔ P 617109514145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 278955677. -/
theorem cell16_meet : iter 65 68567723794 = iter 65 617109514145 := by
  decide +kernel
/-- Cell 17 at j = 908: u = 224419 + 908*262144 = 238251171, B = 137232674578, arrivals 72/248. -/
theorem cell17_arrivals :
    iter 72 137232674578 = 1 ∧ iter 248 1235094071201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137232674578 ↔ P 1235094071201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 137232674578 = iter 247 1235094071201 := by
  decide +kernel
/-- Cell 18 at j = 908: u = 93347 + 908*524288 = 476146851, B = 274260586258, arrivals 184/184. -/
theorem cell18_arrivals :
    iter 184 274260586258 = 1 ∧ iter 184 2468345276321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274260586258 ↔ P 2468345276321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 62, value 12244508. -/
theorem cell18_meet : iter 62 274260586258 = iter 62 2468345276321 := by
  decide +kernel
/-- Cell 28 at j = 908: u = 409824419 + 908*452984832 = 411720051875, B = 237150749880082, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 237150749880082 = 1 ∧ iter 197 2134356748920737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237150749880082 ↔ P 2134356748920737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 94006911170. -/
theorem cell28_meet : iter 43 237150749880082 = iter 43 2134356748920737 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 908: [0, 1, 2, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1046098 ≠ iter k 9414881 ∧
    iter k 2092690 ≠ iter k 18834209 ∧
    iter k 4188178 ≠ iter k 37693601 ∧
    iter k 535949074 ≠ iter k 4823541665 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ908
