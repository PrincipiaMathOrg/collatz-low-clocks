set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 646.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 646, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 646 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 646.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ646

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










/-- Cell 0 at j = 646: u = 0 + 646*2 = 1292, B = 744274, arrivals 118/80. -/
theorem cell0_arrivals :
    iter 118 744274 = 1 ∧ iter 80 6698465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744274 ↔ P 6698465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 744274 = iter 117 6698465 := by
  decide +kernel
/-- Cell 1 at j = 646: u = 1 + 646*4 = 2585, B = 1489042, arrivals 81/81. -/
theorem cell1_arrivals :
    iter 81 1489042 = 1 ∧ iter 81 13401377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1489042 ↔ P 13401377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 1208864. -/
theorem cell1_meet : iter 32 1489042 = iter 32 13401377 := by
  decide +kernel
/-- Cell 2 at j = 646: u = 7 + 646*8 = 5175, B = 2980882, arrivals 82/120. -/
theorem cell2_arrivals :
    iter 82 2980882 = 1 ∧ iter 120 26827937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2980882 ↔ P 26827937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 2980882 = iter 119 26827937 := by
  decide +kernel
/-- Cell 3 at j = 646: u = 11 + 646*16 = 10347, B = 5959954, arrivals 86/121. -/
theorem cell3_arrivals :
    iter 86 5959954 = 1 ∧ iter 121 53639585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5959954 ↔ P 53639585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5959954 ≠ iter k 53639585 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 646: u = 19 + 646*32 = 20691, B = 11918098, arrivals 84/87. -/
theorem cell4_arrivals :
    iter 84 11918098 = 1 ∧ iter 87 107262881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11918098 ↔ P 107262881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11918098 ≠ iter k 107262881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 646: u = 3 + 646*64 = 41347, B = 23815954, arrivals 188/85. -/
theorem cell5_arrivals :
    iter 188 23815954 = 1 ∧ iter 85 214343585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23815954 ↔ P 214343585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 23815954 ≠ iter k 214343585 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 646: u = 99 + 646*128 = 82787, B = 47685394, arrivals 162/113. -/
theorem cell6_arrivals :
    iter 162 47685394 = 1 ∧ iter 113 429168545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47685394 ↔ P 429168545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 47685394 ≠ iter k 429168545 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 646: u = 35 + 646*256 = 165411, B = 95276818, arrivals 114/125. -/
theorem cell7_arrivals :
    iter 114 95276818 = 1 ∧ iter 125 857491361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95276818 ↔ P 857491361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 95276818 ≠ iter k 857491361 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 646: u = 419 + 646*512 = 331171, B = 190754578, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 190754578 = 1 ∧ iter 88 1716791201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190754578 ↔ P 1716791201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 4531808. -/
theorem cell8_meet : iter 26 190754578 = iter 26 1716791201 := by
  decide +kernel
/-- Cell 9 at j = 646: u = 675 + 646*1024 = 662179, B = 381415186, arrivals 92/154. -/
theorem cell9_arrivals :
    iter 92 381415186 = 1 ∧ iter 154 3432736673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381415186 ↔ P 3432736673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 381415186 = iter 153 3432736673 := by
  decide +kernel
/-- Cell 10 at j = 646: u = 163 + 646*2048 = 1323171, B = 762146578, arrivals 136/201. -/
theorem cell10_arrivals :
    iter 136 762146578 = 1 ∧ iter 201 6859319201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762146578 ↔ P 6859319201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 762146578 ≠ iter k 6859319201 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 646: u = 1187 + 646*4096 = 2647203, B = 1524789010, arrivals 194/121. -/
theorem cell11_arrivals :
    iter 194 1524789010 = 1 ∧ iter 121 13723101089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1524789010 ↔ P 13723101089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1524789010 ≠ iter k 13723101089 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 646: u = 7331 + 646*8192 = 5299363, B = 3052433170, arrivals 92/130. -/
theorem cell12_arrivals :
    iter 92 3052433170 = 1 ∧ iter 130 27471898529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3052433170 ↔ P 27471898529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 129, value 2. -/
theorem cell12_meet : iter 129 3052433170 = iter 129 27471898529 := by
  decide +kernel
/-- Cell 13 at j = 646: u = 3235 + 646*16384 = 10587299, B = 6098284306, arrivals 177/177. -/
theorem cell13_arrivals :
    iter 177 6098284306 = 1 ∧ iter 177 54884558753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6098284306 ↔ P 54884558753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 162, value 38. -/
theorem cell13_meet : iter 162 6098284306 = iter 162 54884558753 := by
  decide +kernel
/-- Cell 14 at j = 646: u = 11427 + 646*32768 = 21179555, B = 12199423762, arrivals 121/197. -/
theorem cell14_arrivals :
    iter 121 12199423762 = 1 ∧ iter 197 109794813857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12199423762 ↔ P 109794813857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 12199423762 = iter 196 109794813857 := by
  decide +kernel
/-- Cell 16 at j = 646: u = 27811 + 646*131072 = 84700323, B = 48787386130, arrivals 180/264. -/
theorem cell16_arrivals :
    iter 180 48787386130 = 1 ∧ iter 264 439086475169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48787386130 ↔ P 439086475169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 263, value 2. -/
theorem cell16_meet : iter 263 48787386130 = iter 263 439086475169 := by
  decide +kernel
/-- Cell 17 at j = 646: u = 224419 + 646*262144 = 169569443, B = 97671999250, arrivals 173/162. -/
theorem cell17_arrivals :
    iter 173 97671999250 = 1 ∧ iter 162 879047993249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97671999250 ↔ P 879047993249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 97671999250 ≠ iter k 879047993249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 646: u = 93347 + 646*524288 = 338783395, B = 195139235602, arrivals 247/247. -/
theorem cell18_arrivals :
    iter 247 195139235602 = 1 ∧ iter 247 1756253120417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195139235602 ↔ P 1756253120417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 41, value 34379327. -/
theorem cell18_meet : iter 41 195139235602 = iter 41 1756253120417 := by
  decide +kernel
/-- Cell 28 at j = 646: u = 409824419 + 646*452984832 = 293038025891, B = 168789902913298, arrivals 187/271. -/
theorem cell28_arrivals :
    iter 187 168789902913298 = 1 ∧ iter 271 1519109126219681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168789902913298 ↔ P 1519109126219681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 168789902913298 = iter 270 1519109126219681 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 646: [3, 4, 5, 6, 7, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5959954 ≠ iter k 53639585 ∧
    iter k 11918098 ≠ iter k 107262881 ∧
    iter k 23815954 ≠ iter k 214343585 ∧
    iter k 47685394 ≠ iter k 429168545 ∧
    iter k 95276818 ≠ iter k 857491361 ∧
    iter k 762146578 ≠ iter k 6859319201 ∧
    iter k 1524789010 ≠ iter k 13723101089 ∧
    iter k 97671999250 ≠ iter k 879047993249 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ646
