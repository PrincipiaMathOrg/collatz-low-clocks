set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1880.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1880, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1880 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1880.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1880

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










/-- Cell 0 at j = 1880: u = 0 + 1880*2 = 3760, B = 2165842, arrivals 175/175. -/
theorem cell0_arrivals :
    iter 175 2165842 = 1 ∧ iter 175 19492577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2165842 ↔ P 19492577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 329690. -/
theorem cell0_meet : iter 36 2165842 = iter 36 19492577 := by
  decide +kernel
/-- Cell 1 at j = 1880: u = 1 + 1880*4 = 7521, B = 4332178, arrivals 73/165. -/
theorem cell1_arrivals :
    iter 73 4332178 = 1 ∧ iter 165 38989601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4332178 ↔ P 38989601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 164, value 2. -/
theorem cell1_meet : iter 164 4332178 = iter 164 38989601 := by
  decide +kernel
/-- Cell 2 at j = 1880: u = 7 + 1880*8 = 15047, B = 8667154, arrivals 82/223. -/
theorem cell2_arrivals :
    iter 82 8667154 = 1 ∧ iter 223 78004385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8667154 ↔ P 78004385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8667154 ≠ iter k 78004385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1880: u = 11 + 1880*16 = 30091, B = 17332498, arrivals 105/159. -/
theorem cell3_arrivals :
    iter 105 17332498 = 1 ∧ iter 159 155992481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17332498 ↔ P 155992481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 17332498 = iter 158 155992481 := by
  decide +kernel
/-- Cell 4 at j = 1880: u = 19 + 1880*32 = 60179, B = 34663186, arrivals 76/76. -/
theorem cell4_arrivals :
    iter 76 34663186 = 1 ∧ iter 76 311968673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34663186 ↔ P 311968673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 1464005. -/
theorem cell4_meet : iter 22 34663186 = iter 22 311968673 := by
  decide +kernel
/-- Cell 5 at j = 1880: u = 3 + 1880*64 = 120323, B = 69306130, arrivals 207/245. -/
theorem cell5_arrivals :
    iter 207 69306130 = 1 ∧ iter 245 623755169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69306130 ↔ P 623755169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 244, value 2. -/
theorem cell5_meet : iter 244 69306130 = iter 244 623755169 := by
  decide +kernel
/-- Cell 6 at j = 1880: u = 99 + 1880*128 = 240739, B = 138665746, arrivals 108/170. -/
theorem cell6_arrivals :
    iter 108 138665746 = 1 ∧ iter 170 1247991713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138665746 ↔ P 1247991713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 169, value 2. -/
theorem cell6_meet : iter 169 138665746 = iter 169 1247991713 := by
  decide +kernel
/-- Cell 7 at j = 1880: u = 35 + 1880*256 = 481315, B = 277237522, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 277237522 = 1 ∧ iter 109 2495137697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277237522 ↔ P 2495137697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27755057. -/
theorem cell7_meet : iter 16 277237522 = iter 16 2495137697 := by
  decide +kernel
/-- Cell 8 at j = 1880: u = 419 + 1880*512 = 962979, B = 554675986, arrivals 183/183. -/
theorem cell8_arrivals :
    iter 183 554675986 = 1 ∧ iter 183 4992083873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554675986 ↔ P 4992083873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 41647673. -/
theorem cell8_meet : iter 18 554675986 = iter 18 4992083873 := by
  decide +kernel
/-- Cell 9 at j = 1880: u = 675 + 1880*1024 = 1925795, B = 1109258002, arrivals 146/238. -/
theorem cell9_arrivals :
    iter 146 1109258002 = 1 ∧ iter 238 9983322017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1109258002 ↔ P 9983322017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 237, value 2. -/
theorem cell9_meet : iter 237 1109258002 = iter 237 9983322017 := by
  decide +kernel
/-- Cell 10 at j = 1880: u = 163 + 1880*2048 = 3850403, B = 2217832210, arrivals 112/258. -/
theorem cell10_arrivals :
    iter 112 2217832210 = 1 ∧ iter 258 19960489889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2217832210 ↔ P 19960489889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 257, value 2. -/
theorem cell10_meet : iter 257 2217832210 = iter 257 19960489889 := by
  decide +kernel
/-- Cell 11 at j = 1880: u = 1187 + 1880*4096 = 7701667, B = 4436160274, arrivals 113/159. -/
theorem cell11_arrivals :
    iter 113 4436160274 = 1 ∧ iter 159 39925442465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4436160274 ↔ P 39925442465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 158, value 2. -/
theorem cell11_meet : iter 158 4436160274 = iter 158 39925442465 := by
  decide +kernel
/-- Cell 12 at j = 1880: u = 7331 + 1880*8192 = 15408291, B = 8875175698, arrivals 233/233. -/
theorem cell12_arrivals :
    iter 233 8875175698 = 1 ∧ iter 233 79876581281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8875175698 ↔ P 79876581281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 43, value 10554401. -/
theorem cell12_meet : iter 43 8875175698 = iter 43 79876581281 := by
  decide +kernel
/-- Cell 13 at j = 1880: u = 3235 + 1880*16384 = 30805155, B = 17743769362, arrivals 242/188. -/
theorem cell13_arrivals :
    iter 242 17743769362 = 1 ∧ iter 188 159693924257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17743769362 ↔ P 159693924257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 241, value 2. -/
theorem cell13_meet : iter 241 17743769362 = iter 241 159693924257 := by
  decide +kernel
/-- Cell 14 at j = 1880: u = 11427 + 1880*32768 = 61615267, B = 35490393874, arrivals 113/113. -/
theorem cell14_arrivals :
    iter 113 35490393874 = 1 ∧ iter 113 319413544865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35490393874 ↔ P 319413544865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 3517112. -/
theorem cell14_meet : iter 45 35490393874 = iter 45 319413544865 := by
  decide +kernel
/-- Cell 16 at j = 1880: u = 27811 + 1880*131072 = 246443171, B = 141951266578, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 141951266578 = 1 ∧ iter 118 1277561399201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141951266578 ↔ P 1277561399201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 506427248. -/
theorem cell16_meet : iter 43 141951266578 = iter 43 1277561399201 := by
  decide +kernel
/-- Cell 17 at j = 1880: u = 224419 + 1880*262144 = 493055139, B = 283999760146, arrivals 119/100. -/
theorem cell17_arrivals :
    iter 119 283999760146 = 1 ∧ iter 100 2555997841313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283999760146 ↔ P 2555997841313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 283999760146 ≠ iter k 2555997841313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1880: u = 93347 + 1880*524288 = 985754787, B = 567794757394, arrivals 120/136. -/
theorem cell18_arrivals :
    iter 120 567794757394 = 1 ∧ iter 136 5110152816545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567794757394 ↔ P 5110152816545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 2. -/
theorem cell18_meet : iter 135 567794757394 = iter 135 5110152816545 := by
  decide +kernel
/-- Cell 28 at j = 1880: u = 409824419 + 1880*452984832 = 852021308579, B = 490764273741586, arrivals 282/282. -/
theorem cell28_arrivals :
    iter 282 490764273741586 = 1 ∧ iter 282 4416878463674273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490764273741586 ↔ P 4416878463674273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 115282779563. -/
theorem cell28_meet : iter 39 490764273741586 = iter 39 4416878463674273 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1880: [2, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8667154 ≠ iter k 78004385 ∧
    iter k 283999760146 ≠ iter k 2555997841313 :=
  ⟨cell2_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1880
