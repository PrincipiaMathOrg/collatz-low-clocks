set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3647.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3647, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3647 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3647.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3647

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










/-- Cell 0 at j = 3647: u = 0 + 3647*2 = 7294, B = 4201426, arrivals 65/168. -/
theorem cell0_arrivals :
    iter 65 4201426 = 1 ∧ iter 168 37812833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4201426 ↔ P 37812833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4201426 ≠ iter k 37812833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3647: u = 1 + 3647*4 = 14589, B = 8403346, arrivals 66/74. -/
theorem cell1_arrivals :
    iter 66 8403346 = 1 ∧ iter 74 75630113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8403346 ↔ P 75630113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 2. -/
theorem cell1_meet : iter 73 8403346 = iter 73 75630113 := by
  decide +kernel
/-- Cell 2 at j = 3647: u = 7 + 3647*8 = 29183, B = 16809490, arrivals 170/170. -/
theorem cell2_arrivals :
    iter 170 16809490 = 1 ∧ iter 170 151285409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16809490 ↔ P 151285409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 1137206. -/
theorem cell2_meet : iter 34 16809490 = iter 34 151285409 := by
  decide +kernel
/-- Cell 3 at j = 3647: u = 11 + 3647*16 = 58363, B = 33617170, arrivals 160/68. -/
theorem cell3_arrivals :
    iter 160 33617170 = 1 ∧ iter 68 302554529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33617170 ↔ P 302554529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 33617170 = iter 159 302554529 := by
  decide +kernel
/-- Cell 4 at j = 3647: u = 19 + 3647*32 = 116723, B = 67232530, arrivals 172/161. -/
theorem cell4_arrivals :
    iter 172 67232530 = 1 ∧ iter 161 605092769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67232530 ↔ P 605092769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67232530 ≠ iter k 605092769 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3647: u = 3 + 3647*64 = 233411, B = 134444818, arrivals 173/116. -/
theorem cell5_arrivals :
    iter 173 134444818 = 1 ∧ iter 116 1210003361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134444818 ↔ P 1210003361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 134444818 ≠ iter k 1210003361 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3647: u = 99 + 3647*128 = 466915, B = 268943122, arrivals 182/109. -/
theorem cell6_arrivals :
    iter 182 268943122 = 1 ∧ iter 109 2420488097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268943122 ↔ P 2420488097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 268943122 ≠ iter k 2420488097 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3647: u = 35 + 3647*256 = 933667, B = 537792274, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 537792274 = 1 ∧ iter 156 4840130465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537792274 ↔ P 4840130465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 121139894. -/
theorem cell7_meet : iter 18 537792274 = iter 18 4840130465 := by
  decide +kernel
/-- Cell 8 at j = 3647: u = 419 + 3647*512 = 1867683, B = 1075785490, arrivals 95/111. -/
theorem cell8_arrivals :
    iter 95 1075785490 = 1 ∧ iter 111 9682069409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075785490 ↔ P 9682069409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 110, value 2. -/
theorem cell8_meet : iter 110 1075785490 = iter 110 9682069409 := by
  decide +kernel
/-- Cell 9 at j = 3647: u = 675 + 3647*1024 = 3735203, B = 2151477010, arrivals 158/196. -/
theorem cell9_arrivals :
    iter 158 2151477010 = 1 ∧ iter 196 19363293089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2151477010 ↔ P 19363293089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 195, value 2. -/
theorem cell9_meet : iter 195 2151477010 = iter 195 19363293089 := by
  decide +kernel
/-- Cell 10 at j = 3647: u = 163 + 3647*2048 = 7469219, B = 4302270226, arrivals 178/197. -/
theorem cell10_arrivals :
    iter 178 4302270226 = 1 ∧ iter 197 38720432033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4302270226 ↔ P 38720432033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4302270226 ≠ iter k 38720432033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3647: u = 1187 + 3647*4096 = 14939299, B = 8605036306, arrivals 103/187. -/
theorem cell11_arrivals :
    iter 103 8605036306 = 1 ∧ iter 187 77445326753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8605036306 ↔ P 77445326753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8605036306 = iter 186 77445326753 := by
  decide +kernel
/-- Cell 12 at j = 3647: u = 7331 + 3647*8192 = 29883555, B = 17212927762, arrivals 123/123. -/
theorem cell12_arrivals :
    iter 123 17212927762 = 1 ∧ iter 123 154916349857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17212927762 ↔ P 154916349857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 62, value 6916322. -/
theorem cell12_meet : iter 62 17212927762 = iter 62 154916349857 := by
  decide +kernel
/-- Cell 13 at j = 3647: u = 3235 + 3647*16384 = 59755683, B = 34419273490, arrivals 227/162. -/
theorem cell13_arrivals :
    iter 227 34419273490 = 1 ∧ iter 162 309773461409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34419273490 ↔ P 309773461409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34419273490 ≠ iter k 309773461409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3647: u = 11427 + 3647*32768 = 119516323, B = 68841402130, arrivals 117/190. -/
theorem cell14_arrivals :
    iter 117 68841402130 = 1 ∧ iter 190 619572619169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68841402130 ↔ P 619572619169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68841402130 ≠ iter k 619572619169 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3647: u = 27811 + 3647*131072 = 478047395, B = 275355299602, arrivals 230/230. -/
theorem cell16_arrivals :
    iter 230 275355299602 = 1 ∧ iter 230 2478197696417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275355299602 ↔ P 2478197696417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 142, value 3341. -/
theorem cell16_meet : iter 142 275355299602 = iter 142 2478197696417 := by
  decide +kernel
/-- Cell 17 at j = 3647: u = 224419 + 3647*262144 = 956263587, B = 550807826194, arrivals 193/250. -/
theorem cell17_arrivals :
    iter 193 550807826194 = 1 ∧ iter 250 4957270435745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550807826194 ↔ P 4957270435745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 550807826194 ≠ iter k 4957270435745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3647: u = 93347 + 3647*524288 = 1912171683, B = 1101410889490, arrivals 129/129. -/
theorem cell18_arrivals :
    iter 129 1101410889490 = 1 ∧ iter 129 9912698005409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101410889490 ↔ P 9912698005409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 902. -/
theorem cell18_meet : iter 92 1101410889490 = iter 92 9912698005409 := by
  decide +kernel
/-- Cell 28 at j = 3647: u = 409824419 + 3647*452984832 = 1652445506723, B = 951808611872530, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 951808611872530 = 1 ∧ iter 256 8566277506852769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951808611872530 ↔ P 8566277506852769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 62883059033. -/
theorem cell28_meet : iter 44 951808611872530 = iter 44 8566277506852769 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3647: [0, 4, 5, 6, 10, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4201426 ≠ iter k 37812833 ∧
    iter k 67232530 ≠ iter k 605092769 ∧
    iter k 134444818 ≠ iter k 1210003361 ∧
    iter k 268943122 ≠ iter k 2420488097 ∧
    iter k 4302270226 ≠ iter k 38720432033 ∧
    iter k 34419273490 ≠ iter k 309773461409 ∧
    iter k 68841402130 ≠ iter k 619572619169 ∧
    iter k 550807826194 ≠ iter k 4957270435745 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3647
