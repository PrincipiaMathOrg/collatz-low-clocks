set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3520.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3520, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3520 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3520.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3520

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










/-- Cell 0 at j = 3520: u = 0 + 3520*2 = 7040, B = 4055122, arrivals 130/111. -/
theorem cell0_arrivals :
    iter 130 4055122 = 1 ∧ iter 111 36496097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4055122 ↔ P 36496097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4055122 ≠ iter k 36496097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3520: u = 1 + 3520*4 = 14081, B = 8110738, arrivals 150/142. -/
theorem cell1_arrivals :
    iter 150 8110738 = 1 ∧ iter 142 72996641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8110738 ↔ P 72996641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 8110738 = iter 149 72996641 := by
  decide +kernel
/-- Cell 2 at j = 3520: u = 7 + 3520*8 = 28167, B = 16224274, arrivals 62/124. -/
theorem cell2_arrivals :
    iter 62 16224274 = 1 ∧ iter 124 146018465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16224274 ↔ P 146018465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 16224274 = iter 123 146018465 := by
  decide +kernel
/-- Cell 3 at j = 3520: u = 11 + 3520*16 = 56331, B = 32446738, arrivals 98/163. -/
theorem cell3_arrivals :
    iter 98 32446738 = 1 ∧ iter 163 292020641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32446738 ↔ P 292020641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32446738 ≠ iter k 292020641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3520: u = 19 + 3520*32 = 112659, B = 64891666, arrivals 126/148. -/
theorem cell4_arrivals :
    iter 126 64891666 = 1 ∧ iter 148 584024993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64891666 ↔ P 584024993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 64891666 = iter 147 584024993 := by
  decide +kernel
/-- Cell 5 at j = 3520: u = 3 + 3520*64 = 225283, B = 129763090, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 129763090 = 1 ∧ iter 135 1167867809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129763090 ↔ P 1167867809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 14614832. -/
theorem cell5_meet : iter 19 129763090 = iter 19 1167867809 := by
  decide +kernel
/-- Cell 6 at j = 3520: u = 99 + 3520*128 = 450659, B = 259579666, arrivals 101/193. -/
theorem cell6_arrivals :
    iter 101 259579666 = 1 ∧ iter 193 2336216993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259579666 ↔ P 2336216993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 192, value 2. -/
theorem cell6_meet : iter 192 259579666 = iter 192 2336216993 := by
  decide +kernel
/-- Cell 7 at j = 3520: u = 35 + 3520*256 = 901155, B = 519065362, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 519065362 = 1 ∧ iter 156 4671588257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519065362 ↔ P 4671588257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51965147. -/
theorem cell7_meet : iter 16 519065362 = iter 16 4671588257 := by
  decide +kernel
/-- Cell 8 at j = 3520: u = 419 + 3520*512 = 1802659, B = 1038331666, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 1038331666 = 1 ∧ iter 130 9344984993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038331666 ↔ P 9344984993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 77962808. -/
theorem cell8_meet : iter 18 1038331666 = iter 18 9344984993 := by
  decide +kernel
/-- Cell 9 at j = 3520: u = 675 + 3520*1024 = 3605155, B = 2076569362, arrivals 131/104. -/
theorem cell9_arrivals :
    iter 131 2076569362 = 1 ∧ iter 104 18689124257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2076569362 ↔ P 18689124257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2076569362 ≠ iter k 18689124257 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3520: u = 163 + 3520*2048 = 7209123, B = 4152454930, arrivals 105/170. -/
theorem cell10_arrivals :
    iter 105 4152454930 = 1 ∧ iter 170 37372094369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4152454930 ↔ P 37372094369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4152454930 ≠ iter k 37372094369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3520: u = 1187 + 3520*4096 = 14419107, B = 8305405714, arrivals 106/160. -/
theorem cell11_arrivals :
    iter 106 8305405714 = 1 ∧ iter 160 74748651425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8305405714 ↔ P 74748651425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8305405714 = iter 159 74748651425 := by
  decide +kernel
/-- Cell 12 at j = 3520: u = 7331 + 3520*8192 = 28843171, B = 16613666578, arrivals 218/199. -/
theorem cell12_arrivals :
    iter 218 16613666578 = 1 ∧ iter 199 149522999201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16613666578 ↔ P 149522999201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16613666578 ≠ iter k 149522999201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3520: u = 3235 + 3520*16384 = 57674915, B = 33220751122, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 33220751122 = 1 ∧ iter 162 298986760097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33220751122 ↔ P 298986760097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 20. -/
theorem cell13_meet : iter 156 33220751122 = iter 156 298986760097 := by
  decide +kernel
/-- Cell 14 at j = 3520: u = 11427 + 3520*32768 = 115354787, B = 66444357394, arrivals 109/144. -/
theorem cell14_arrivals :
    iter 109 66444357394 = 1 ∧ iter 144 597999216545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66444357394 ↔ P 597999216545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66444357394 ≠ iter k 597999216545 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3520: u = 27811 + 3520*131072 = 461401251, B = 265767120658, arrivals 146/176. -/
theorem cell16_arrivals :
    iter 146 265767120658 = 1 ∧ iter 176 2391904085921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265767120658 ↔ P 2391904085921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 265767120658 = iter 175 2391904085921 := by
  decide +kernel
/-- Cell 17 at j = 3520: u = 224419 + 3520*262144 = 922971299, B = 531631468306, arrivals 161/161. -/
theorem cell17_arrivals :
    iter 161 531631468306 = 1 ∧ iter 161 4784683214753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531631468306 ↔ P 4784683214753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 76, value 3168236. -/
theorem cell17_meet : iter 76 531631468306 = iter 76 4784683214753 := by
  decide +kernel
/-- Cell 18 at j = 3520: u = 93347 + 3520*524288 = 1845587107, B = 1063058173714, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 1063058173714 = 1 ∧ iter 148 9567523563425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063058173714 ↔ P 9567523563425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 138, value 11. -/
theorem cell18_meet : iter 138 1063058173714 = iter 138 9567523563425 := by
  decide +kernel
/-- Cell 28 at j = 3520: u = 409824419 + 3520*452984832 = 1594916433059, B = 918671865442066, arrivals 210/340. -/
theorem cell28_arrivals :
    iter 210 918671865442066 = 1 ∧ iter 340 8268046788978593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918671865442066 ↔ P 8268046788978593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 339, value 2. -/
theorem cell28_meet : iter 339 918671865442066 = iter 339 8268046788978593 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3520: [0, 3, 9, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4055122 ≠ iter k 36496097 ∧
    iter k 32446738 ≠ iter k 292020641 ∧
    iter k 2076569362 ≠ iter k 18689124257 ∧
    iter k 4152454930 ≠ iter k 37372094369 ∧
    iter k 16613666578 ≠ iter k 149522999201 ∧
    iter k 66444357394 ≠ iter k 597999216545 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3520
