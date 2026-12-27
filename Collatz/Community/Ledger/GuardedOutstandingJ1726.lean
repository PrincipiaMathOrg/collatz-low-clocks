set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1726.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1726, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1726 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1726.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1726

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










/-- Cell 0 at j = 1726: u = 0 + 1726*2 = 3452, B = 1988434, arrivals 110/159. -/
theorem cell0_arrivals :
    iter 110 1988434 = 1 ∧ iter 159 17895905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1988434 ↔ P 17895905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1988434 ≠ iter k 17895905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1726: u = 1 + 1726*4 = 6905, B = 3977362, arrivals 111/84. -/
theorem cell1_arrivals :
    iter 111 3977362 = 1 ∧ iter 84 35796257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3977362 ↔ P 35796257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3977362 ≠ iter k 35796257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1726: u = 7 + 1726*8 = 13815, B = 7957522, arrivals 96/142. -/
theorem cell2_arrivals :
    iter 96 7957522 = 1 ∧ iter 142 71617697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7957522 ↔ P 71617697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 7957522 = iter 141 71617697 := by
  decide +kernel
/-- Cell 3 at j = 1726: u = 11 + 1726*16 = 27627, B = 15913234, arrivals 86/86. -/
theorem cell3_arrivals :
    iter 86 15913234 = 1 ∧ iter 86 143219105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15913234 ↔ P 143219105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 63, value 119. -/
theorem cell3_meet : iter 63 15913234 = iter 63 143219105 := by
  decide +kernel
/-- Cell 4 at j = 1726: u = 19 + 1726*32 = 55251, B = 31824658, arrivals 52/152. -/
theorem cell4_arrivals :
    iter 52 31824658 = 1 ∧ iter 152 286421921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31824658 ↔ P 286421921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 31824658 = iter 151 286421921 := by
  decide +kernel
/-- Cell 5 at j = 1726: u = 3 + 1726*64 = 110467, B = 63629074, arrivals 88/153. -/
theorem cell5_arrivals :
    iter 88 63629074 = 1 ∧ iter 153 572661665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63629074 ↔ P 572661665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 63629074 ≠ iter k 572661665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1726: u = 99 + 1726*128 = 221027, B = 127311634, arrivals 89/89. -/
theorem cell6_arrivals :
    iter 89 127311634 = 1 ∧ iter 89 1145804705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127311634 ↔ P 1145804705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 28388. -/
theorem cell6_meet : iter 47 127311634 = iter 47 1145804705 := by
  decide +kernel
/-- Cell 7 at j = 1726: u = 35 + 1726*256 = 441891, B = 254529298, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 254529298 = 1 ∧ iter 90 2290763681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254529298 ↔ P 2290763681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 67, value 119. -/
theorem cell7_meet : iter 67 254529298 = iter 67 2290763681 := by
  decide +kernel
/-- Cell 8 at j = 1726: u = 419 + 1726*512 = 884131, B = 509259538, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 509259538 = 1 ∧ iter 156 4583335841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509259538 ↔ P 4583335841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 57356390. -/
theorem cell8_meet : iter 19 509259538 = iter 19 4583335841 := by
  decide +kernel
/-- Cell 9 at j = 1726: u = 675 + 1726*1024 = 1768099, B = 1018425106, arrivals 157/195. -/
theorem cell9_arrivals :
    iter 157 1018425106 = 1 ∧ iter 195 9165825953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018425106 ↔ P 9165825953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 194, value 2. -/
theorem cell9_meet : iter 194 1018425106 = iter 194 9165825953 := by
  decide +kernel
/-- Cell 10 at j = 1726: u = 163 + 1726*2048 = 3535011, B = 2036166418, arrivals 120/188. -/
theorem cell10_arrivals :
    iter 120 2036166418 = 1 ∧ iter 188 18325497761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2036166418 ↔ P 18325497761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 187, value 2. -/
theorem cell10_meet : iter 187 2036166418 = iter 187 18325497761 := by
  decide +kernel
/-- Cell 11 at j = 1726: u = 1187 + 1726*4096 = 7070883, B = 4072828690, arrivals 151/151. -/
theorem cell11_arrivals :
    iter 151 4072828690 = 1 ∧ iter 151 36655458209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4072828690 ↔ P 36655458209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 36284726. -/
theorem cell11_meet : iter 29 4072828690 = iter 29 36655458209 := by
  decide +kernel
/-- Cell 12 at j = 1726: u = 7331 + 1726*8192 = 14146723, B = 8148512530, arrivals 179/125. -/
theorem cell12_arrivals :
    iter 179 8148512530 = 1 ∧ iter 125 73336612769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8148512530 ↔ P 73336612769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 8148512530 = iter 178 73336612769 := by
  decide +kernel
/-- Cell 13 at j = 1726: u = 3235 + 1726*16384 = 28282019, B = 16290443026, arrivals 264/134. -/
theorem cell13_arrivals :
    iter 264 16290443026 = 1 ∧ iter 134 146613987233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16290443026 ↔ P 146613987233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 263, value 2. -/
theorem cell13_meet : iter 263 16290443026 = iter 263 146613987233 := by
  decide +kernel
/-- Cell 14 at j = 1726: u = 11427 + 1726*32768 = 56568995, B = 32583741202, arrivals 97/192. -/
theorem cell14_arrivals :
    iter 97 32583741202 = 1 ∧ iter 192 293253670817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32583741202 ↔ P 293253670817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32583741202 ≠ iter k 293253670817 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1726: u = 27811 + 1726*131072 = 226258083, B = 130324655890, arrivals 126/202. -/
theorem cell16_arrivals :
    iter 126 130324655890 = 1 ∧ iter 202 1172921903009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130324655890 ↔ P 1172921903009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 201, value 2. -/
theorem cell16_meet : iter 201 130324655890 = iter 201 1172921903009 := by
  decide +kernel
/-- Cell 17 at j = 1726: u = 224419 + 1726*262144 = 452684963, B = 260746538770, arrivals 157/138. -/
theorem cell17_arrivals :
    iter 157 260746538770 = 1 ∧ iter 138 2346718848929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260746538770 ↔ P 2346718848929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 260746538770 ≠ iter k 2346718848929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1726: u = 93347 + 1726*524288 = 905014435, B = 521288314642, arrivals 177/242. -/
theorem cell18_arrivals :
    iter 177 521288314642 = 1 ∧ iter 242 4691594831777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521288314642 ↔ P 4691594831777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 521288314642 ≠ iter k 4691594831777 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1726: u = 409824419 + 1726*452984832 = 782261644451, B = 450582707203858, arrivals 163/163. -/
theorem cell28_arrivals :
    iter 163 450582707203858 = 1 ∧ iter 163 4055244364834721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450582707203858 ↔ P 4055244364834721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 18837948260. -/
theorem cell28_meet : iter 51 450582707203858 = iter 51 4055244364834721 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1726: [0, 1, 5, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1988434 ≠ iter k 17895905 ∧
    iter k 3977362 ≠ iter k 35796257 ∧
    iter k 63629074 ≠ iter k 572661665 ∧
    iter k 32583741202 ≠ iter k 293253670817 ∧
    iter k 260746538770 ≠ iter k 2346718848929 ∧
    iter k 521288314642 ≠ iter k 4691594831777 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1726
