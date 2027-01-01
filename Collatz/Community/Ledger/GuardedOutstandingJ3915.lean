set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3915.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3915, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3915 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3915.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3915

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










/-- Cell 0 at j = 3915: u = 0 + 3915*2 = 7830, B = 4510162, arrivals 62/203. -/
theorem cell0_arrivals :
    iter 62 4510162 = 1 ∧ iter 203 40591457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4510162 ↔ P 40591457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4510162 ≠ iter k 40591457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3915: u = 1 + 3915*4 = 15661, B = 9020818, arrivals 93/166. -/
theorem cell1_arrivals :
    iter 93 9020818 = 1 ∧ iter 166 81187361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9020818 ↔ P 81187361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9020818 ≠ iter k 81187361 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3915: u = 7 + 3915*8 = 31327, B = 18044434, arrivals 167/148. -/
theorem cell2_arrivals :
    iter 167 18044434 = 1 ∧ iter 148 162399905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18044434 ↔ P 162399905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18044434 ≠ iter k 162399905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3915: u = 11 + 3915*16 = 62651, B = 36087058, arrivals 79/79. -/
theorem cell3_arrivals :
    iter 79 36087058 = 1 ∧ iter 79 324783521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36087058 ↔ P 324783521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 57, value 1910. -/
theorem cell3_meet : iter 57 36087058 = iter 57 324783521 := by
  decide +kernel
/-- Cell 4 at j = 3915: u = 19 + 3915*32 = 125299, B = 72172306, arrivals 80/169. -/
theorem cell4_arrivals :
    iter 80 72172306 = 1 ∧ iter 169 649550753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72172306 ↔ P 649550753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72172306 ≠ iter k 649550753 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3915: u = 3 + 3915*64 = 250563, B = 144324370, arrivals 151/197. -/
theorem cell5_arrivals :
    iter 151 144324370 = 1 ∧ iter 197 1298919329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144324370 ↔ P 1298919329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 144324370 = iter 196 1298919329 := by
  decide +kernel
/-- Cell 6 at j = 3915: u = 99 + 3915*128 = 501219, B = 288702226, arrivals 117/82. -/
theorem cell6_arrivals :
    iter 117 288702226 = 1 ∧ iter 82 2598320033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288702226 ↔ P 2598320033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 288702226 ≠ iter k 2598320033 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3915: u = 35 + 3915*256 = 1002275, B = 577310482, arrivals 210/88. -/
theorem cell7_arrivals :
    iter 210 577310482 = 1 ∧ iter 88 5195794337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577310482 ↔ P 5195794337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 209, value 2. -/
theorem cell7_meet : iter 209 577310482 = iter 209 5195794337 := by
  decide +kernel
/-- Cell 8 at j = 3915: u = 419 + 3915*512 = 2004899, B = 1154821906, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1154821906 = 1 ∧ iter 146 10393397153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154821906 ↔ P 10393397153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 8680736. -/
theorem cell8_meet : iter 34 1154821906 = iter 34 10393397153 := by
  decide +kernel
/-- Cell 9 at j = 3915: u = 675 + 3915*1024 = 4009635, B = 2309549842, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 2309549842 = 1 ∧ iter 117 20785948577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2309549842 ↔ P 20785948577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 20575721. -/
theorem cell9_meet : iter 29 2309549842 = iter 29 20785948577 := by
  decide +kernel
/-- Cell 10 at j = 3915: u = 163 + 3915*2048 = 8018083, B = 4618415890, arrivals 156/259. -/
theorem cell10_arrivals :
    iter 156 4618415890 = 1 ∧ iter 259 41565743009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4618415890 ↔ P 41565743009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4618415890 ≠ iter k 41565743009 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3915: u = 1187 + 3915*4096 = 16037027, B = 9237327634, arrivals 176/260. -/
theorem cell11_arrivals :
    iter 176 9237327634 = 1 ∧ iter 260 83135948705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9237327634 ↔ P 83135948705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 259, value 2. -/
theorem cell11_meet : iter 259 9237327634 = iter 259 83135948705 := by
  decide +kernel
/-- Cell 12 at j = 3915: u = 7331 + 3915*8192 = 32079011, B = 18477510418, arrivals 242/188. -/
theorem cell12_arrivals :
    iter 242 18477510418 = 1 ∧ iter 188 166297593761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18477510418 ↔ P 166297593761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 241, value 2. -/
theorem cell12_meet : iter 241 18477510418 = iter 241 166297593761 := by
  decide +kernel
/-- Cell 13 at j = 3915: u = 3235 + 3915*16384 = 64146595, B = 36948438802, arrivals 186/186. -/
theorem cell13_arrivals :
    iter 186 36948438802 = 1 ∧ iter 186 332535949217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36948438802 ↔ P 332535949217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 69671. -/
theorem cell13_meet : iter 84 36948438802 = iter 84 332535949217 := by
  decide +kernel
/-- Cell 14 at j = 3915: u = 11427 + 3915*32768 = 128298147, B = 73899732754, arrivals 95/187. -/
theorem cell14_arrivals :
    iter 95 73899732754 = 1 ∧ iter 187 665097594785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73899732754 ↔ P 665097594785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 73899732754 = iter 186 665097594785 := by
  decide +kernel
/-- Cell 16 at j = 3915: u = 27811 + 3915*131072 = 513174691, B = 295588622098, arrivals 162/78. -/
theorem cell16_arrivals :
    iter 162 295588622098 = 1 ∧ iter 78 2660297598881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295588622098 ↔ P 2660297598881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 295588622098 = iter 161 2660297598881 := by
  decide +kernel
/-- Cell 17 at j = 3915: u = 224419 + 3915*262144 = 1026518179, B = 591274471186, arrivals 155/209. -/
theorem cell17_arrivals :
    iter 155 591274471186 = 1 ∧ iter 209 5321470240673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591274471186 ↔ P 5321470240673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 591274471186 = iter 208 5321470240673 := by
  decide +kernel
/-- Cell 18 at j = 3915: u = 93347 + 3915*524288 = 2052680867, B = 1182344179474, arrivals 126/248. -/
theorem cell18_arrivals :
    iter 126 1182344179474 = 1 ∧ iter 248 10641097615265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182344179474 ↔ P 10641097615265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1182344179474 = iter 247 10641097615265 := by
  decide +kernel
/-- Cell 28 at j = 3915: u = 409824419 + 3915*452984832 = 1773845441699, B = 1021734974418706, arrivals 253/272. -/
theorem cell28_arrivals :
    iter 253 1021734974418706 = 1 ∧ iter 272 9195614769768353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021734974418706 ↔ P 9195614769768353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1021734974418706 ≠ iter k 9195614769768353 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3915: [0, 1, 2, 4, 6, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4510162 ≠ iter k 40591457 ∧
    iter k 9020818 ≠ iter k 81187361 ∧
    iter k 18044434 ≠ iter k 162399905 ∧
    iter k 72172306 ≠ iter k 649550753 ∧
    iter k 288702226 ≠ iter k 2598320033 ∧
    iter k 4618415890 ≠ iter k 41565743009 ∧
    iter k 1021734974418706 ≠ iter k 9195614769768353 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3915
