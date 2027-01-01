set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1144.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1144, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1144 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1144.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1144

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










/-- Cell 0 at j = 1144: u = 0 + 1144*2 = 2288, B = 1317970, arrivals 65/130. -/
theorem cell0_arrivals :
    iter 65 1317970 = 1 ∧ iter 130 11861729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1317970 ↔ P 11861729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1317970 ≠ iter k 11861729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1144: u = 1 + 1144*4 = 4577, B = 2636434, arrivals 123/85. -/
theorem cell1_arrivals :
    iter 123 2636434 = 1 ∧ iter 85 23727905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2636434 ↔ P 23727905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 2636434 = iter 122 23727905 := by
  decide +kernel
/-- Cell 2 at j = 1144: u = 7 + 1144*8 = 9159, B = 5275666, arrivals 70/100. -/
theorem cell2_arrivals :
    iter 70 5275666 = 1 ∧ iter 100 47480993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5275666 ↔ P 47480993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 5275666 = iter 99 47480993 := by
  decide +kernel
/-- Cell 3 at j = 1144: u = 11 + 1144*16 = 18315, B = 10549522, arrivals 144/163. -/
theorem cell3_arrivals :
    iter 144 10549522 = 1 ∧ iter 163 94945697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10549522 ↔ P 94945697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10549522 ≠ iter k 94945697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1144: u = 19 + 1144*32 = 36627, B = 21097234, arrivals 218/118. -/
theorem cell4_arrivals :
    iter 218 21097234 = 1 ∧ iter 118 189875105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21097234 ↔ P 189875105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 217, value 2. -/
theorem cell4_meet : iter 217 21097234 = iter 217 189875105 := by
  decide +kernel
/-- Cell 5 at j = 1144: u = 3 + 1144*64 = 73219, B = 42174226, arrivals 103/70. -/
theorem cell5_arrivals :
    iter 103 42174226 = 1 ∧ iter 70 379568033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42174226 ↔ P 379568033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42174226 ≠ iter k 379568033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1144: u = 99 + 1144*128 = 146531, B = 84401938, arrivals 90/204. -/
theorem cell6_arrivals :
    iter 90 84401938 = 1 ∧ iter 204 759617441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84401938 ↔ P 759617441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 84401938 = iter 203 759617441 := by
  decide +kernel
/-- Cell 7 at j = 1144: u = 35 + 1144*256 = 292899, B = 168709906, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 168709906 = 1 ∧ iter 105 1518389153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168709906 ↔ P 1518389153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16890041. -/
theorem cell7_meet : iter 16 168709906 = iter 16 1518389153 := by
  decide +kernel
/-- Cell 8 at j = 1144: u = 419 + 1144*512 = 586147, B = 337620754, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 337620754 = 1 ∧ iter 76 3038586785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337620754 ↔ P 3038586785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 25350149. -/
theorem cell8_meet : iter 18 337620754 = iter 18 3038586785 := by
  decide +kernel
/-- Cell 9 at j = 1144: u = 675 + 1144*1024 = 1172131, B = 675147538, arrivals 93/177. -/
theorem cell9_arrivals :
    iter 93 675147538 = 1 ∧ iter 177 6076327841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675147538 ↔ P 6076327841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 675147538 = iter 176 6076327841 := by
  decide +kernel
/-- Cell 10 at j = 1144: u = 163 + 1144*2048 = 2343075, B = 1349611282, arrivals 216/108. -/
theorem cell10_arrivals :
    iter 216 1349611282 = 1 ∧ iter 108 12146501537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1349611282 ↔ P 12146501537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 1349611282 = iter 215 12146501537 := by
  decide +kernel
/-- Cell 11 at j = 1144: u = 1187 + 1144*4096 = 4687011, B = 2699718418, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 2699718418 = 1 ∧ iter 125 24297465761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2699718418 ↔ P 24297465761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 72, value 3179. -/
theorem cell11_meet : iter 72 2699718418 = iter 72 24297465761 := by
  decide +kernel
/-- Cell 12 at j = 1144: u = 7331 + 1144*8192 = 9378979, B = 5402291986, arrivals 153/110. -/
theorem cell12_arrivals :
    iter 153 5402291986 = 1 ∧ iter 110 48620627873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5402291986 ↔ P 48620627873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5402291986 ≠ iter k 48620627873 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1144: u = 3235 + 1144*16384 = 18746531, B = 10798001938, arrivals 97/227. -/
theorem cell13_arrivals :
    iter 97 10798001938 = 1 ∧ iter 227 97182017441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10798001938 ↔ P 97182017441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 10798001938 = iter 226 97182017441 := by
  decide +kernel
/-- Cell 14 at j = 1144: u = 11427 + 1144*32768 = 37498019, B = 21598859026, arrivals 128/144. -/
theorem cell14_arrivals :
    iter 128 21598859026 = 1 ∧ iter 144 194389731233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21598859026 ↔ P 194389731233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 143, value 2. -/
theorem cell14_meet : iter 143 21598859026 = iter 143 194389731233 := by
  decide +kernel
/-- Cell 16 at j = 1144: u = 27811 + 1144*131072 = 149974179, B = 86385127186, arrivals 203/230. -/
theorem cell16_arrivals :
    iter 203 86385127186 = 1 ∧ iter 230 777466144673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86385127186 ↔ P 777466144673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 86385127186 ≠ iter k 777466144673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1144: u = 224419 + 1144*262144 = 300117155, B = 172867481362, arrivals 250/204. -/
theorem cell17_arrivals :
    iter 250 172867481362 = 1 ∧ iter 204 1555807332257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172867481362 ↔ P 1555807332257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 249, value 2. -/
theorem cell17_meet : iter 249 172867481362 = iter 249 1555807332257 := by
  decide +kernel
/-- Cell 18 at j = 1144: u = 93347 + 1144*524288 = 599878819, B = 345530199826, arrivals 102/224. -/
theorem cell18_arrivals :
    iter 102 345530199826 = 1 ∧ iter 224 3109771798433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345530199826 ↔ P 3109771798433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 345530199826 = iter 223 3109771798433 := by
  decide +kernel
/-- Cell 28 at j = 1144: u = 409824419 + 1144*452984832 = 518624472227, B = 298727696002834, arrivals 121/121. -/
theorem cell28_arrivals :
    iter 121 298727696002834 = 1 ∧ iter 121 2688549264025505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298727696002834 ↔ P 2688549264025505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 2775377450. -/
theorem cell28_meet : iter 50 298727696002834 = iter 50 2688549264025505 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1144: [0, 3, 5, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1317970 ≠ iter k 11861729 ∧
    iter k 10549522 ≠ iter k 94945697 ∧
    iter k 42174226 ≠ iter k 379568033 ∧
    iter k 5402291986 ≠ iter k 48620627873 ∧
    iter k 86385127186 ≠ iter k 777466144673 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1144
