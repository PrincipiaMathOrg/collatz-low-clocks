set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2633.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2633, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2633 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2633.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2633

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










/-- Cell 0 at j = 2633: u = 0 + 2633*2 = 5266, B = 3033298, arrivals 158/139. -/
theorem cell0_arrivals :
    iter 158 3033298 = 1 ∧ iter 139 27299681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3033298 ↔ P 27299681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3033298 ≠ iter k 27299681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2633: u = 1 + 2633*4 = 10533, B = 6067090, arrivals 91/148. -/
theorem cell1_arrivals :
    iter 91 6067090 = 1 ∧ iter 148 54603809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6067090 ↔ P 54603809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6067090 ≠ iter k 54603809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2633: u = 7 + 2633*8 = 21071, B = 12136978, arrivals 92/103. -/
theorem cell2_arrivals :
    iter 92 12136978 = 1 ∧ iter 103 109232801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12136978 ↔ P 109232801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12136978 ≠ iter k 109232801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2633: u = 11 + 2633*16 = 42139, B = 24272146, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 24272146 = 1 ∧ iter 93 218449313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24272146 ↔ P 218449313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 13700. -/
theorem cell3_meet : iter 52 24272146 = iter 52 218449313 := by
  decide +kernel
/-- Cell 4 at j = 2633: u = 19 + 2633*32 = 84275, B = 48542482, arrivals 151/151. -/
theorem cell4_arrivals :
    iter 151 48542482 = 1 ∧ iter 151 436882337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48542482 ↔ P 436882337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 4926035. -/
theorem cell4_meet : iter 35 48542482 = iter 35 436882337 := by
  decide +kernel
/-- Cell 5 at j = 2633: u = 3 + 2633*64 = 168515, B = 97064722, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 97064722 = 1 ∧ iter 98 873582497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97064722 ↔ P 873582497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 124523588. -/
theorem cell5_meet : iter 25 97064722 = iter 25 873582497 := by
  decide +kernel
/-- Cell 6 at j = 2633: u = 99 + 2633*128 = 337123, B = 194182930, arrivals 96/96. -/
theorem cell6_arrivals :
    iter 96 194182930 = 1 ∧ iter 96 1747646369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194182930 ↔ P 1747646369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 32805371. -/
theorem cell6_meet : iter 20 194182930 = iter 20 1747646369 := by
  decide +kernel
/-- Cell 7 at j = 2633: u = 35 + 2633*256 = 674083, B = 388271890, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 388271890 = 1 ∧ iter 173 3494447009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388271890 ↔ P 3494447009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 58306547. -/
theorem cell7_meet : iter 17 388271890 = iter 17 3494447009 := by
  decide +kernel
/-- Cell 8 at j = 2633: u = 419 + 2633*512 = 1348515, B = 776744722, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 776744722 = 1 ∧ iter 147 6990702497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776744722 ↔ P 6990702497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 43741226. -/
theorem cell8_meet : iter 20 776744722 = iter 20 6990702497 := by
  decide +kernel
/-- Cell 9 at j = 2633: u = 675 + 2633*1024 = 2696867, B = 1553395474, arrivals 83/83. -/
theorem cell9_arrivals :
    iter 83 1553395474 = 1 ∧ iter 83 13980559265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1553395474 ↔ P 13980559265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 43738580. -/
theorem cell9_meet : iter 21 1553395474 = iter 21 13980559265 := by
  decide +kernel
/-- Cell 10 at j = 2633: u = 163 + 2633*2048 = 5392547, B = 3106107154, arrivals 149/168. -/
theorem cell10_arrivals :
    iter 149 3106107154 = 1 ∧ iter 168 27954964385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3106107154 ↔ P 27954964385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3106107154 ≠ iter k 27954964385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2633: u = 1187 + 2633*4096 = 10785955, B = 6212710162, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 6212710162 = 1 ∧ iter 158 55914391457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6212710162 ↔ P 55914391457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 41511656. -/
theorem cell11_meet : iter 31 6212710162 = iter 31 55914391457 := by
  decide +kernel
/-- Cell 12 at j = 2633: u = 7331 + 2633*8192 = 21576867, B = 12428275474, arrivals 178/189. -/
theorem cell12_arrivals :
    iter 178 12428275474 = 1 ∧ iter 189 111854479265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12428275474 ↔ P 111854479265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12428275474 ≠ iter k 111854479265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2633: u = 3235 + 2633*16384 = 43142307, B = 24849968914, arrivals 244/152. -/
theorem cell13_arrivals :
    iter 244 24849968914 = 1 ∧ iter 152 223649720225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24849968914 ↔ P 223649720225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 243, value 2. -/
theorem cell13_meet : iter 243 24849968914 = iter 243 223649720225 := by
  decide +kernel
/-- Cell 14 at j = 2633: u = 11427 + 2633*32768 = 86289571, B = 49702792978, arrivals 226/153. -/
theorem cell14_arrivals :
    iter 226 49702792978 = 1 ∧ iter 153 447325136801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49702792978 ↔ P 447325136801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49702792978 ≠ iter k 447325136801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2633: u = 27811 + 2633*131072 = 345140387, B = 198800862994, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 198800862994 = 1 ∧ iter 163 1789207766945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198800862994 ↔ P 1789207766945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 1231328. -/
theorem cell16_meet : iter 49 198800862994 = iter 49 1789207766945 := by
  decide +kernel
/-- Cell 17 at j = 2633: u = 224419 + 2633*262144 = 690449571, B = 397698952978, arrivals 202/248. -/
theorem cell17_arrivals :
    iter 202 397698952978 = 1 ∧ iter 248 3579290576801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397698952978 ↔ P 3579290576801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 397698952978 = iter 247 3579290576801 := by
  decide +kernel
/-- Cell 18 at j = 2633: u = 93347 + 2633*524288 = 1380543651, B = 795193143058, arrivals 160/165. -/
theorem cell18_arrivals :
    iter 160 795193143058 = 1 ∧ iter 165 7156738287521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795193143058 ↔ P 7156738287521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 795193143058 ≠ iter k 7156738287521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2633: u = 409824419 + 2633*452984832 = 1193118887075, B = 687236478955282, arrivals 200/200. -/
theorem cell28_arrivals :
    iter 200 687236478955282 = 1 ∧ iter 200 6185128310597537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687236478955282 ↔ P 6185128310597537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 2451794092814. -/
theorem cell28_meet : iter 43 687236478955282 = iter 43 6185128310597537 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2633: [0, 1, 2, 10, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3033298 ≠ iter k 27299681 ∧
    iter k 6067090 ≠ iter k 54603809 ∧
    iter k 12136978 ≠ iter k 109232801 ∧
    iter k 3106107154 ≠ iter k 27954964385 ∧
    iter k 12428275474 ≠ iter k 111854479265 ∧
    iter k 49702792978 ≠ iter k 447325136801 ∧
    iter k 795193143058 ≠ iter k 7156738287521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2633
