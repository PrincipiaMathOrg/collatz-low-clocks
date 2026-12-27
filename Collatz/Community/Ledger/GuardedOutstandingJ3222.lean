set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3222.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3222, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3222 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3222.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3222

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










/-- Cell 0 at j = 3222: u = 0 + 3222*2 = 6444, B = 3711826, arrivals 95/122. -/
theorem cell0_arrivals :
    iter 95 3711826 = 1 ∧ iter 122 33406433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3711826 ↔ P 33406433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3711826 ≠ iter k 33406433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3222: u = 1 + 3222*4 = 12889, B = 7424146, arrivals 96/153. -/
theorem cell1_arrivals :
    iter 96 7424146 = 1 ∧ iter 153 66817313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7424146 ↔ P 66817313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7424146 ≠ iter k 66817313 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3222: u = 7 + 3222*8 = 25783, B = 14851090, arrivals 124/246. -/
theorem cell2_arrivals :
    iter 124 14851090 = 1 ∧ iter 246 133659809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14851090 ↔ P 133659809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 245, value 2. -/
theorem cell2_meet : iter 245 14851090 = iter 245 133659809 := by
  decide +kernel
/-- Cell 3 at j = 3222: u = 11 + 3222*16 = 51563, B = 29700370, arrivals 201/201. -/
theorem cell3_arrivals :
    iter 201 29700370 = 1 ∧ iter 201 267303329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29700370 ↔ P 267303329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 95, value 392384. -/
theorem cell3_meet : iter 95 29700370 = iter 95 267303329 := by
  decide +kernel
/-- Cell 4 at j = 3222: u = 19 + 3222*32 = 103123, B = 59398930, arrivals 99/175. -/
theorem cell4_arrivals :
    iter 99 59398930 = 1 ∧ iter 175 534590369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59398930 ↔ P 534590369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 59398930 = iter 174 534590369 := by
  decide +kernel
/-- Cell 5 at j = 3222: u = 3 + 3222*64 = 206211, B = 118777618, arrivals 127/100. -/
theorem cell5_arrivals :
    iter 127 118777618 = 1 ∧ iter 100 1068998561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118777618 ↔ P 1068998561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 118777618 ≠ iter k 1068998561 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3222: u = 99 + 3222*128 = 412515, B = 237608722, arrivals 158/131. -/
theorem cell6_arrivals :
    iter 158 237608722 = 1 ∧ iter 131 2138478497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237608722 ↔ P 2138478497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 237608722 ≠ iter k 2138478497 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3222: u = 35 + 3222*256 = 824867, B = 475123474, arrivals 148/121. -/
theorem cell7_arrivals :
    iter 148 475123474 = 1 ∧ iter 121 4276111265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475123474 ↔ P 4276111265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 475123474 ≠ iter k 4276111265 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3222: u = 419 + 3222*512 = 1650083, B = 950447890, arrivals 133/87. -/
theorem cell8_arrivals :
    iter 133 950447890 = 1 ∧ iter 87 8554031009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950447890 ↔ P 8554031009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 950447890 = iter 132 8554031009 := by
  decide +kernel
/-- Cell 9 at j = 3222: u = 675 + 3222*1024 = 3300003, B = 1900801810, arrivals 199/199. -/
theorem cell9_arrivals :
    iter 199 1900801810 = 1 ∧ iter 199 17107216289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1900801810 ↔ P 17107216289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 105, value 1986383. -/
theorem cell9_meet : iter 105 1900801810 = iter 105 17107216289 := by
  decide +kernel
/-- Cell 10 at j = 3222: u = 163 + 3222*2048 = 6598819, B = 3800919826, arrivals 105/265. -/
theorem cell10_arrivals :
    iter 105 3800919826 = 1 ∧ iter 265 34208278433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3800919826 ↔ P 34208278433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 264, value 2. -/
theorem cell10_meet : iter 264 3800919826 = iter 264 34208278433 := by
  decide +kernel
/-- Cell 11 at j = 3222: u = 1187 + 3222*4096 = 13198499, B = 7602335506, arrivals 163/209. -/
theorem cell11_arrivals :
    iter 163 7602335506 = 1 ∧ iter 209 68421019553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7602335506 ↔ P 68421019553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 7602335506 = iter 208 68421019553 := by
  decide +kernel
/-- Cell 12 at j = 3222: u = 7331 + 3222*8192 = 26401955, B = 15207526162, arrivals 137/210. -/
theorem cell12_arrivals :
    iter 137 15207526162 = 1 ∧ iter 210 136867735457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15207526162 ↔ P 136867735457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15207526162 ≠ iter k 136867735457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3222: u = 3235 + 3222*16384 = 52792483, B = 30408470290, arrivals 146/154. -/
theorem cell13_arrivals :
    iter 146 30408470290 = 1 ∧ iter 154 273676232609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30408470290 ↔ P 273676232609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 30408470290 = iter 153 273676232609 := by
  decide +kernel
/-- Cell 14 at j = 3222: u = 11427 + 3222*32768 = 105589923, B = 60819795730, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 60819795730 = 1 ∧ iter 193 547378161569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60819795730 ↔ P 547378161569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 73, value 322181. -/
theorem cell14_meet : iter 73 60819795730 = iter 73 547378161569 := by
  decide +kernel
/-- Cell 16 at j = 3222: u = 27811 + 3222*131072 = 422341795, B = 243268874002, arrivals 149/111. -/
theorem cell16_arrivals :
    iter 149 243268874002 = 1 ∧ iter 111 2189419866017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243268874002 ↔ P 2189419866017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 2. -/
theorem cell16_meet : iter 148 243268874002 = iter 148 2189419866017 := by
  decide +kernel
/-- Cell 17 at j = 3222: u = 224419 + 3222*262144 = 844852387, B = 486634974994, arrivals 169/158. -/
theorem cell17_arrivals :
    iter 169 486634974994 = 1 ∧ iter 158 4379714774945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486634974994 ↔ P 4379714774945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 486634974994 ≠ iter k 4379714774945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3222: u = 93347 + 3222*524288 = 1689349283, B = 973065187090, arrivals 216/281. -/
theorem cell18_arrivals :
    iter 216 973065187090 = 1 ∧ iter 281 8757586683809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973065187090 ↔ P 8757586683809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 973065187090 ≠ iter k 8757586683809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3222: u = 409824419 + 3222*452984832 = 1459926953123, B = 840917924998930, arrivals 213/205. -/
theorem cell28_arrivals :
    iter 213 840917924998930 = 1 ∧ iter 205 7568261324990369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840917924998930 ↔ P 7568261324990369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 212, value 2. -/
theorem cell28_meet : iter 212 840917924998930 = iter 212 7568261324990369 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3222: [0, 1, 5, 6, 7, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3711826 ≠ iter k 33406433 ∧
    iter k 7424146 ≠ iter k 66817313 ∧
    iter k 118777618 ≠ iter k 1068998561 ∧
    iter k 237608722 ≠ iter k 2138478497 ∧
    iter k 475123474 ≠ iter k 4276111265 ∧
    iter k 15207526162 ≠ iter k 136867735457 ∧
    iter k 486634974994 ≠ iter k 4379714774945 ∧
    iter k 973065187090 ≠ iter k 8757586683809 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3222
