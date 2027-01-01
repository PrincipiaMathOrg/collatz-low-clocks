set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4006.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4006, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4006 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4006.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4006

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










/-- Cell 0 at j = 4006: u = 0 + 4006*2 = 8012, B = 4614994, arrivals 138/119. -/
theorem cell0_arrivals :
    iter 138 4614994 = 1 ∧ iter 119 41534945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4614994 ↔ P 41534945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4614994 ≠ iter k 41534945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4006: u = 1 + 4006*4 = 16025, B = 9230482, arrivals 128/128. -/
theorem cell1_arrivals :
    iter 128 9230482 = 1 ∧ iter 128 83074337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9230482 ↔ P 83074337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 47, value 6176. -/
theorem cell1_meet : iter 47 9230482 = iter 47 83074337 := by
  decide +kernel
/-- Cell 2 at j = 4006: u = 7 + 4006*8 = 32055, B = 18463762, arrivals 56/178. -/
theorem cell2_arrivals :
    iter 56 18463762 = 1 ∧ iter 178 166173857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18463762 ↔ P 166173857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 18463762 = iter 177 166173857 := by
  decide +kernel
/-- Cell 3 at j = 4006: u = 11 + 4006*16 = 64107, B = 36925714, arrivals 141/111. -/
theorem cell3_arrivals :
    iter 141 36925714 = 1 ∧ iter 111 332331425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36925714 ↔ P 332331425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 36925714 = iter 140 332331425 := by
  decide +kernel
/-- Cell 4 at j = 4006: u = 19 + 4006*32 = 128211, B = 73849618, arrivals 123/142. -/
theorem cell4_arrivals :
    iter 123 73849618 = 1 ∧ iter 142 664646561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73849618 ↔ P 664646561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73849618 ≠ iter k 664646561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4006: u = 3 + 4006*64 = 256387, B = 147678994, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 147678994 = 1 ∧ iter 143 1329110945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147678994 ↔ P 1329110945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 42101390. -/
theorem cell5_meet : iter 24 147678994 = iter 24 1329110945 := by
  decide +kernel
/-- Cell 6 at j = 4006: u = 99 + 4006*128 = 512867, B = 295411474, arrivals 133/144. -/
theorem cell6_arrivals :
    iter 133 295411474 = 1 ∧ iter 144 2658703265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295411474 ↔ P 2658703265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 295411474 ≠ iter k 2658703265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4006: u = 35 + 4006*256 = 1025571, B = 590728978, arrivals 126/134. -/
theorem cell7_arrivals :
    iter 126 590728978 = 1 ∧ iter 134 5316560801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590728978 ↔ P 5316560801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 133, value 2. -/
theorem cell7_meet : iter 133 590728978 = iter 133 5316560801 := by
  decide +kernel
/-- Cell 8 at j = 4006: u = 419 + 4006*512 = 2051491, B = 1181658898, arrivals 146/116. -/
theorem cell8_arrivals :
    iter 146 1181658898 = 1 ∧ iter 116 10634930081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1181658898 ↔ P 10634930081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1181658898 = iter 145 10634930081 := by
  decide +kernel
/-- Cell 9 at j = 4006: u = 675 + 4006*1024 = 4102819, B = 2363223826, arrivals 136/131. -/
theorem cell9_arrivals :
    iter 136 2363223826 = 1 ∧ iter 131 21269014433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2363223826 ↔ P 21269014433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2363223826 ≠ iter k 21269014433 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4006: u = 163 + 4006*2048 = 8204451, B = 4725763858, arrivals 129/137. -/
theorem cell10_arrivals :
    iter 129 4725763858 = 1 ∧ iter 137 42531874721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4725763858 ↔ P 42531874721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 136, value 2. -/
theorem cell10_meet : iter 136 4725763858 = iter 136 42531874721 := by
  decide +kernel
/-- Cell 11 at j = 4006: u = 1187 + 4006*4096 = 16409763, B = 9452023570, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 9452023570 = 1 ∧ iter 149 85068212129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9452023570 ↔ P 85068212129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 3161360. -/
theorem cell11_meet : iter 48 9452023570 = iter 48 85068212129 := by
  decide +kernel
/-- Cell 12 at j = 4006: u = 7331 + 4006*8192 = 32824483, B = 18906902290, arrivals 120/288. -/
theorem cell12_arrivals :
    iter 120 18906902290 = 1 ∧ iter 288 170162120609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18906902290 ↔ P 170162120609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 287, value 2. -/
theorem cell12_meet : iter 287 18906902290 = iter 287 170162120609 := by
  decide +kernel
/-- Cell 13 at j = 4006: u = 3235 + 4006*16384 = 65637539, B = 37807222546, arrivals 151/219. -/
theorem cell13_arrivals :
    iter 151 37807222546 = 1 ∧ iter 219 340265002913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37807222546 ↔ P 340265002913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 37807222546 = iter 218 340265002913 := by
  decide +kernel
/-- Cell 14 at j = 4006: u = 11427 + 4006*32768 = 131280035, B = 75617300242, arrivals 152/136. -/
theorem cell14_arrivals :
    iter 152 75617300242 = 1 ∧ iter 136 680555702177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75617300242 ↔ P 680555702177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 151, value 2. -/
theorem cell14_meet : iter 151 75617300242 = iter 151 680555702177 := by
  decide +kernel
/-- Cell 16 at j = 4006: u = 27811 + 4006*131072 = 525102243, B = 302458892050, arrivals 200/200. -/
theorem cell16_arrivals :
    iter 200 302458892050 = 1 ∧ iter 200 2722130028449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302458892050 ↔ P 2722130028449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 378927902. -/
theorem cell16_meet : iter 35 302458892050 = iter 35 2722130028449 := by
  decide +kernel
/-- Cell 17 at j = 4006: u = 224419 + 4006*262144 = 1050373283, B = 605015011090, arrivals 125/163. -/
theorem cell17_arrivals :
    iter 125 605015011090 = 1 ∧ iter 163 5445135099809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605015011090 ↔ P 5445135099809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 605015011090 = iter 162 5445135099809 := by
  decide +kernel
/-- Cell 18 at j = 4006: u = 93347 + 4006*524288 = 2100391075, B = 1209825259282, arrivals 202/156. -/
theorem cell18_arrivals :
    iter 202 1209825259282 = 1 ∧ iter 156 10888427333537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209825259282 ↔ P 10888427333537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1209825259282 = iter 201 10888427333537 := by
  decide +kernel
/-- Cell 28 at j = 4006: u = 409824419 + 4006*452984832 = 1815067061411, B = 1045478627372818, arrivals 196/337. -/
theorem cell28_arrivals :
    iter 196 1045478627372818 = 1 ∧ iter 337 9409307646355361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045478627372818 ↔ P 9409307646355361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1045478627372818 ≠ iter k 9409307646355361 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 4006: [0, 4, 6, 9, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4614994 ≠ iter k 41534945 ∧
    iter k 73849618 ≠ iter k 664646561 ∧
    iter k 295411474 ≠ iter k 2658703265 ∧
    iter k 2363223826 ≠ iter k 21269014433 ∧
    iter k 1045478627372818 ≠ iter k 9409307646355361 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4006
