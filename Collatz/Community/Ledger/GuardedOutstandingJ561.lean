set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 561.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 561, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 561 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 561.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ561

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










/-- Cell 0 at j = 561: u = 0 + 561*2 = 1122, B = 646354, arrivals 102/102. -/
theorem cell0_arrivals :
    iter 102 646354 = 1 ∧ iter 102 5817185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646354 ↔ P 5817185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 209. -/
theorem cell0_meet : iter 75 646354 = iter 75 5817185 := by
  decide +kernel
/-- Cell 1 at j = 561: u = 1 + 561*4 = 2245, B = 1293202, arrivals 122/179. -/
theorem cell1_arrivals :
    iter 122 1293202 = 1 ∧ iter 179 11638817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1293202 ↔ P 11638817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1293202 ≠ iter k 11638817 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 561: u = 7 + 561*8 = 4495, B = 2589202, arrivals 66/142. -/
theorem cell2_arrivals :
    iter 66 2589202 = 1 ∧ iter 142 23302817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2589202 ↔ P 23302817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 2589202 = iter 141 23302817 := by
  decide +kernel
/-- Cell 3 at j = 561: u = 11 + 561*16 = 8987, B = 5176594, arrivals 124/97. -/
theorem cell3_arrivals :
    iter 124 5176594 = 1 ∧ iter 97 46589345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5176594 ↔ P 46589345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5176594 ≠ iter k 46589345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 561: u = 19 + 561*32 = 17971, B = 10351378, arrivals 98/125. -/
theorem cell4_arrivals :
    iter 98 10351378 = 1 ∧ iter 125 93162401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10351378 ↔ P 93162401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10351378 ≠ iter k 93162401 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 561: u = 3 + 561*64 = 35907, B = 20682514, arrivals 137/107. -/
theorem cell5_arrivals :
    iter 137 20682514 = 1 ∧ iter 107 186142625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20682514 ↔ P 186142625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 136, value 2. -/
theorem cell5_meet : iter 136 20682514 = iter 136 186142625 := by
  decide +kernel
/-- Cell 6 at j = 561: u = 99 + 561*128 = 71907, B = 41418514, arrivals 146/100. -/
theorem cell6_arrivals :
    iter 146 41418514 = 1 ∧ iter 100 372766625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41418514 ↔ P 372766625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 145, value 2. -/
theorem cell6_meet : iter 145 41418514 = iter 145 372766625 := by
  decide +kernel
/-- Cell 7 at j = 561: u = 35 + 561*256 = 143651, B = 82743058, arrivals 212/212. -/
theorem cell7_arrivals :
    iter 212 82743058 = 1 ∧ iter 212 744687521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82743058 ↔ P 744687521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 12425474. -/
theorem cell7_meet : iter 17 82743058 = iter 17 744687521 := by
  decide +kernel
/-- Cell 8 at j = 561: u = 419 + 561*512 = 287651, B = 165687058, arrivals 121/121. -/
theorem cell8_arrivals :
    iter 121 165687058 = 1 ∧ iter 121 1491183521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165687058 ↔ P 1491183521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 13995632. -/
theorem cell8_meet : iter 21 165687058 = iter 21 1491183521 := by
  decide +kernel
/-- Cell 9 at j = 561: u = 675 + 561*1024 = 575139, B = 331280146, arrivals 195/195. -/
theorem cell9_arrivals :
    iter 195 331280146 = 1 ∧ iter 195 2981521313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331280146 ↔ P 2981521313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 13991663. -/
theorem cell9_meet : iter 22 331280146 = iter 22 2981521313 := by
  decide +kernel
/-- Cell 10 at j = 561: u = 163 + 561*2048 = 1149091, B = 661876498, arrivals 150/131. -/
theorem cell10_arrivals :
    iter 150 661876498 = 1 ∧ iter 131 5956888481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661876498 ↔ P 5956888481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 661876498 ≠ iter k 5956888481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 561: u = 1187 + 561*4096 = 2299043, B = 1324248850, arrivals 189/189. -/
theorem cell11_arrivals :
    iter 189 1324248850 = 1 ∧ iter 189 11918239649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1324248850 ↔ P 11918239649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 85, value 33716. -/
theorem cell11_meet : iter 85 1324248850 = iter 85 11918239649 := by
  decide +kernel
/-- Cell 12 at j = 561: u = 7331 + 561*8192 = 4603043, B = 2651352850, arrivals 106/128. -/
theorem cell12_arrivals :
    iter 106 2651352850 = 1 ∧ iter 128 23862175649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2651352850 ↔ P 23862175649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 127, value 2. -/
theorem cell12_meet : iter 127 2651352850 = iter 127 23862175649 := by
  decide +kernel
/-- Cell 13 at j = 561: u = 3235 + 561*16384 = 9194659, B = 5296123666, arrivals 145/191. -/
theorem cell13_arrivals :
    iter 145 5296123666 = 1 ∧ iter 191 47665112993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5296123666 ↔ P 47665112993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 5296123666 = iter 190 47665112993 := by
  decide +kernel
/-- Cell 14 at j = 561: u = 11427 + 561*32768 = 18394275, B = 10595102482, arrivals 238/192. -/
theorem cell14_arrivals :
    iter 238 10595102482 = 1 ∧ iter 192 95355922337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10595102482 ↔ P 95355922337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 237, value 2. -/
theorem cell14_meet : iter 237 10595102482 = iter 237 95355922337 := by
  decide +kernel
/-- Cell 16 at j = 561: u = 27811 + 561*131072 = 73559203, B = 42370101010, arrivals 118/221. -/
theorem cell16_arrivals :
    iter 118 42370101010 = 1 ∧ iter 221 381330909089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42370101010 ↔ P 381330909089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 42370101010 ≠ iter k 381330909089 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 561: u = 224419 + 561*262144 = 147287203, B = 84837429010, arrivals 84/133. -/
theorem cell17_arrivals :
    iter 84 84837429010 = 1 ∧ iter 133 763536861089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84837429010 ↔ P 763536861089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 84837429010 ≠ iter k 763536861089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 561: u = 93347 + 561*524288 = 294218915, B = 169470095122, arrivals 242/242. -/
theorem cell18_arrivals :
    iter 242 169470095122 = 1 ∧ iter 242 1525230856097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169470095122 ↔ P 1525230856097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 105, value 6559265. -/
theorem cell18_meet : iter 105 169470095122 = iter 105 1525230856097 := by
  decide +kernel
/-- Cell 28 at j = 561: u = 409824419 + 561*452984832 = 254534315171, B = 146611765538578, arrivals 139/139. -/
theorem cell28_arrivals :
    iter 139 146611765538578 = 1 ∧ iter 139 1319505889847201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146611765538578 ↔ P 1319505889847201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 34439776391. -/
theorem cell28_meet : iter 39 146611765538578 = iter 39 1319505889847201 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 561: [1, 3, 4, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1293202 ≠ iter k 11638817 ∧
    iter k 5176594 ≠ iter k 46589345 ∧
    iter k 10351378 ≠ iter k 93162401 ∧
    iter k 661876498 ≠ iter k 5956888481 ∧
    iter k 42370101010 ≠ iter k 381330909089 ∧
    iter k 84837429010 ≠ iter k 763536861089 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ561
