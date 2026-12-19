set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 177.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 177, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 177 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 177.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ177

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










/-- Cell 0 at j = 177: u = 0 + 177*2 = 354, B = 203986, arrivals 113/75. -/
theorem cell0_arrivals :
    iter 113 203986 = 1 ∧ iter 75 1835873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203986 ↔ P 1835873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 203986 = iter 112 1835873 := by
  decide +kernel
/-- Cell 1 at j = 177: u = 1 + 177*4 = 709, B = 408466, arrivals 79/133. -/
theorem cell1_arrivals :
    iter 79 408466 = 1 ∧ iter 133 3676193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408466 ↔ P 3676193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 132, value 2. -/
theorem cell1_meet : iter 132 408466 = iter 132 3676193 := by
  decide +kernel
/-- Cell 2 at j = 177: u = 7 + 177*8 = 1423, B = 819730, arrivals 61/142. -/
theorem cell2_arrivals :
    iter 61 819730 = 1 ∧ iter 142 7377569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819730 ↔ P 7377569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 819730 ≠ iter k 7377569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 177: u = 11 + 177*16 = 2843, B = 1637650, arrivals 89/97. -/
theorem cell3_arrivals :
    iter 89 1637650 = 1 ∧ iter 97 14738849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1637650 ↔ P 14738849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 2. -/
theorem cell3_meet : iter 96 1637650 = iter 96 14738849 := by
  decide +kernel
/-- Cell 4 at j = 177: u = 19 + 177*32 = 5683, B = 3273490, arrivals 98/136. -/
theorem cell4_arrivals :
    iter 98 3273490 = 1 ∧ iter 136 29461409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3273490 ↔ P 29461409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 135, value 2. -/
theorem cell4_meet : iter 135 3273490 = iter 135 29461409 := by
  decide +kernel
/-- Cell 5 at j = 177: u = 3 + 177*64 = 11331, B = 6526738, arrivals 129/129. -/
theorem cell5_arrivals :
    iter 129 6526738 = 1 ∧ iter 129 58740641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6526738 ↔ P 58740641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 2791037. -/
theorem cell5_meet : iter 25 6526738 = iter 25 58740641 := by
  decide +kernel
/-- Cell 6 at j = 177: u = 99 + 177*128 = 22755, B = 13106962, arrivals 92/138. -/
theorem cell6_arrivals :
    iter 92 13106962 = 1 ∧ iter 138 117962657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13106962 ↔ P 117962657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 137, value 2. -/
theorem cell6_meet : iter 137 13106962 = iter 137 117962657 := by
  decide +kernel
/-- Cell 7 at j = 177: u = 35 + 177*256 = 45347, B = 26119954, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 26119954 = 1 ∧ iter 139 235079585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26119954 ↔ P 235079585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 3922418. -/
theorem cell7_meet : iter 17 26119954 = iter 17 235079585 := by
  decide +kernel
/-- Cell 8 at j = 177: u = 419 + 177*512 = 91043, B = 52440850, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 52440850 = 1 ∧ iter 116 471967649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52440850 ↔ P 471967649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 4429694. -/
theorem cell8_meet : iter 21 52440850 = iter 21 471967649 := by
  decide +kernel
/-- Cell 9 at j = 177: u = 675 + 177*1024 = 181923, B = 104787730, arrivals 217/217. -/
theorem cell9_arrivals :
    iter 217 104787730 = 1 ∧ iter 217 943089569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104787730 ↔ P 943089569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 4425725. -/
theorem cell9_meet : iter 22 104787730 = iter 22 943089569 := by
  decide +kernel
/-- Cell 10 at j = 177: u = 163 + 177*2048 = 362659, B = 208891666, arrivals 123/123. -/
theorem cell10_arrivals :
    iter 123 208891666 = 1 ∧ iter 123 1880024993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208891666 ↔ P 1880024993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 101, value 533. -/
theorem cell10_meet : iter 101 208891666 = iter 101 1880024993 := by
  decide +kernel
/-- Cell 11 at j = 177: u = 1187 + 177*4096 = 726179, B = 418279186, arrivals 89/89. -/
theorem cell11_arrivals :
    iter 89 418279186 = 1 ∧ iter 89 3764512673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418279186 ↔ P 3764512673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 236081. -/
theorem cell11_meet : iter 52 418279186 = iter 52 3764512673 := by
  decide +kernel
/-- Cell 12 at j = 177: u = 7331 + 177*8192 = 1457315, B = 839413522, arrivals 182/209. -/
theorem cell12_arrivals :
    iter 182 839413522 = 1 ∧ iter 209 7554721697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839413522 ↔ P 7554721697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 839413522 ≠ iter k 7554721697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 177: u = 3235 + 177*16384 = 2903203, B = 1672245010, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 1672245010 = 1 ∧ iter 153 15050205089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1672245010 ↔ P 15050205089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 130, value 344. -/
theorem cell13_meet : iter 130 1672245010 = iter 130 15050205089 := by
  decide +kernel
/-- Cell 14 at j = 177: u = 11427 + 177*32768 = 5811363, B = 3347345170, arrivals 81/92. -/
theorem cell14_arrivals :
    iter 81 3347345170 = 1 ∧ iter 92 30126106529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3347345170 ↔ P 30126106529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3347345170 ≠ iter k 30126106529 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 177: u = 27811 + 177*131072 = 23227555, B = 13379071762, arrivals 129/94. -/
theorem cell16_arrivals :
    iter 129 13379071762 = 1 ∧ iter 94 120411645857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13379071762 ↔ P 120411645857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 13379071762 ≠ iter k 120411645857 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 177: u = 224419 + 177*262144 = 46623907, B = 26855370514, arrivals 149/111. -/
theorem cell17_arrivals :
    iter 149 26855370514 = 1 ∧ iter 111 241698334625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26855370514 ↔ P 241698334625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 148, value 2. -/
theorem cell17_meet : iter 148 26855370514 = iter 148 241698334625 := by
  decide +kernel
/-- Cell 18 at j = 177: u = 93347 + 177*524288 = 92892323, B = 53505978130, arrivals 234/131. -/
theorem cell18_arrivals :
    iter 234 53505978130 = 1 ∧ iter 131 481553803169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53505978130 ↔ P 481553803169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 53505978130 ≠ iter k 481553803169 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 177: u = 409824419 + 177*452984832 = 80588139683, B = 46418768457490, arrivals 163/201. -/
theorem cell28_arrivals :
    iter 163 46418768457490 = 1 ∧ iter 201 417768916117409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46418768457490 ↔ P 417768916117409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 200, value 2. -/
theorem cell28_meet : iter 200 46418768457490 = iter 200 417768916117409 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 177: [2, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 819730 ≠ iter k 7377569 ∧
    iter k 839413522 ≠ iter k 7554721697 ∧
    iter k 3347345170 ≠ iter k 30126106529 ∧
    iter k 13379071762 ≠ iter k 120411645857 ∧
    iter k 53505978130 ≠ iter k 481553803169 :=
  ⟨cell2_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ177
