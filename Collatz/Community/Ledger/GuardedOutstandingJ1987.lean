set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1987.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1987, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1987 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1987.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1987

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










/-- Cell 0 at j = 1987: u = 0 + 1987*2 = 3974, B = 2289106, arrivals 72/88. -/
theorem cell0_arrivals :
    iter 72 2289106 = 1 ∧ iter 88 20601953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2289106 ↔ P 20601953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 87, value 2. -/
theorem cell0_meet : iter 87 2289106 = iter 87 20601953 := by
  decide +kernel
/-- Cell 1 at j = 1987: u = 1 + 1987*4 = 7949, B = 4578706, arrivals 108/154. -/
theorem cell1_arrivals :
    iter 108 4578706 = 1 ∧ iter 154 41208353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4578706 ↔ P 41208353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4578706 = iter 153 41208353 := by
  decide +kernel
/-- Cell 2 at j = 1987: u = 7 + 1987*8 = 15903, B = 9160210, arrivals 90/128. -/
theorem cell2_arrivals :
    iter 90 9160210 = 1 ∧ iter 128 82441889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9160210 ↔ P 82441889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 9160210 = iter 127 82441889 := by
  decide +kernel
/-- Cell 3 at j = 1987: u = 11 + 1987*16 = 31803, B = 18318610, arrivals 91/91. -/
theorem cell3_arrivals :
    iter 91 18318610 = 1 ∧ iter 91 164867489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18318610 ↔ P 164867489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 614. -/
theorem cell3_meet : iter 64 18318610 = iter 64 164867489 := by
  decide +kernel
/-- Cell 4 at j = 1987: u = 19 + 1987*32 = 63603, B = 36635410, arrivals 130/214. -/
theorem cell4_arrivals :
    iter 130 36635410 = 1 ∧ iter 214 329718689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36635410 ↔ P 329718689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 213, value 2. -/
theorem cell4_meet : iter 213 36635410 = iter 213 329718689 := by
  decide +kernel
/-- Cell 5 at j = 1987: u = 3 + 1987*64 = 127171, B = 73250578, arrivals 150/93. -/
theorem cell5_arrivals :
    iter 150 73250578 = 1 ∧ iter 93 659255201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73250578 ↔ P 659255201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 73250578 ≠ iter k 659255201 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1987: u = 99 + 1987*128 = 254435, B = 146554642, arrivals 254/235. -/
theorem cell6_arrivals :
    iter 254 146554642 = 1 ∧ iter 235 1318991777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146554642 ↔ P 1318991777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 146554642 ≠ iter k 1318991777 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1987: u = 35 + 1987*256 = 508707, B = 293015314, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 293015314 = 1 ∧ iter 160 2637137825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293015314 ↔ P 2637137825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 52, value 13395791. -/
theorem cell7_meet : iter 52 293015314 = iter 52 2637137825 := by
  decide +kernel
/-- Cell 8 at j = 1987: u = 419 + 1987*512 = 1017763, B = 586231570, arrivals 172/172. -/
theorem cell8_arrivals :
    iter 172 586231570 = 1 ∧ iter 172 5276084129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586231570 ↔ P 5276084129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 79, value 11792. -/
theorem cell8_meet : iter 79 586231570 = iter 79 5276084129 := by
  decide +kernel
/-- Cell 9 at j = 1987: u = 675 + 1987*1024 = 2035363, B = 1172369170, arrivals 97/162. -/
theorem cell9_arrivals :
    iter 97 1172369170 = 1 ∧ iter 162 10551322529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172369170 ↔ P 10551322529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1172369170 ≠ iter k 10551322529 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1987: u = 163 + 1987*2048 = 4069539, B = 2344054546, arrivals 155/220. -/
theorem cell10_arrivals :
    iter 155 2344054546 = 1 ∧ iter 220 21096490913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2344054546 ↔ P 21096490913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2344054546 ≠ iter k 21096490913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1987: u = 1187 + 1987*4096 = 8139939, B = 4688604946, arrivals 148/186. -/
theorem cell11_arrivals :
    iter 148 4688604946 = 1 ∧ iter 186 42197444513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4688604946 ↔ P 42197444513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 4688604946 = iter 185 42197444513 := by
  decide +kernel
/-- Cell 12 at j = 1987: u = 7331 + 1987*8192 = 16284835, B = 9380065042, arrivals 176/195. -/
theorem cell12_arrivals :
    iter 176 9380065042 = 1 ∧ iter 195 84420585377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9380065042 ↔ P 84420585377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9380065042 ≠ iter k 84420585377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1987: u = 3235 + 1987*16384 = 32558243, B = 18753548050, arrivals 196/242. -/
theorem cell13_arrivals :
    iter 196 18753548050 = 1 ∧ iter 242 168781932449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18753548050 ↔ P 168781932449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 241, value 2. -/
theorem cell13_meet : iter 241 18753548050 = iter 241 168781932449 := by
  decide +kernel
/-- Cell 14 at j = 1987: u = 11427 + 1987*32768 = 65121443, B = 37509951250, arrivals 167/167. -/
theorem cell14_arrivals :
    iter 167 37509951250 = 1 ∧ iter 167 337589561249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37509951250 ↔ P 337589561249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 1323182. -/
theorem cell14_meet : iter 56 37509951250 = iter 56 337589561249 := by
  decide +kernel
/-- Cell 16 at j = 1987: u = 27811 + 1987*131072 = 260467875, B = 150029496082, arrivals 142/161. -/
theorem cell16_arrivals :
    iter 142 150029496082 = 1 ∧ iter 161 1350265464737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150029496082 ↔ P 1350265464737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 150029496082 ≠ iter k 1350265464737 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1987: u = 224419 + 1987*262144 = 521104547, B = 300156219154, arrivals 97/143. -/
theorem cell17_arrivals :
    iter 97 300156219154 = 1 ∧ iter 143 2701405972385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300156219154 ↔ P 2701405972385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 2. -/
theorem cell17_meet : iter 142 300156219154 = iter 142 2701405972385 := by
  decide +kernel
/-- Cell 18 at j = 1987: u = 93347 + 1987*524288 = 1041853603, B = 600107675410, arrivals 144/144. -/
theorem cell18_arrivals :
    iter 144 600107675410 = 1 ∧ iter 144 5400969078689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600107675410 ↔ P 5400969078689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 93, value 19892. -/
theorem cell18_meet : iter 93 600107675410 = iter 93 5400969078689 := by
  decide +kernel
/-- Cell 28 at j = 1987: u = 409824419 + 1987*452984832 = 900490685603, B = 518682634907410, arrivals 149/233. -/
theorem cell28_arrivals :
    iter 149 518682634907410 = 1 ∧ iter 233 4668143714166689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518682634907410 ↔ P 4668143714166689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 518682634907410 = iter 232 4668143714166689 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1987: [5, 6, 9, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 73250578 ≠ iter k 659255201 ∧
    iter k 146554642 ≠ iter k 1318991777 ∧
    iter k 1172369170 ≠ iter k 10551322529 ∧
    iter k 2344054546 ≠ iter k 21096490913 ∧
    iter k 9380065042 ≠ iter k 84420585377 ∧
    iter k 150029496082 ≠ iter k 1350265464737 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1987
