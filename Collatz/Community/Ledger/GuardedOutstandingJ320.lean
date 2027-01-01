set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 320.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 320, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 320 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 320.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ320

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










/-- Cell 0 at j = 320: u = 0 + 320*2 = 640, B = 368722, arrivals 90/155. -/
theorem cell0_arrivals :
    iter 90 368722 = 1 ∧ iter 155 3318497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368722 ↔ P 3318497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 368722 ≠ iter k 3318497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 320: u = 1 + 320*4 = 1281, B = 737938, arrivals 91/72. -/
theorem cell1_arrivals :
    iter 91 737938 = 1 ∧ iter 72 6641441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737938 ↔ P 6641441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 737938 ≠ iter k 6641441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 320: u = 7 + 320*8 = 2567, B = 1478674, arrivals 81/95. -/
theorem cell2_arrivals :
    iter 81 1478674 = 1 ∧ iter 95 13308065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1478674 ↔ P 13308065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 94, value 2. -/
theorem cell2_meet : iter 94 1478674 = iter 94 13308065 := by
  decide +kernel
/-- Cell 3 at j = 320: u = 11 + 320*16 = 5131, B = 2955538, arrivals 180/139. -/
theorem cell3_arrivals :
    iter 180 2955538 = 1 ∧ iter 139 26599841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2955538 ↔ P 26599841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2955538 ≠ iter k 26599841 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 320: u = 19 + 320*32 = 10259, B = 5909266, arrivals 83/178. -/
theorem cell4_arrivals :
    iter 83 5909266 = 1 ∧ iter 178 53183393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5909266 ↔ P 53183393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5909266 ≠ iter k 53183393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 320: u = 3 + 320*64 = 20483, B = 11798290, arrivals 160/160. -/
theorem cell5_arrivals :
    iter 160 11798290 = 1 ∧ iter 160 106184609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11798290 ↔ P 106184609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 1328807. -/
theorem cell5_meet : iter 19 11798290 = iter 19 106184609 := by
  decide +kernel
/-- Cell 6 at j = 320: u = 99 + 320*128 = 41059, B = 23650066, arrivals 150/183. -/
theorem cell6_arrivals :
    iter 150 23650066 = 1 ∧ iter 183 212850593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23650066 ↔ P 212850593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 23650066 ≠ iter k 212850593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 320: u = 35 + 320*256 = 81955, B = 47206162, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 47206162 = 1 ∧ iter 162 424855457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47206162 ↔ P 424855457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4725947. -/
theorem cell7_meet : iter 16 47206162 = iter 16 424855457 := by
  decide +kernel
/-- Cell 8 at j = 320: u = 419 + 320*512 = 164259, B = 94613266, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 94613266 = 1 ∧ iter 125 851519393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94613266 ↔ P 851519393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 7104008. -/
theorem cell8_meet : iter 18 94613266 = iter 18 851519393 := by
  decide +kernel
/-- Cell 9 at j = 320: u = 675 + 320*1024 = 328355, B = 189132562, arrivals 172/102. -/
theorem cell9_arrivals :
    iter 172 189132562 = 1 ∧ iter 102 1702193057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189132562 ↔ P 1702193057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 171, value 2. -/
theorem cell9_meet : iter 171 189132562 = iter 171 1702193057 := by
  decide +kernel
/-- Cell 10 at j = 320: u = 163 + 320*2048 = 655523, B = 377581330, arrivals 103/211. -/
theorem cell10_arrivals :
    iter 103 377581330 = 1 ∧ iter 211 3398231969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377581330 ↔ P 3398231969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 210, value 2. -/
theorem cell10_meet : iter 210 377581330 = iter 210 3398231969 := by
  decide +kernel
/-- Cell 11 at j = 320: u = 1187 + 320*4096 = 1311907, B = 755658514, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 755658514 = 1 ∧ iter 104 6800926625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755658514 ↔ P 6800926625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 126371. -/
theorem cell11_meet : iter 49 755658514 = iter 49 6800926625 := by
  decide +kernel
/-- Cell 12 at j = 320: u = 7331 + 320*8192 = 2628771, B = 1514172178, arrivals 175/148. -/
theorem cell12_arrivals :
    iter 175 1514172178 = 1 ∧ iter 148 13627549601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1514172178 ↔ P 13627549601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1514172178 ≠ iter k 13627549601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 320: u = 3235 + 320*16384 = 5246115, B = 3021762322, arrivals 195/130. -/
theorem cell13_arrivals :
    iter 195 3021762322 = 1 ∧ iter 130 27195860897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3021762322 ↔ P 27195860897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3021762322 ≠ iter k 27195860897 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 320: u = 11427 + 320*32768 = 10497187, B = 6046379794, arrivals 85/139. -/
theorem cell14_arrivals :
    iter 85 6046379794 = 1 ∧ iter 139 54417418145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6046379794 ↔ P 54417418145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 138, value 2. -/
theorem cell14_meet : iter 138 6046379794 = iter 138 54417418145 := by
  decide +kernel
/-- Cell 16 at j = 320: u = 27811 + 320*131072 = 41970851, B = 24175210258, arrivals 236/244. -/
theorem cell16_arrivals :
    iter 236 24175210258 = 1 ∧ iter 244 217576892321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24175210258 ↔ P 217576892321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 243, value 2. -/
theorem cell16_meet : iter 243 24175210258 = iter 243 217576892321 := by
  decide +kernel
/-- Cell 17 at j = 320: u = 224419 + 320*262144 = 84110499, B = 48447647506, arrivals 126/180. -/
theorem cell17_arrivals :
    iter 126 48447647506 = 1 ∧ iter 180 436028827553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48447647506 ↔ P 436028827553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 48447647506 = iter 179 436028827553 := by
  decide +kernel
/-- Cell 18 at j = 320: u = 93347 + 320*524288 = 167865507, B = 96690532114, arrivals 135/192. -/
theorem cell18_arrivals :
    iter 135 96690532114 = 1 ∧ iter 192 870214789025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96690532114 ↔ P 870214789025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 96690532114 ≠ iter k 870214789025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 320: u = 409824419 + 320*452984832 = 145364970659, B = 83730223099666, arrivals 200/151. -/
theorem cell28_arrivals :
    iter 200 83730223099666 = 1 ∧ iter 151 753572007896993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83730223099666 ↔ P 753572007896993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 83730223099666 ≠ iter k 753572007896993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 320: [0, 1, 3, 4, 6, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 368722 ≠ iter k 3318497 ∧
    iter k 737938 ≠ iter k 6641441 ∧
    iter k 2955538 ≠ iter k 26599841 ∧
    iter k 5909266 ≠ iter k 53183393 ∧
    iter k 23650066 ≠ iter k 212850593 ∧
    iter k 1514172178 ≠ iter k 13627549601 ∧
    iter k 3021762322 ≠ iter k 27195860897 ∧
    iter k 96690532114 ≠ iter k 870214789025 ∧
    iter k 83730223099666 ≠ iter k 753572007896993 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ320
