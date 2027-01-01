set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3492.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3492, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3492 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3492.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3492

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










/-- Cell 0 at j = 3492: u = 0 + 3492*2 = 6984, B = 4022866, arrivals 92/187. -/
theorem cell0_arrivals :
    iter 92 4022866 = 1 ∧ iter 187 36205793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4022866 ↔ P 36205793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4022866 ≠ iter k 36205793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3492: u = 1 + 3492*4 = 13969, B = 8046226, arrivals 66/96. -/
theorem cell1_arrivals :
    iter 66 8046226 = 1 ∧ iter 96 72416033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8046226 ↔ P 72416033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 8046226 = iter 95 72416033 := by
  decide +kernel
/-- Cell 2 at j = 3492: u = 7 + 3492*8 = 27943, B = 16095250, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 16095250 = 1 ∧ iter 97 144857249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16095250 ↔ P 144857249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 204167. -/
theorem cell2_meet : iter 38 16095250 = iter 38 144857249 := by
  decide +kernel
/-- Cell 3 at j = 3492: u = 11 + 3492*16 = 55883, B = 32188690, arrivals 190/117. -/
theorem cell3_arrivals :
    iter 190 32188690 = 1 ∧ iter 117 289698209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32188690 ↔ P 289698209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32188690 ≠ iter k 289698209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3492: u = 19 + 3492*32 = 111763, B = 64375570, arrivals 118/69. -/
theorem cell4_arrivals :
    iter 118 64375570 = 1 ∧ iter 69 579380129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64375570 ↔ P 579380129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64375570 ≠ iter k 579380129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3492: u = 3 + 3492*64 = 223491, B = 128730898, arrivals 108/192. -/
theorem cell5_arrivals :
    iter 108 128730898 = 1 ∧ iter 192 1158578081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128730898 ↔ P 1158578081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 128730898 = iter 191 1158578081 := by
  decide +kernel
/-- Cell 6 at j = 3492: u = 99 + 3492*128 = 447075, B = 257515282, arrivals 182/120. -/
theorem cell6_arrivals :
    iter 182 257515282 = 1 ∧ iter 120 2317637537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257515282 ↔ P 2317637537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 257515282 = iter 181 2317637537 := by
  decide +kernel
/-- Cell 7 at j = 3492: u = 35 + 3492*256 = 893987, B = 514936594, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 514936594 = 1 ∧ iter 118 4634429345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514936594 ↔ P 4634429345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51551804. -/
theorem cell7_meet : iter 16 514936594 = iter 16 4634429345 := by
  decide +kernel
/-- Cell 8 at j = 3492: u = 419 + 3492*512 = 1788323, B = 1030074130, arrivals 195/119. -/
theorem cell8_arrivals :
    iter 195 1030074130 = 1 ∧ iter 119 9270667169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030074130 ↔ P 9270667169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 194, value 2. -/
theorem cell8_meet : iter 194 1030074130 = iter 194 9270667169 := by
  decide +kernel
/-- Cell 9 at j = 3492: u = 675 + 3492*1024 = 3576483, B = 2060054290, arrivals 177/185. -/
theorem cell9_arrivals :
    iter 177 2060054290 = 1 ∧ iter 185 18540488609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2060054290 ↔ P 18540488609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 2060054290 = iter 184 18540488609 := by
  decide +kernel
/-- Cell 10 at j = 3492: u = 163 + 3492*2048 = 7151779, B = 4119424786, arrivals 113/124. -/
theorem cell10_arrivals :
    iter 113 4119424786 = 1 ∧ iter 124 37074823073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4119424786 ↔ P 37074823073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4119424786 ≠ iter k 37074823073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3492: u = 1187 + 3492*4096 = 14304419, B = 8239345426, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 8239345426 = 1 ∧ iter 133 74154108833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8239345426 ↔ P 74154108833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 130496204. -/
theorem cell11_meet : iter 25 8239345426 = iter 25 74154108833 := by
  decide +kernel
/-- Cell 12 at j = 3492: u = 7331 + 3492*8192 = 28613795, B = 16481546002, arrivals 126/329. -/
theorem cell12_arrivals :
    iter 126 16481546002 = 1 ∧ iter 329 148333914017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16481546002 ↔ P 148333914017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16481546002 ≠ iter k 148333914017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3492: u = 3235 + 3492*16384 = 57216163, B = 32956509970, arrivals 200/200. -/
theorem cell13_arrivals :
    iter 200 32956509970 = 1 ∧ iter 200 296608589729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32956509970 ↔ P 296608589729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 132273101. -/
theorem cell13_meet : iter 46 32956509970 = iter 46 296608589729 := by
  decide +kernel
/-- Cell 14 at j = 3492: u = 11427 + 3492*32768 = 114437283, B = 65915875090, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 65915875090 = 1 ∧ iter 190 593242875809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65915875090 ↔ P 593242875809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 96, value 16126391. -/
theorem cell14_meet : iter 96 65915875090 = iter 96 593242875809 := by
  decide +kernel
/-- Cell 16 at j = 3492: u = 27811 + 3492*131072 = 457731235, B = 263653191442, arrivals 268/203. -/
theorem cell16_arrivals :
    iter 268 263653191442 = 1 ∧ iter 203 2372878722977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263653191442 ↔ P 2372878722977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 263653191442 ≠ iter k 2372878722977 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3492: u = 224419 + 3492*262144 = 915631267, B = 527403609874, arrivals 307/250. -/
theorem cell17_arrivals :
    iter 307 527403609874 = 1 ∧ iter 250 4746632488865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527403609874 ↔ P 4746632488865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 527403609874 ≠ iter k 4746632488865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3492: u = 93347 + 3492*524288 = 1830907043, B = 1054602456850, arrivals 205/205. -/
theorem cell18_arrivals :
    iter 205 1054602456850 = 1 ∧ iter 205 9491422111649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054602456850 ↔ P 9491422111649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 38, value 165153971. -/
theorem cell18_meet : iter 38 1054602456850 = iter 38 9491422111649 := by
  decide +kernel
/-- Cell 28 at j = 3492: u = 409824419 + 3492*452984832 = 1582232857763, B = 911366126071570, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 911366126071570 = 1 ∧ iter 256 8202295134644129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911366126071570 ↔ P 8202295134644129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 131, value 10345853. -/
theorem cell28_meet : iter 131 911366126071570 = iter 131 8202295134644129 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3492: [0, 3, 4, 10, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4022866 ≠ iter k 36205793 ∧
    iter k 32188690 ≠ iter k 289698209 ∧
    iter k 64375570 ≠ iter k 579380129 ∧
    iter k 4119424786 ≠ iter k 37074823073 ∧
    iter k 16481546002 ≠ iter k 148333914017 ∧
    iter k 263653191442 ≠ iter k 2372878722977 ∧
    iter k 527403609874 ≠ iter k 4746632488865 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3492
