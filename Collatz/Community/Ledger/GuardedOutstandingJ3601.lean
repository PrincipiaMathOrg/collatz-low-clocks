set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3601.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3601, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3601 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3601.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3601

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










/-- Cell 0 at j = 3601: u = 0 + 3601*2 = 7202, B = 4148434, arrivals 57/168. -/
theorem cell0_arrivals :
    iter 57 4148434 = 1 ∧ iter 168 37335905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4148434 ↔ P 37335905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4148434 ≠ iter k 37335905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3601: u = 1 + 3601*4 = 14405, B = 8297362, arrivals 131/139. -/
theorem cell1_arrivals :
    iter 131 8297362 = 1 ∧ iter 139 74676257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8297362 ↔ P 74676257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8297362 = iter 138 74676257 := by
  decide +kernel
/-- Cell 2 at j = 3601: u = 7 + 3601*8 = 28815, B = 16597522, arrivals 124/86. -/
theorem cell2_arrivals :
    iter 124 16597522 = 1 ∧ iter 86 149377697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16597522 ↔ P 149377697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 16597522 = iter 123 149377697 := by
  decide +kernel
/-- Cell 3 at j = 3601: u = 11 + 3601*16 = 57627, B = 33193234, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 33193234 = 1 ∧ iter 114 298739105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33193234 ↔ P 298739105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 10105229. -/
theorem cell3_meet : iter 35 33193234 = iter 35 298739105 := by
  decide +kernel
/-- Cell 4 at j = 3601: u = 19 + 3601*32 = 115251, B = 66384658, arrivals 210/134. -/
theorem cell4_arrivals :
    iter 210 66384658 = 1 ∧ iter 134 597461921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66384658 ↔ P 597461921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 209, value 2. -/
theorem cell4_meet : iter 209 66384658 = iter 209 597461921 := by
  decide +kernel
/-- Cell 5 at j = 3601: u = 3 + 3601*64 = 230467, B = 132749074, arrivals 143/135. -/
theorem cell5_arrivals :
    iter 143 132749074 = 1 ∧ iter 135 1194741665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132749074 ↔ P 1194741665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 132749074 = iter 142 1194741665 := by
  decide +kernel
/-- Cell 6 at j = 3601: u = 99 + 3601*128 = 461027, B = 265551634, arrivals 98/174. -/
theorem cell6_arrivals :
    iter 98 265551634 = 1 ∧ iter 174 2389964705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265551634 ↔ P 2389964705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 265551634 = iter 173 2389964705 := by
  decide +kernel
/-- Cell 7 at j = 3601: u = 35 + 3601*256 = 921891, B = 531009298, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 531009298 = 1 ∧ iter 99 4779083681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531009298 ↔ P 4779083681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 79741334. -/
theorem cell7_meet : iter 17 531009298 = iter 17 4779083681 := by
  decide +kernel
/-- Cell 8 at j = 3601: u = 419 + 3601*512 = 1844131, B = 1062219538, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 1062219538 = 1 ∧ iter 130 9559975841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062219538 ↔ P 9559975841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 55, value 2023400. -/
theorem cell8_meet : iter 55 1062219538 = iter 55 9559975841 := by
  decide +kernel
/-- Cell 9 at j = 3601: u = 675 + 3601*1024 = 3688099, B = 2124345106, arrivals 215/139. -/
theorem cell9_arrivals :
    iter 215 2124345106 = 1 ∧ iter 139 19119105953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2124345106 ↔ P 19119105953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 214, value 2. -/
theorem cell9_meet : iter 214 2124345106 = iter 214 19119105953 := by
  decide +kernel
/-- Cell 10 at j = 3601: u = 163 + 3601*2048 = 7375011, B = 4248006418, arrivals 121/186. -/
theorem cell10_arrivals :
    iter 121 4248006418 = 1 ∧ iter 186 38232057761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4248006418 ↔ P 38232057761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4248006418 ≠ iter k 38232057761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3601: u = 1187 + 3601*4096 = 14750883, B = 8496508690, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 8496508690 = 1 ∧ iter 122 76468578209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8496508690 ↔ P 76468578209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 191603414. -/
theorem cell11_meet : iter 34 8496508690 = iter 34 76468578209 := by
  decide +kernel
/-- Cell 12 at j = 3601: u = 7331 + 3601*8192 = 29506723, B = 16995872530, arrivals 142/150. -/
theorem cell12_arrivals :
    iter 142 16995872530 = 1 ∧ iter 150 152962852769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16995872530 ↔ P 152962852769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 16995872530 = iter 149 152962852769 := by
  decide +kernel
/-- Cell 13 at j = 3601: u = 3235 + 3601*16384 = 59002019, B = 33985163026, arrivals 135/181. -/
theorem cell13_arrivals :
    iter 135 33985163026 = 1 ∧ iter 181 305866467233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33985163026 ↔ P 305866467233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 33985163026 = iter 180 305866467233 := by
  decide +kernel
/-- Cell 14 at j = 3601: u = 11427 + 3601*32768 = 118008995, B = 67973181202, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 67973181202 = 1 ∧ iter 152 611758630817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67973181202 ↔ P 611758630817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 91, value 729974. -/
theorem cell14_meet : iter 91 67973181202 = iter 91 611758630817 := by
  decide +kernel
/-- Cell 16 at j = 3601: u = 27811 + 3601*131072 = 472018083, B = 271882415890, arrivals 154/108. -/
theorem cell16_arrivals :
    iter 154 271882415890 = 1 ∧ iter 108 2446941743009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271882415890 ↔ P 2446941743009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 153, value 2. -/
theorem cell16_meet : iter 153 271882415890 = iter 153 2446941743009 := by
  decide +kernel
/-- Cell 17 at j = 3601: u = 224419 + 3601*262144 = 944204963, B = 543862058770, arrivals 139/204. -/
theorem cell17_arrivals :
    iter 139 543862058770 = 1 ∧ iter 204 4894758528929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543862058770 ↔ P 4894758528929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 543862058770 ≠ iter k 4894758528929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3601: u = 93347 + 3601*524288 = 1888054435, B = 1087519354642, arrivals 156/156. -/
theorem cell18_arrivals :
    iter 156 1087519354642 = 1 ∧ iter 156 9787674191777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087519354642 ↔ P 9787674191777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 99, value 45623. -/
theorem cell18_meet : iter 99 1087519354642 = iter 99 9787674191777 := by
  decide +kernel
/-- Cell 28 at j = 3601: u = 409824419 + 3601*452984832 = 1631608204451, B = 939806325763858, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 939806325763858 = 1 ∧ iter 229 8458256931874721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939806325763858 ↔ P 8458256931874721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 120, value 9990632. -/
theorem cell28_meet : iter 120 939806325763858 = iter 120 8458256931874721 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3601: [0, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4148434 ≠ iter k 37335905 ∧
    iter k 4248006418 ≠ iter k 38232057761 ∧
    iter k 543862058770 ≠ iter k 4894758528929 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3601
