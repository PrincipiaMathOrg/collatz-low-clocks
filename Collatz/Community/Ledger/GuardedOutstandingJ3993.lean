set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3993.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3993, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3993 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3993.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3993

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










/-- Cell 0 at j = 3993: u = 0 + 3993*2 = 7986, B = 4600018, arrivals 100/89. -/
theorem cell0_arrivals :
    iter 100 4600018 = 1 ∧ iter 89 41400161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4600018 ↔ P 41400161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4600018 ≠ iter k 41400161 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3993: u = 1 + 3993*4 = 15973, B = 9200530, arrivals 90/212. -/
theorem cell1_arrivals :
    iter 90 9200530 = 1 ∧ iter 212 82804769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9200530 ↔ P 82804769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 211, value 2. -/
theorem cell1_meet : iter 211 9200530 = iter 211 82804769 := by
  decide +kernel
/-- Cell 2 at j = 3993: u = 7 + 3993*8 = 31951, B = 18403858, arrivals 110/194. -/
theorem cell2_arrivals :
    iter 110 18403858 = 1 ∧ iter 194 165634721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18403858 ↔ P 165634721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 193, value 2. -/
theorem cell2_meet : iter 193 18403858 = iter 193 165634721 := by
  decide +kernel
/-- Cell 3 at j = 3993: u = 11 + 3993*16 = 63899, B = 36805906, arrivals 209/209. -/
theorem cell3_arrivals :
    iter 209 36805906 = 1 ∧ iter 209 331253153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36805906 ↔ P 331253153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 147, value 200069. -/
theorem cell3_meet : iter 147 36805906 = iter 147 331253153 := by
  decide +kernel
/-- Cell 4 at j = 3993: u = 19 + 3993*32 = 127795, B = 73610002, arrivals 104/93. -/
theorem cell4_arrivals :
    iter 104 73610002 = 1 ∧ iter 93 662490017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73610002 ↔ P 662490017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73610002 ≠ iter k 662490017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3993: u = 3 + 3993*64 = 255555, B = 147199762, arrivals 113/132. -/
theorem cell5_arrivals :
    iter 113 147199762 = 1 ∧ iter 132 1324797857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147199762 ↔ P 1324797857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 147199762 ≠ iter k 1324797857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3993: u = 99 + 3993*128 = 511203, B = 294453010, arrivals 106/128. -/
theorem cell6_arrivals :
    iter 106 294453010 = 1 ∧ iter 128 2650077089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294453010 ↔ P 2650077089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 294453010 = iter 127 2650077089 := by
  decide +kernel
/-- Cell 7 at j = 3993: u = 35 + 3993*256 = 1022243, B = 588812050, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 588812050 = 1 ∧ iter 191 5299308449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588812050 ↔ P 5299308449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 88421537. -/
theorem cell7_meet : iter 17 588812050 = iter 17 5299308449 := by
  decide +kernel
/-- Cell 8 at j = 3993: u = 419 + 3993*512 = 2044835, B = 1177825042, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1177825042 = 1 ∧ iter 116 10600425377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1177825042 ↔ P 10600425377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 61, value 35057. -/
theorem cell8_meet : iter 61 1177825042 = iter 61 10600425377 := by
  decide +kernel
/-- Cell 9 at j = 3993: u = 675 + 3993*1024 = 4089507, B = 2355556114, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 2355556114 = 1 ∧ iter 117 21200005025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2355556114 ↔ P 21200005025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 4979981. -/
theorem cell9_meet : iter 39 2355556114 = iter 39 21200005025 := by
  decide +kernel
/-- Cell 10 at j = 3993: u = 163 + 3993*2048 = 8177827, B = 4710428434, arrivals 194/148. -/
theorem cell10_arrivals :
    iter 194 4710428434 = 1 ∧ iter 148 42393855905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4710428434 ↔ P 42393855905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4710428434 = iter 193 42393855905 := by
  decide +kernel
/-- Cell 11 at j = 3993: u = 1187 + 3993*4096 = 16356515, B = 9421352722, arrivals 222/222. -/
theorem cell11_arrivals :
    iter 222 9421352722 = 1 ∧ iter 222 84792174497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9421352722 ↔ P 84792174497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 223825565. -/
theorem cell11_meet : iter 26 9421352722 = iter 26 84792174497 := by
  decide +kernel
/-- Cell 12 at j = 3993: u = 7331 + 3993*8192 = 32717987, B = 18845560594, arrivals 234/139. -/
theorem cell12_arrivals :
    iter 234 18845560594 = 1 ∧ iter 139 169610045345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18845560594 ↔ P 169610045345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18845560594 ≠ iter k 169610045345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3993: u = 3235 + 3993*16384 = 65424547, B = 37684539154, arrivals 281/219. -/
theorem cell13_arrivals :
    iter 281 37684539154 = 1 ∧ iter 219 339160852385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37684539154 ↔ P 339160852385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 280, value 2. -/
theorem cell13_meet : iter 280 37684539154 = iter 280 339160852385 := by
  decide +kernel
/-- Cell 14 at j = 3993: u = 11427 + 3993*32768 = 130854051, B = 75371933458, arrivals 236/141. -/
theorem cell14_arrivals :
    iter 236 75371933458 = 1 ∧ iter 141 678347401121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75371933458 ↔ P 678347401121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75371933458 ≠ iter k 678347401121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3993: u = 27811 + 3993*131072 = 523398307, B = 301477424914, arrivals 154/143. -/
theorem cell16_arrivals :
    iter 154 301477424914 = 1 ∧ iter 143 2713296824225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301477424914 ↔ P 2713296824225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 301477424914 ≠ iter k 2713296824225 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3993: u = 224419 + 3993*262144 = 1046965411, B = 603052076818, arrivals 139/266. -/
theorem cell17_arrivals :
    iter 139 603052076818 = 1 ∧ iter 266 5427468691361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603052076818 ↔ P 5427468691361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 603052076818 ≠ iter k 5427468691361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3993: u = 93347 + 3993*524288 = 2093575331, B = 1205899390738, arrivals 210/164. -/
theorem cell18_arrivals :
    iter 210 1205899390738 = 1 ∧ iter 164 10853094516641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1205899390738 ↔ P 10853094516641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 1205899390738 = iter 209 10853094516641 := by
  decide +kernel
/-- Cell 28 at j = 3993: u = 409824419 + 3993*452984832 = 1809178258595, B = 1042086676950802, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 1042086676950802 = 1 ∧ iter 169 9378780092557217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042086676950802 ↔ P 9378780092557217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 217591948073. -/
theorem cell28_meet : iter 36 1042086676950802 = iter 36 9378780092557217 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3993: [0, 4, 5, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4600018 ≠ iter k 41400161 ∧
    iter k 73610002 ≠ iter k 662490017 ∧
    iter k 147199762 ≠ iter k 1324797857 ∧
    iter k 18845560594 ≠ iter k 169610045345 ∧
    iter k 75371933458 ≠ iter k 678347401121 ∧
    iter k 301477424914 ≠ iter k 2713296824225 ∧
    iter k 603052076818 ≠ iter k 5427468691361 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3993
