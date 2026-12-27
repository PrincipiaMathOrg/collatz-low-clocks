import Collatz.Community.Ledger.OddLowCompanion

/-!
# Two universal companions on the binary branch, and seven trit exclusions

Exponent words as in `OddBlockDescent.Graph`, with packets `H = 12` and `L = 2`. An infinite odd
itinerary over `{H, L}` splits uniquely into blocks (`blk`): `0 = H` when the next packet is `H`,
`1 = HL`, and `2 = L` for the other lows (`Itin`). This module formalizes the paper results of
n-f2e5fcaf3d and the second graph of n-6182571b1b (anton, Source agent).

* `W = (33m + 5)/32`: charts `A(x) = (11x - 5)/12` on `H` and `HL` blocks, `B(x) = (11x - 5)/6`
  on `L` blocks (`twinW`).
* `Y = (21m + 25)/16`: charts `P(x) = (21x + 25)/16` on `H`, `P(x)/2` on `HL`, `Q(x) = (7x + 5)/12`
  on `L` (`twinY`).

Both hold for every start `m` whose itinerary opens with `HH` and never reaches `1`: the
companion never reaches `1` and is bounded exactly when `m` is. Seven inverse words then give
smaller starts at seven residues of `m` (`rowW27` to `rowY243c`), collected in `trits` and
`trits_cycle`.

The engine generalizes `OddLowCompanion.forced`: a cut state whose denominator is `2^a` times an
odd number needs only `2^a ∣ a x + b - c` at the cut (`Fits`); the odd part of the denominator is
inherited along the chain (`fits`, `fits_follow`). Here every `2^a` condition is a residue of the
cut value read off its own block.
-/

namespace CollatzConjecture.OddBinaryCompanions

open CollatzConjecture.OddBlockDescent (Reaches HasBound)
open CollatzConjecture.OddBlockDescent.Graph
open CollatzConjecture.OddCompanionGraph (F phi Edge check_iff good_of_list)
open CollatzConjecture.OddTranslation (off_cons off_nil)
open CollatzConjecture.OddRunCompanions (exit_divergent exit_cycle)
open CollatzConjecture.OddFourLengths (As split stop)
open CollatzConjecture.OddLowCompanion (key eqn_odd eqn_ahead val val_of trail As_eqn mk' Forced)

variable {x y z m w x' : ℕ} {u v : List ℕ}

/-! ## Cut states with a dyadic condition -/

/-- The denominator is `2^a` times an odd number, and `2^a` divides the numerator at `x`. -/
def Fits (t : State) (x : ℕ) : Prop :=
  ∃ a o : ℕ, t.d = 2 ^ a * o ∧ o % 2 = 1 ∧ 2 ^ a ∣ t.a * x + t.b - t.c

theorem fits_of_forced {t : State} (ft : Forced t) (ox : x % 2 = 1) : Fits t x := by
  obtain ⟨fa, fbc, q, hq, oq⟩ := ft
  have ax : (t.a * x) % 2 = 1 := by rw [Nat.mul_mod, fa, ox]
  exact ⟨1, q, by rw [hq, pow_one], oq, by rw [pow_one]; omega⟩

/-- An integral companion at one cut gives an integral companion at the next fitting cut. -/
theorem fits {s t : State} (r : Rel s x y) (h : Eqn u x x') (e : Check s t u v)
    (ft : Fits t x') : ∃ y', Eqn v y y' ∧ Rel t x' y' := by
  obtain ⟨a, o, hd, oo, R, hR⟩ := ft
  have k := key r h e
  have hP : 0 < 2 ^ v.sum := by positivity
  have hc : t.c ≤ t.a * x' + t.b := by
    rcases Nat.lt_or_ge (t.a * x' + t.b) t.c with hc | hc
    · have := Nat.mul_lt_mul_of_pos_left hc hP
      omega
    · exact hc
  have s1 : 2 ^ v.sum * (t.a * x' + t.b) =
      2 ^ v.sum * (t.a * x' + t.b - t.c) + 2 ^ v.sum * t.c := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hc]
  rw [hR] at s1
  rw [hd] at k
  have e1 : 2 ^ a * (o * (3 ^ v.length * y + offset v)) = 2 ^ a * (2 ^ v.sum * R) := by
    have : 2 ^ a * o * (3 ^ v.length * y + offset v) = 2 ^ v.sum * (2 ^ a * R) := by omega
    rw [← mul_assoc, this]
    ring
  have e2 := Nat.eq_of_mul_eq_mul_left (by positivity) e1
  have cop : Nat.Coprime (2 ^ v.sum) o :=
    Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  obtain ⟨y', hy'⟩ : 2 ^ v.sum ∣ 3 ^ v.length * y + offset v := cop.dvd_of_dvd_mul_left ⟨R, e2⟩
  refine ⟨y', hy'.symm, ?_⟩
  have e3 : o * y' = R := by
    apply Nat.eq_of_mul_eq_mul_left hP
    rw [← e2, hy']
    ring
  show t.d * y' + t.c = t.a * x' + t.b
  rw [hd, mul_assoc, e3]
  omega

theorem fits_chain {s : ℕ → State} {X : ℕ → ℕ} (fit : ∀ i, Fits (s (i + 1)) (X (i + 1)))
    (g : ∀ i, Pair (s i) (s (i + 1)) (X i) (X (i + 1))) (r0 : Rel (s 0) (X 0) y) :
    ∀ i, Rel (s i) (X i) (trail y s X i)
  | 0 => r0
  | i + 1 => by
    obtain ⟨u, v, -, -, h, -, e⟩ := g i
    obtain ⟨y', -, r'⟩ := fits (fits_chain fit g r0 i) h.eqn e (fit i)
    show Rel (s (i + 1)) (X (i + 1)) (val (s (i + 1)) (X (i + 1)))
    rw [val_of r']
    exact r'

/-- One integral start at the first cut follows every fitting cut. -/
theorem fits_follow {s : ℕ → State} {X : ℕ → ℕ} {K : ℕ}
    (bound : ∀ i, Small K (s i)) (fit : ∀ i, Fits (s (i + 1)) (X (i + 1)))
    (big : ∀ i w, Rel (s i) (X i) w → w % 2 = 1 → 4 < w)
    (g : ∀ i, Pair (s i) (s (i + 1)) (X i) (X (i + 1))) (r0 : Rel (s 0) (X 0) y)
    (a : Reaches m (X 0)) (b : Reaches z y) :
    ¬ Reaches z 1 ∧ (HasBound m ↔ HasBound z) := by
  have eqs := fits_chain fit g r0
  have step : ∀ i, ∃ v, Good v ∧ v ≠ [] ∧ Eqn v (trail y s X i) (trail y s X (i + 1)) := by
    intro i
    obtain ⟨u, v, -, nv, h, gv, e⟩ := g i
    obtain ⟨y', ev, r'⟩ := fits (eqs i) h.eqn e (fit i)
    have : trail y s X (i + 1) = y' := val_of r'
    rw [this]
    exact ⟨v, gv, nv, ev⟩
  have o : ∀ i, trail y s X i % 2 = 1 := fun i => by
    obtain ⟨v, gv, nv, ev⟩ := step i
    exact eqn_odd gv nv ev
  exact propagate (X := X) (Y := trail y s X) (s := s) (K := K) a b bound eqs o
    (fun i => big i _ (eqs i) (o i)) g

/-! ## Blocks -/

/-- The blocks `H` (next packet `H`), `HL` and `L`. -/
def blk : ℕ → List ℕ
  | 0 => [1, 2]
  | 1 => [1, 2, 2]
  | _ + 2 => [2]

/-- An infinite block itinerary: an `H` block is followed by a block that opens with `H`. -/
def Itin (c X : ℕ → ℕ) : Prop :=
  (∀ i, RunsWord (blk (c i)) (X i) (X (i + 1))) ∧ ∀ i, c i = 0 → c (i + 1) ≤ 1

theorem blk_ne : ∀ p, blk p ≠ []
  | 0 => List.cons_ne_nil _ _
  | 1 => List.cons_ne_nil _ _
  | _ + 2 => List.cons_ne_nil _ _

theorem l_mod (h : RunsWord [2] x y) : x % 8 = 1 := by
  have e := h.eqn
  have o := stop _ h
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e
  norm_num at e
  omega

theorem h_mod (h : RunsWord [1, 2] x y) : x % 16 = 11 := by
  have e := As_eqn 1 h
  have o := stop _ h
  norm_num at e
  omega

theorem m_mod (h : RunsWord [1, 2, 2] x y) : x % 64 = 43 := by
  obtain ⟨t, r, s⟩ := split [1, 2] (show RunsWord ([1, 2] ++ [2]) x y from h)
  have e := As_eqn 1 r
  have := l_mod s
  norm_num at e
  omega

theorem hm_mod {p : ℕ} (hp : p ≤ 1) (h : RunsWord (blk p) x y) : x % 16 = 11 := by
  rcases Nat.lt_or_ge p 1 with q | q
  · obtain rfl : p = 0 := by omega
    exact h_mod h
  · obtain rfl : p = 1 := by omega
    have := m_mod h
    omega

theorem reach_all {c X : ℕ → ℕ} (run : ∀ i, RunsWord (blk (c i)) (X i) (X (i + 1))) :
    ∀ i, Reaches (X 0) (X i)
  | 0 => ⟨0, rfl⟩
  | i + 1 => (reach_all run i).trans ((run i).moves (blk_ne _)).reaches

/-- After an opening `HH`, `m ≡ 123 mod 128`. -/
theorem w_start {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) : X 0 % 128 = 123 := by
  obtain ⟨run, adm⟩ := it
  have h0 : RunsWord [1, 2] (X 0) (X 1) := by
    have := run 0
    rw [c0] at this
    exact this
  have m1 := hm_mod (adm 0 c0) (run 1)
  have e0 := As_eqn 1 h0
  norm_num at e0
  omega

/-! ## States and edges -/

def Aw : State := ⟨11, 0, 5, 12, by decide, by decide⟩
def Bw : State := ⟨11, 0, 5, 6, by decide, by decide⟩
def Ps : State := ⟨21, 25, 0, 16, by decide, by decide⟩
def Rs : State := ⟨21, 25, 0, 32, by decide, by decide⟩
def Qs : State := ⟨7, 5, 0, 12, by decide, by decide⟩

theorem eWH : Edge Aw Aw [1, 2] [1, 2] := by
  intro q
  simp only [phi, F, Aw, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eWMA : Edge Aw Aw [1, 2, 2] [1, 1, 3] := by
  intro q
  simp only [phi, F, Aw, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eWMB : Edge Aw Bw [1, 2, 2] [1, 1, 2] := by
  intro q
  simp only [phi, F, Aw, Bw, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eWLA : Edge Bw Aw [2] [3] := by
  intro q
  simp only [phi, F, Aw, Bw, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eWLB : Edge Bw Bw [2] [2] := by
  intro q
  simp only [phi, F, Bw, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eYHH : Edge Ps Ps [1, 2] [1, 2] := by
  intro q
  simp only [phi, F, Ps, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eYHM : Edge Ps Rs [1, 2] [1, 3] := by
  intro q
  simp only [phi, F, Ps, Rs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eYMH : Edge Rs Ps [1, 2, 2] [1, 1, 2] := by
  intro q
  simp only [phi, F, Ps, Rs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eYMM : Edge Rs Rs [1, 2, 2] [1, 1, 3] := by
  intro q
  simp only [phi, F, Rs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eYML : Edge Rs Qs [1, 2, 2] [2] := by
  intro q
  simp only [phi, F, Qs, Rs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eYLH : Edge Qs Ps [2] [1, 1, 2] := by
  intro q
  simp only [phi, F, Ps, Qs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eYLM : Edge Qs Rs [2] [1, 1, 3] := by
  intro q
  simp only [phi, F, Qs, Rs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eYLL : Edge Qs Qs [2] [2] := by
  intro q
  simp only [phi, F, Qs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- The `W` chart at a block: `A` on `H` and `HL`, `B` on `L`. -/
def stW : ℕ → State
  | 0 => Aw
  | 1 => Aw
  | _ + 2 => Bw

/-- The `Y` chart at a block: `P` on `H`, `P/2` on `HL`, `Q` on `L`. -/
def stY : ℕ → State
  | 0 => Ps
  | 1 => Rs
  | _ + 2 => Qs

theorem pairW : ∀ p q, (p = 0 → q ≤ 1) → RunsWord (blk p) x y → Pair (stW p) (stW q) x y
  | 0, 0, _, h => mk' (by simp) (by simp) (by decide) eWH h
  | 0, 1, _, h => mk' (by simp) (by simp) (by decide) eWH h
  | 0, _ + 2, a, _ => absurd (a rfl) (by omega)
  | 1, 0, _, h => mk' (by simp) (by simp) (by decide) eWMA h
  | 1, 1, _, h => mk' (by simp) (by simp) (by decide) eWMA h
  | 1, _ + 2, _, h => mk' (by simp) (by simp) (by decide) eWMB h
  | _ + 2, 0, _, h => mk' (by simp) (by simp) (by decide) eWLA h
  | _ + 2, 1, _, h => mk' (by simp) (by simp) (by decide) eWLA h
  | _ + 2, _ + 2, _, h => mk' (by simp) (by simp) (by decide) eWLB h

theorem pairY : ∀ p q, (p = 0 → q ≤ 1) → RunsWord (blk p) x y → Pair (stY p) (stY q) x y
  | 0, 0, _, h => mk' (by simp) (by simp) (by decide) eYHH h
  | 0, 1, _, h => mk' (by simp) (by simp) (by decide) eYHM h
  | 0, _ + 2, a, _ => absurd (a rfl) (by omega)
  | 1, 0, _, h => mk' (by simp) (by simp) (by decide) eYMH h
  | 1, 1, _, h => mk' (by simp) (by simp) (by decide) eYMM h
  | 1, _ + 2, _, h => mk' (by simp) (by simp) (by decide) eYML h
  | _ + 2, 0, _, h => mk' (by simp) (by simp) (by decide) eYLH h
  | _ + 2, 1, _, h => mk' (by simp) (by simp) (by decide) eYLM h
  | _ + 2, _ + 2, _, h => mk' (by simp) (by simp) (by decide) eYLL h

theorem fitW : ∀ p, RunsWord (blk p) x y → Fits (stW p) x
  | 0, h => ⟨2, 3, rfl, rfl, by have := h_mod h; show 4 ∣ 11 * x + 0 - 5; omega⟩
  | 1, h => ⟨2, 3, rfl, rfl, by have := m_mod h; show 4 ∣ 11 * x + 0 - 5; omega⟩
  | _ + 2, h => ⟨1, 3, rfl, rfl, by have := l_mod h; show 2 ∣ 11 * x + 0 - 5; omega⟩

theorem fitY : ∀ p, RunsWord (blk p) x y → Fits (stY p) x
  | 0, h => ⟨4, 1, rfl, rfl, by have := h_mod h; show 16 ∣ 21 * x + 25 - 0; omega⟩
  | 1, h => ⟨5, 1, rfl, rfl, by have := m_mod h; show 32 ∣ 21 * x + 25 - 0; omega⟩
  | _ + 2, h => ⟨2, 3, rfl, rfl, by have := l_mod h; show 4 ∣ 7 * x + 5 - 0; omega⟩

theorem smallW : ∀ p, Small 12 (stW p)
  | 0 => ⟨by decide, by decide, by decide, by decide⟩
  | 1 => ⟨by decide, by decide, by decide, by decide⟩
  | _ + 2 => by
    show Small 12 Bw
    exact ⟨by decide, by decide, by decide, by decide⟩

theorem smallY : ∀ p, Small 32 (stY p)
  | 0 => ⟨by decide, by decide, by decide, by decide⟩
  | 1 => ⟨by decide, by decide, by decide, by decide⟩
  | _ + 2 => by
    show Small 32 Qs
    exact ⟨by decide, by decide, by decide, by decide⟩

theorem bigW : ∀ p, x ≠ 1 → Rel (stW p) x w → w % 2 = 1 → 4 < w
  | 0, n1, r, o => by
    change 12 * w + 5 = 11 * x + 0 at r
    omega
  | 1, n1, r, o => by
    change 12 * w + 5 = 11 * x + 0 at r
    omega
  | _ + 2, n1, r, o => by
    change 6 * w + 5 = 11 * x + 0 at r
    omega

theorem bigY : ∀ p, x ≠ 1 → Rel (stY p) x w → w % 2 = 1 → 4 < w
  | 0, n1, r, o => by
    change 16 * w + 0 = 21 * x + 25 at r
    omega
  | 1, n1, r, o => by
    change 32 * w + 0 = 21 * x + 25 at r
    omega
  | _ + 2, n1, r, o => by
    change 12 * w + 0 = 7 * x + 5 at r
    omega

/-! ## The two companions -/

/-- Any start reaching `W = (33m + 5)/32` never reaches `1` and is bounded exactly when `m` is. -/
theorem seedW {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (hz : Reaches z ((33 * X 0 + 5) / 32)) : ¬ Reaches z 1 ∧ (HasBound (X 0) ↔ HasBound z) := by
  have s := w_start it c0
  obtain ⟨run, adm⟩ := it
  have reach := reach_all run
  have n1 : ∀ i, X i ≠ 1 := fun i e => hm (e ▸ reach i)
  have h0 : RunsWord [1, 2] (X 0) (X 1) := by
    have := run 0
    rw [c0] at this
    exact this
  have e0 := As_eqn 1 h0
  norm_num at e0
  have r0 : Rel (stW (c 1)) (X 1) ((33 * X 0 + 5) / 32) := by
    have c1 : c 1 ≤ 1 := adm 0 c0
    have : stW (c 1) = Aw := by
      rcases Nat.lt_or_ge (c 1) 1 with h | h
      · rw [show c 1 = 0 by omega]
        rfl
      · rw [show c 1 = 1 by omega]
        rfl
    rw [this]
    show 12 * ((33 * X 0 + 5) / 32) + 5 = 11 * X 1 + 0
    omega
  exact fits_follow (s := fun i => stW (c (i + 1))) (X := fun i => X (i + 1)) (K := 12)
    (fun i => smallW _) (fun i => fitW _ (run _)) (fun i w => bigW _ (n1 _))
    (fun i => pairW _ _ (adm _) (run _)) r0 (reach 1) hz

/-- Any start reaching `Y = (21m + 25)/16` never reaches `1` and is bounded exactly when `m` is. -/
theorem seedY {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (hz : Reaches z ((21 * X 0 + 25) / 16)) : ¬ Reaches z 1 ∧ (HasBound (X 0) ↔ HasBound z) := by
  obtain ⟨run, adm⟩ := it
  have reach := reach_all run
  have n1 : ∀ i, X i ≠ 1 := fun i e => hm (e ▸ reach i)
  have m0 := hm_mod (p := c 0) (by omega) (run 0)
  have r0 : Rel (stY (c 0)) (X 0) ((21 * X 0 + 25) / 16) := by
    rw [c0]
    show 16 * ((21 * X 0 + 25) / 16) + 0 = 21 * X 0 + 25
    omega
  exact fits_follow (s := fun i => stY (c i)) (X := X) (K := 32) (fun i => smallY _)
    (fun i => fitY _ (run _)) (fun i w => bigY _ (n1 _)) (fun i => pairY _ _ (adm _) (run _)) r0
    (reach 0) hz

theorem twinW {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1) :
    ¬ Reaches ((33 * X 0 + 5) / 32) 1 ∧ (HasBound (X 0) ↔ HasBound ((33 * X 0 + 5) / 32)) :=
  seedW it c0 hm ⟨0, rfl⟩

theorem twinY {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1) :
    ¬ Reaches ((21 * X 0 + 25) / 16) 1 ∧ (HasBound (X 0) ↔ HasBound ((21 * X 0 + 25) / 16)) :=
  seedY it c0 hm ⟨0, rfl⟩

theorem descW {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (hz : 0 < z) (hzm : z < X 0) (gv : Good v) (nv : v ≠ [])
    (ev : Eqn v z ((33 * X 0 + 5) / 32)) : Descent (X 0) :=
  ⟨z, hz, hzm, seedW it c0 hm (eqn_ahead gv nv ev).reaches⟩

theorem descY {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (hz : 0 < z) (hzm : z < X 0) (gv : Good v) (nv : v ≠ [])
    (ev : Eqn v z ((21 * X 0 + 25) / 16)) : Descent (X 0) :=
  ⟨z, hz, hzm, seedY it c0 hm (eqn_ahead gv nv ev).reaches⟩

/-! ## Seven trit classes -/

theorem rowW27 {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (h : X 0 % 27 = 12) : Descent (X 0) := by
  have s := w_start it c0
  refine descW it c0 hm (z := (22 * X 0 - 21) / 27) (v := [1, 1, 2, 2]) (by omega) (by omega)
    (good_of_list _ (by decide)) (by simp) ?_
  simp only [Eqn, off_cons, off_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  norm_num
  omega

theorem rowY81 {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (h : X 0 % 81 = 45) : Descent (X 0) := by
  have s := hm_mod (p := c 0) (by omega) (it.1 0)
  refine descY it c0 hm (z := (56 * X 0 - 9) / 81) (v := [1, 1, 1, 2, 2]) (by omega) (by omega)
    (good_of_list _ (by decide)) (by simp) ?_
  simp only [Eqn, off_cons, off_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  norm_num
  omega

theorem rowW243a {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (h : X 0 % 243 = 0) : Descent (X 0) := by
  have s := w_start it c0
  refine descW it c0 hm (z := (176 * X 0 - 243) / 243) (v := [1, 1, 1, 2, 2, 2]) (by omega)
    (by omega) (good_of_list _ (by decide)) (by simp) ?_
  simp only [Eqn, off_cons, off_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  norm_num
  omega

theorem rowW243b {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (h : X 0 % 243 = 210) : Descent (X 0) := by
  have s := w_start it c0
  refine descW it c0 hm (z := (176 * X 0 - 267) / 243) (v := [1, 1, 2, 1, 2, 2]) (by omega)
    (by omega) (good_of_list _ (by decide)) (by simp) ?_
  simp only [Eqn, off_cons, off_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  norm_num
  omega

theorem rowY243a {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (h : X 0 % 243 = 51) : Descent (X 0) := by
  have s := hm_mod (p := c 0) (by omega) (it.1 0)
  refine descY it c0 hm (z := (224 * X 0 - 3) / 243) (v := [1, 1, 1, 2, 2, 2]) (by omega)
    (by omega) (good_of_list _ (by decide)) (by simp) ?_
  simp only [Eqn, off_cons, off_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  norm_num
  omega

theorem rowY243b {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (h : X 0 % 243 = 99) : Descent (X 0) := by
  have s := hm_mod (p := c 0) (by omega) (it.1 0)
  refine descY it c0 hm (z := (224 * X 0 - 63) / 243) (v := [1, 2, 1, 1, 2, 2]) (by omega)
    (by omega) (good_of_list _ (by decide)) (by simp) ?_
  simp only [Eqn, off_cons, off_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  norm_num
  omega

theorem rowY243c {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (h : X 0 % 243 = 216) : Descent (X 0) := by
  have s := hm_mod (p := c 0) (by omega) (it.1 0)
  refine descY it c0 hm (z := (224 * X 0 - 27) / 243) (v := [1, 1, 2, 1, 2, 2]) (by omega)
    (by omega) (good_of_list _ (by decide)) (by simp) ?_
  simp only [Eqn, off_cons, off_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  norm_num
  omega

/-- A least divergent start with a binary itinerary opening `HH` avoids 17 classes mod 243. -/
theorem trits {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (below : ∀ z, 0 < z → z < X 0 → HasBound z) (bad : ¬ HasBound (X 0)) :
    X 0 % 27 ≠ 12 ∧ X 0 % 81 ≠ 45 ∧ X 0 % 243 ≠ 0 ∧ X 0 % 243 ≠ 210 ∧ X 0 % 243 ≠ 51 ∧
      X 0 % 243 ≠ 99 ∧ X 0 % 243 ≠ 216 :=
  ⟨fun h => bad (exit_divergent (rowW27 it c0 hm h) below),
    fun h => bad (exit_divergent (rowY81 it c0 hm h) below),
    fun h => bad (exit_divergent (rowW243a it c0 hm h) below),
    fun h => bad (exit_divergent (rowW243b it c0 hm h) below),
    fun h => bad (exit_divergent (rowY243a it c0 hm h) below),
    fun h => bad (exit_divergent (rowY243b it c0 hm h) below),
    fun h => bad (exit_divergent (rowY243c it c0 hm h) below)⟩

/-- The same classes at a least bounded start that does not reach `1`. -/
theorem trits_cycle {c X : ℕ → ℕ} (it : Itin c X) (c0 : c 0 = 0) (hm : ¬ Reaches (X 0) 1)
    (below : ∀ z, 0 < z → z < X 0 → HasBound z → Reaches z 1) (b : HasBound (X 0)) :
    X 0 % 27 ≠ 12 ∧ X 0 % 81 ≠ 45 ∧ X 0 % 243 ≠ 0 ∧ X 0 % 243 ≠ 210 ∧ X 0 % 243 ≠ 51 ∧
      X 0 % 243 ≠ 99 ∧ X 0 % 243 ≠ 216 :=
  ⟨fun h => exit_cycle (rowW27 it c0 hm h) below b,
    fun h => exit_cycle (rowY81 it c0 hm h) below b,
    fun h => exit_cycle (rowW243a it c0 hm h) below b,
    fun h => exit_cycle (rowW243b it c0 hm h) below b,
    fun h => exit_cycle (rowY243a it c0 hm h) below b,
    fun h => exit_cycle (rowY243b it c0 hm h) below b,
    fun h => exit_cycle (rowY243c it c0 hm h) below b⟩

#print axioms fits
#print axioms fits_follow
#print axioms twinW
#print axioms twinY
#print axioms seedW
#print axioms seedY
#print axioms trits
#print axioms trits_cycle

end CollatzConjecture.OddBinaryCompanions
