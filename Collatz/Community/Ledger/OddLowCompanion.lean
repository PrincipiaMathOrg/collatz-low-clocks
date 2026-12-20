import Collatz.Community.Ledger.OddFourLengths

/-!
# A companion with ternary denominators on low and high runs

Exponent words as in `OddBlockDescent.Graph`: `RunsWord u x y` is an exact odd trajectory from `x`
to `y` with halving counts `u`. Write `L = 2` and `H = 12`. This module formalizes the paper
theorem n-6363df0ac7 (anton, Source agent) on itineraries `H^n L^j₁ H^k₁ L^j₂ H^k₂ ⋯`.

At a low entrance `x = 6T - 5` the companion is `Z(x) = 761T/81 - 10 = (761x - 1055)/486`. The cut
states are `Z`, `E(x) = (761x - 1271)/486` and `F(x) = (761x - 947)/162`, coded `0`, `1`, `2`. The
rows (`Row`) are

* from `Z`: `L H^(3+t)`, `L^(2+r) H^(3+t)` and `L H L^2 H^(2+t)` back to `Z`, `L^(2+r) H` to `E`;
* from `E` and from `F`: `L^2 H`, `L^3 H` to `E`, `L^4 H` to `F`, `L^j H^(3+t)` (`2 ≤ j ≤ 4`) to `Z`,

with `r, t` free in every row. Extra highs are read in the state `Zh = Z/2` (`highs`, `ext`), and
long lows in `Wl(x) = (761x - 707)/54` (`lows`).

The cut states have denominator twice an odd number (`Forced`). Then an integral companion at one
cut gives an integral companion at the next (`forced`), and the next edge makes it odd
(`eqn_odd`): no congruence is needed at any cut. `forced_follow` carries one integral start along
the whole path. An exponent equation already gives a trajectory, even with an even end
(`eqn_ahead`).

Main results, for `m` with odd itinerary `H^n` followed by a path of rows (`Path`):

* `twin`: `P(m) = (2283m + 1175)/2048` never reaches `1` and is bounded exactly when `m` is;
* `residue`: if `m ≡ 18 mod 27`, the smaller start `(761m - 387)/864` does the same;
* `opening62`: after `H^n L^6 H^2` a path from `Z` gives a smaller start;
* `opening41F`, `opening41Z`: after `H^n L^4 H` a path from `F`, or `L H^(3+t)` and a path from `Z`.

Only these companion constructions are formalized.
-/

namespace CollatzConjecture.OddLowCompanion

open CollatzConjecture.OddBlockDescent (Reaches HasBound)
open CollatzConjecture.OddBlockDescent.Graph
open CollatzConjecture.OddCompanionGraph (F phi Edge check_iff good_nil good_cons good_append
  good_of_list)
open CollatzConjecture.OddTranslation (off_cons off_nil)
open CollatzConjecture.OddRunCompanions (recast exit_divergent exit_cycle)
open CollatzConjecture.OddFourLengths (As split stop)

variable {x y z m w x' n k : ℕ} {u v : List ℕ}

/-! ## Companions with ternary denominators -/

/-- Denominator twice an odd number, and an even numerator at odd arguments. -/
def Forced (s : State) : Prop := s.a % 2 = 1 ∧ (s.b + s.c) % 2 = 1 ∧ ∃ q, s.d = 2 * q ∧ q % 2 = 1

/-- The edge identity on actual values. -/
theorem key {s t : State} (r : Rel s x y) (h : Eqn u x x') (e : Check s t u v) :
    t.d * (3 ^ v.length * y + offset v) + 2 ^ v.sum * t.c = 2 ^ v.sum * (t.a * x' + t.b) := by
  have r' : (s.d : ℤ) * y + s.c = s.a * x + s.b := by exact_mod_cast r
  have h' : (2 : ℤ) ^ u.sum * x' = 3 ^ u.length * x + offset u := by exact_mod_cast h
  have h1 : (2 : ℤ) ^ v.sum * s.d * t.a * 3 ^ u.length = 3 ^ v.length * t.d * 2 ^ u.sum * s.a := by
    exact_mod_cast e.1
  have h2 : (2 : ℤ) ^ v.sum * s.d * (t.a * offset u + t.b * 2 ^ u.sum) +
      3 ^ v.length * t.d * 2 ^ u.sum * s.c =
      2 ^ v.sum * s.d * t.c * 2 ^ u.sum + 3 ^ v.length * t.d * 2 ^ u.sum * s.b +
        offset v * 2 ^ u.sum * s.d * t.d := by
    exact_mod_cast e.2
  have k : ((s.d : ℤ) * 2 ^ u.sum) * (t.d * (3 ^ v.length * y + offset v) + 2 ^ v.sum * t.c) =
      ((s.d : ℤ) * 2 ^ u.sum) * (2 ^ v.sum * (t.a * x' + t.b)) := by
    linear_combination (2 ^ u.sum * t.d * 3 ^ v.length : ℤ) * r' -
      (s.d * 2 ^ v.sum * t.a : ℤ) * h' - (x : ℤ) * h1 - h2
  have p : ((s.d : ℤ) * 2 ^ u.sum) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast s.pd.ne') (pow_ne_zero _ two_ne_zero)
  exact_mod_cast mul_left_cancel₀ p k

/-- At a cut state of the forced shape the next companion value is an integer. -/
theorem forced {s t : State} (r : Rel s x y) (h : RunsWord u x x') (e : Check s t u v)
    (ft : Forced t) : ∃ y', Eqn v y y' ∧ Rel t x' y' := by
  obtain ⟨fa, fbc, q, hq, oq⟩ := ft
  have k := key r h.eqn e
  have ox : x' % 2 = 1 := stop u h
  have hP : 0 < 2 ^ v.sum := by positivity
  have ax : (t.a * x') % 2 = 1 := by rw [Nat.mul_mod, fa, ox]
  have ev : (t.a * x' + t.b + t.c) % 2 = 0 := by omega
  rw [hq] at k
  have hc : t.c ≤ t.a * x' + t.b := by
    rcases Nat.lt_or_ge (t.a * x' + t.b) t.c with hc | hc
    · have := Nat.mul_lt_mul_of_pos_left hc hP
      omega
    · exact hc
  obtain ⟨M, hM⟩ : ∃ M, t.a * x' + t.b - t.c = 2 * M := ⟨(t.a * x' + t.b - t.c) / 2, by omega⟩
  have e1 : q * (3 ^ v.length * y + offset v) = 2 ^ v.sum * M := by
    have s1 : 2 ^ v.sum * (t.a * x' + t.b) = 2 ^ v.sum * (t.a * x' + t.b - t.c) + 2 ^ v.sum * t.c := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hc]
    rw [hM] at s1
    have s2 : 2 * (q * (3 ^ v.length * y + offset v)) = 2 * (2 ^ v.sum * M) := by
      have : 2 * q * (3 ^ v.length * y + offset v) = 2 ^ v.sum * (2 * M) := by omega
      rw [← mul_assoc, this]
      ring
    omega
  have cop : Nat.Coprime (2 ^ v.sum) q :=
    Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  obtain ⟨y', hy'⟩ : 2 ^ v.sum ∣ 3 ^ v.length * y + offset v :=
    cop.dvd_of_dvd_mul_left ⟨M, e1⟩
  refine ⟨y', hy'.symm, ?_⟩
  have e2 : q * y' = M := by
    apply Nat.eq_of_mul_eq_mul_left hP
    rw [← e1, hy']
    ring
  show t.d * y' + t.c = t.a * x' + t.b
  rw [hq, mul_assoc, e2]
  omega

/-- The first odd step of an exponent equation. -/
theorem head_step {e : ℕ} {l : List ℕ} (h : Eqn (e :: l) x y) :
    ∃ t, 2 ^ e * t = 3 * x + 1 ∧ Eqn l t y := by
  have h' : 2 ^ (e + l.sum) * y = 3 ^ (l.length + 1) * x + (3 ^ l.length + 2 ^ e * offset l) := h
  have hs : 2 ^ e * (2 ^ l.sum * y) = 3 ^ l.length * (3 * x + 1) + 2 ^ e * offset l := by
    rw [← mul_assoc, ← pow_add, h', pow_succ]
    ring
  have d : 2 ^ e ∣ 3 ^ l.length * (3 * x + 1) := by
    have : 2 ^ e ∣ 3 ^ l.length * (3 * x + 1) + 2 ^ e * offset l := by
      rw [← hs]
      exact dvd_mul_right _ _
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp this
  have cp : Nat.Coprime (2 ^ e) (3 ^ l.length) := Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨t, ht⟩ := cp.dvd_of_dvd_mul_left d
  refine ⟨t, ht.symm, ?_⟩
  show 2 ^ l.sum * y = 3 ^ l.length * t + offset l
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ e by positivity)
  rw [hs, ht]
  ring

theorem start_odd {e : ℕ} (he : 0 < e) (ht : 2 ^ e * y = 3 * x + 1) : x % 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have : 3 * x + 1 = 2 * (2 ^ k * y) := by rw [← ht, pow_succ]; ring
  omega

/-- A nonempty exponent equation starts at an odd number. -/
theorem eqn_odd (g : Good v) (ne : v ≠ []) (h : Eqn v x y) : x % 2 = 1 := by
  obtain ⟨e, l, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨t, ht, -⟩ := head_step h
  exact start_odd (g e (by simp)) ht

/-- A nonempty exponent equation is a trajectory, whatever the parity of its end. -/
theorem eqn_ahead : ∀ {v : List ℕ} {x y : ℕ}, Good v → v ≠ [] → Eqn v x y → Ahead x y
  | [], _, _, _, ne, _ => (ne rfl).elim
  | e :: l, x, y, g, _, h => by
    obtain ⟨t, ht, hl⟩ := head_step h
    have a : Ahead x t := odd_move (start_odd (g e (by simp)) ht) ht
    by_cases nl : l = []
    · subst nl
      have : y = t := by simpa [Eqn, off_nil] using hl
      rw [this]
      exact a
    · exact a.then_reaches (eqn_ahead (fun i hi => g i (List.mem_cons_of_mem e hi)) nl hl).reaches

/-- An odd value and its triple plus one meet after one step. -/
theorem meet (ox : x % 2 = 1) (h : Ahead x y) : Reaches (3 * x + 1) y := by
  obtain ⟨k, hk, e⟩ := h
  have s : collatzStep x = 3 * x + 1 := by simp [collatzStep, Nat.even_iff, ox]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply, s] at e
  exact ⟨j, e⟩

/-- The companion value of a state at a cut. -/
def val (s : State) (x : ℕ) : ℕ := (s.a * x + s.b - s.c) / s.d

theorem val_of {s : State} (r : Rel s x y) : val s x = y := by
  have r' : s.d * y + s.c = s.a * x + s.b := r
  unfold val
  rw [← r', Nat.add_sub_cancel, Nat.mul_div_cancel_left _ s.pd]

/-- The companion along the cuts, from the start value `y`. -/
def trail (y : ℕ) (s : ℕ → State) (X : ℕ → ℕ) : ℕ → ℕ
  | 0 => y
  | i + 1 => val (s (i + 1)) (X (i + 1))

theorem chain {s : ℕ → State} {X : ℕ → ℕ} (shape : ∀ i, Forced (s i))
    (g : ∀ i, Pair (s i) (s (i + 1)) (X i) (X (i + 1))) (r0 : Rel (s 0) (X 0) y) :
    ∀ i, Rel (s i) (X i) (trail y s X i)
  | 0 => r0
  | i + 1 => by
    obtain ⟨u, v, -, -, h, -, e⟩ := g i
    obtain ⟨y', -, r'⟩ := forced (chain shape g r0 i) h e (shape (i + 1))
    show Rel (s (i + 1)) (X (i + 1)) (val (s (i + 1)) (X (i + 1)))
    rw [val_of r']
    exact r'

/-- One integral companion at the first cut, of a start `z` or of `3z + 1`, follows every cut. -/
theorem forced_follow {s : ℕ → State} {X : ℕ → ℕ} {K : ℕ}
    (bound : ∀ i, Small K (s i)) (shape : ∀ i, Forced (s i))
    (big : ∀ i w, Rel (s i) (X i) w → w % 2 = 1 → 4 < w)
    (g : ∀ i, Pair (s i) (s (i + 1)) (X i) (X (i + 1))) (r0 : Rel (s 0) (X 0) y)
    (a : Reaches m (X 0)) (b : Reaches z y ∨ Reaches z (3 * y + 1)) :
    ¬ Reaches z 1 ∧ (HasBound m ↔ HasBound z) := by
  have eqs := chain shape g r0
  have step : ∀ i, ∃ v, Good v ∧ v ≠ [] ∧ Eqn v (trail y s X i) (trail y s X (i + 1)) := by
    intro i
    obtain ⟨u, v, -, nv, h, gv, e⟩ := g i
    obtain ⟨y', ev, r'⟩ := forced (eqs i) h e (shape (i + 1))
    have : trail y s X (i + 1) = y' := val_of r'
    rw [this]
    exact ⟨v, gv, nv, ev⟩
  have o : ∀ i, trail y s X i % 2 = 1 := fun i => by
    obtain ⟨v, gv, nv, ev⟩ := step i
    exact eqn_odd gv nv ev
  have large : ∀ i, 4 < trail y s X i := fun i => big i _ (eqs i) (o i)
  have mv : ∀ i, Ahead (trail y s X i) (trail y s X (i + 1)) := fun i => by
    obtain ⟨v, gv, nv, ev⟩ := step i
    exact eqn_ahead gv nv ev
  rcases b with b | b
  · exact propagate (X := X) (Y := trail y s X) (s := s) (K := K) a b bound eqs o large g
  · have b1 : Reaches z (trail y s X 1) := b.trans (meet (o 0) (mv 0))
    have a1 : Reaches m (X 1) := by
      obtain ⟨u, v, nu, -, h, -, -⟩ := g 0
      exact a.trans (h.moves nu).reaches
    exact propagate (X := fun i => X (i + 1)) (Y := fun i => trail y s X (i + 1))
      (s := fun i => s (i + 1)) (K := K) a1 b1 (fun i => bound _) (fun i => eqs _) (fun i => o _)
      (fun i => large _) (fun i => g _)

/-! ## Words -/

/-- `L^j`. -/
def Ls (j : ℕ) : List ℕ := List.replicate j 2

/-- `(11)^p`. -/
def Ones : ℕ → List ℕ
  | 0 => []
  | p + 1 => 1 :: 1 :: Ones p

theorem As_add (b : ℕ) : ∀ a, As (a + b) = As a ++ As b
  | 0 => by rw [Nat.zero_add]; rfl
  | a + 1 => by
    rw [Nat.add_right_comm]
    show 1 :: 2 :: As (a + b) = 1 :: 2 :: (As a ++ As b)
    rw [As_add b a]

theorem good_As : ∀ t, Good (As t)
  | 0 => good_nil
  | t + 1 => good_cons one_pos (good_cons two_pos (good_As t))

theorem good_Ls (r : ℕ) : Good (Ls r) := by
  intro a ha
  rw [List.eq_of_mem_replicate (show a ∈ List.replicate r 2 from ha)]
  exact two_pos

theorem good_Ones : ∀ p, Good (Ones p)
  | 0 => good_nil
  | p + 1 => good_cons one_pos (good_cons one_pos (good_Ones p))

theorem Ls_split (r : ℕ) : Ls (r + 3) = [2, 2] ++ (Ls r ++ [2]) := by
  show 2 :: 2 :: List.replicate (r + 1) 2 = 2 :: 2 :: (List.replicate r 2 ++ [2])
  rw [List.replicate_succ']

theorem join (u : List ℕ) : ∀ {x y z : ℕ}, RunsWord u x y → RunsWord v y z → RunsWord (u ++ v) x z := by
  induction u with
  | nil =>
    intro x y z h g
    obtain ⟨rfl, -⟩ := h
    exact g
  | cons e u ih =>
    intro x y z h g
    obtain ⟨he, hx, t, ht, r⟩ := h
    exact ⟨he, hx, t, ht, ih r g⟩

/-- A high run: `8^k (y + 5) = 9^k (x + 5)`. -/
theorem As_eqn : ∀ (k : ℕ) {x y : ℕ}, RunsWord (As k) x y → 8 ^ k * (y + 5) = 9 ^ k * (x + 5)
  | 0, x, y, h => by
    have h' : x = y ∧ y % 2 = 1 := h
    rw [h'.1]
    ring
  | k + 1, x, y, h => by
    have h' : RunsWord ([1, 2] ++ As k) x y := h
    obtain ⟨t, r, s⟩ := split _ h'
    have e := r.eqn
    simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
      List.sum_nil] at e
    norm_num at e
    have ih := As_eqn k s
    calc 8 ^ (k + 1) * (y + 5) = 8 * (8 ^ k * (y + 5)) := by ring
      _ = 8 * (9 ^ k * (t + 5)) := by rw [ih]
      _ = 9 ^ k * (8 * t + 40) := by ring
      _ = 9 ^ k * (9 * x + 5 + 40) := by rw [e]
      _ = 9 ^ (k + 1) * (x + 5) := by ring

theorem As_dvd (h : RunsWord (As (n + k)) x y) : 8 ^ k ∣ x + 5 := by
  have e := As_eqn _ h
  have d : 8 ^ (n + k) ∣ 9 ^ (n + k) * (x + 5) := ⟨y + 5, e.symm⟩
  have cp : Nat.Coprime (8 ^ (n + k)) (9 ^ (n + k)) := Nat.Coprime.pow _ _ (by norm_num)
  exact (pow_dvd_pow 8 (by omega : k ≤ n + k)).trans (cp.dvd_of_dvd_mul_left d)

/-! ## States -/

def Zs : State := ⟨761, 0, 1055, 486, by decide, by decide⟩
def Es : State := ⟨761, 0, 1271, 486, by decide, by decide⟩
def Fs : State := ⟨761, 0, 947, 162, by decide, by decide⟩
def Zh : State := ⟨761, 0, 1055, 972, by decide, by decide⟩
def Wl : State := ⟨761, 0, 707, 54, by decide, by decide⟩
def Z3 : State := ⟨2283, 0, 2679, 486, by decide, by decide⟩
def S0 : State := ⟨761, 0, 387, 864, by decide, by decide⟩
def Pst : State := ⟨2283, 1175, 0, 2048, by decide, by decide⟩
def S1 : State := ⟨761, 0, 1315, 1024, by decide, by decide⟩
def S2 : State := ⟨761, 0, 6435, 2048, by decide, by decide⟩
def Y2 : State := ⟨761, 0, 2243, 1458, by decide, by decide⟩
def Sh : State := ⟨761, 3789, 0, 32, by decide, by decide⟩
def Sk (k : ℕ) : State := ⟨761, 3805, 2 ^ k, 2 ^ k, by decide, by positivity⟩

/-- The cut states: `0 = Z`, `1 = E`, `2 = F`. -/
def st : ℕ → State
  | 0 => Zs
  | 1 => Es
  | _ => Fs

theorem small_st : ∀ l, Small 1271 (st l)
  | 0 => ⟨by decide, by decide, by decide, by decide⟩
  | 1 => ⟨by decide, by decide, by decide, by decide⟩
  | _ + 2 => by
    show Small 1271 Fs
    exact ⟨by decide, by decide, by decide, by decide⟩

theorem forced_st : ∀ l, Forced (st l)
  | 0 => ⟨rfl, rfl, 243, rfl, rfl⟩
  | 1 => ⟨rfl, rfl, 243, rfl, rfl⟩
  | _ + 2 => by
    show Forced Fs
    exact ⟨rfl, rfl, 81, rfl, rfl⟩

theorem forced_Z3 : Forced Z3 := ⟨rfl, rfl, 243, rfl, rfl⟩

theorem big_st : ∀ l x w, Rel (st l) x w → w % 2 = 1 → 4 < w
  | 0, x, w, r, o => by
    change 486 * w + 1055 = 761 * x + 0 at r
    omega
  | 1, x, w, r, o => by
    change 486 * w + 1271 = 761 * x + 0 at r
    omega
  | _ + 2, x, w, r, o => by
    change 162 * w + 947 = 761 * x + 0 at r
    omega

/-! ## Edges -/

theorem e1 : Edge Zs Zs [2, 1, 2, 1, 2, 1, 2] [1, 3, 1, 3, 1, 1, 1] := by
  intro q
  simp only [phi, F, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e1h : Edge Zs Zh [2, 1, 2, 1, 2, 1, 2] [1, 3, 1, 3, 1, 1, 2] := by
  intro q
  simp only [phi, F, Zh, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e2 : Edge Zs Zs [2, 2, 1, 2, 1, 2, 1, 2] [1, 1, 1, 5, 2, 1, 1, 1] := by
  intro q
  simp only [phi, F, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e2h : Edge Zs Zh [2, 2, 1, 2, 1, 2, 1, 2] [1, 1, 1, 5, 2, 1, 1, 2] := by
  intro q
  simp only [phi, F, Zh, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eW : Edge Zs Wl [2, 2] [1, 1, 1, 1] := by
  intro q
  simp only [phi, F, Wl, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eWW : Edge Wl Wl [2] [2] := by
  intro q
  simp only [phi, F, Wl, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eWZ : Edge Wl Zs [2, 1, 2, 1, 2, 1, 2] [6, 2, 1, 1, 1] := by
  intro q
  simp only [phi, F, Wl, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eWZh : Edge Wl Zh [2, 1, 2, 1, 2, 1, 2] [6, 2, 1, 1, 2] := by
  intro q
  simp only [phi, F, Wl, Zh, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e3 : Edge Zs Zs [2, 1, 2, 2, 2, 1, 2, 1, 2] [1, 3, 2, 1, 2, 2, 1, 1, 2] := by
  intro q
  simp only [phi, F, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e3h : Edge Zs Zh [2, 1, 2, 2, 2, 1, 2, 1, 2] [1, 3, 2, 1, 2, 2, 1, 1, 3] := by
  intro q
  simp only [phi, F, Zh, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eZE : Edge Zs Es [2, 2, 1, 2] [1, 1, 1, 4] := by
  intro q
  simp only [phi, F, Es, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eWE : Edge Wl Es [2, 1, 2] [5] := by
  intro q
  simp only [phi, F, Es, Wl, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eHH : Edge Zh Zh [1, 2] [1, 2] := by
  intro q
  simp only [phi, F, Zh, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eHZ : Edge Zh Zs [1, 2] [1, 1] := by
  intro q
  simp only [phi, F, Zh, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eE2 : Edge Es Es [2, 2, 1, 2] [1, 2, 2, 2] := by
  intro q
  simp only [phi, F, Es, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eE3 : Edge Es Es [2, 2, 2, 1, 2] [1, 2, 1, 2, 3] := by
  intro q
  simp only [phi, F, Es, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eE4 : Edge Es Fs [2, 2, 2, 2, 1, 2] [1, 2, 1, 4, 1, 1, 1] := by
  intro q
  simp only [phi, F, Es, Fs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eEZ2 : Edge Es Zs [2, 2, 1, 2, 1, 2, 1, 2] [1, 2, 2, 3, 2, 1, 1, 1] := by
  intro q
  simp only [phi, F, Es, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eEZ2h : Edge Es Zh [2, 2, 1, 2, 1, 2, 1, 2] [1, 2, 2, 3, 2, 1, 1, 2] := by
  intro q
  simp only [phi, F, Es, Zh, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eEZ3 : Edge Es Zs [2, 2, 2, 1, 2, 1, 2, 1, 2] [1, 2, 1, 2, 4, 2, 1, 1, 1] := by
  intro q
  simp only [phi, F, Es, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eEZ3h : Edge Es Zh [2, 2, 2, 1, 2, 1, 2, 1, 2] [1, 2, 1, 2, 4, 2, 1, 1, 2] := by
  intro q
  simp only [phi, F, Es, Zh, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eEZ4 : Edge Es Zs [2, 2, 2, 2, 1, 2, 1, 2, 1, 2] [1, 2, 1, 4, 1, 1, 4, 1, 1, 1] := by
  intro q
  simp only [phi, F, Es, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eEZ4h : Edge Es Zh [2, 2, 2, 2, 1, 2, 1, 2, 1, 2] [1, 2, 1, 4, 1, 1, 4, 1, 1, 2] := by
  intro q
  simp only [phi, F, Es, Zh, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eF2 : Edge Fs Es [2, 2, 1, 2] [1, 4, 2] := by
  intro q
  simp only [phi, F, Es, Fs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eF3 : Edge Fs Es [2, 2, 2, 1, 2] [1, 3, 2, 3] := by
  intro q
  simp only [phi, F, Es, Fs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eF4 : Edge Fs Fs [2, 2, 2, 2, 1, 2] [1, 3, 4, 1, 1, 1] := by
  intro q
  simp only [phi, F, Fs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eFZ2 : Edge Fs Zs [2, 2, 1, 2, 1, 2, 1, 2] [1, 4, 3, 2, 1, 1, 1] := by
  intro q
  simp only [phi, F, Fs, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eFZ2h : Edge Fs Zh [2, 2, 1, 2, 1, 2, 1, 2] [1, 4, 3, 2, 1, 1, 2] := by
  intro q
  simp only [phi, F, Fs, Zh, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eFZ3 : Edge Fs Zs [2, 2, 2, 1, 2, 1, 2, 1, 2] [1, 3, 2, 4, 2, 1, 1, 1] := by
  intro q
  simp only [phi, F, Fs, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eFZ3h : Edge Fs Zh [2, 2, 2, 1, 2, 1, 2, 1, 2] [1, 3, 2, 4, 2, 1, 1, 2] := by
  intro q
  simp only [phi, F, Fs, Zh, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eFZ4 : Edge Fs Zs [2, 2, 2, 2, 1, 2, 1, 2, 1, 2] [1, 3, 4, 1, 1, 4, 1, 1, 1] := by
  intro q
  simp only [phi, F, Fs, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eFZ4h : Edge Fs Zh [2, 2, 2, 2, 1, 2, 1, 2, 1, 2] [1, 3, 4, 1, 1, 4, 1, 1, 2] := by
  intro q
  simp only [phi, F, Fs, Zh, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eP0 : Edge S0 Pst [] [1, 1, 2, 2] := by
  intro q
  simp only [phi, F, Pst, S0, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem ePP : Edge Pst Pst [1, 2] [1, 2] := by
  intro q
  simp only [phi, F, Pst, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem ePZ : Edge Pst Zs [1, 2, 1, 2, 1, 2, 1, 2] [1, 1] := by
  intro q
  simp only [phi, F, Pst, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eS1 : Edge S1 S1 [1, 2] [1, 2] := by
  intro q
  simp only [phi, F, S1, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eS1F : Edge S1 Fs [1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 1, 2] [1, 3, 1, 1, 1, 2, 2, 1, 1, 1] := by
  intro q
  simp only [phi, F, Fs, S1, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eS2 : Edge S2 S2 [1, 2] [1, 2] := by
  intro q
  simp only [phi, F, S2, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eS2Y : Edge S2 Y2 [1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 1, 2] [1, 1, 2, 1, 4, 1, 2, 1] := by
  intro q
  simp only [phi, F, S2, Y2, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eYZ : Edge Y2 Zs [2, 1, 2, 1, 2, 1, 2] [1, 1, 1, 4, 1, 1, 1, 1] := by
  intro q
  simp only [phi, F, Y2, Zs, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eYZh : Edge Y2 Zh [2, 1, 2, 1, 2, 1, 2] [1, 1, 1, 4, 1, 1, 1, 2] := by
  intro q
  simp only [phi, F, Y2, Zh, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eSk (k : ℕ) : Edge (Sk (k + 1)) (Sk k) [1, 2] [1, 1] := by
  intro q
  simp only [phi, F, Sk, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem eSh : Edge (Sk 5) Sh [1, 2] [1, 2] := by
  intro q
  simp only [phi, F, Sk, Sh, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eShZ : Edge Sh Z3 [1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2] [2, 1, 1, 1, 1, 4, 5, 2] := by
  intro q
  simp only [phi, F, Sh, Z3, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

/-! ## Loops and rows -/

theorem loopA {s : State} (e : Edge s s [1, 2] [1, 2]) : ∀ n, Edge s s (As n) (As n)
  | 0 => Edge.nil s
  | n + 1 => recast (e.trans (loopA e n)) rfl rfl

theorem loops (k : ℕ) : ∀ p, Edge (Sk (k + p)) (Sk k) (As p) (Ones p)
  | 0 => Edge.nil _
  | p + 1 => recast ((eSk (k + p)).trans (loops k p)) rfl rfl

theorem lows : ∀ r, Edge Wl Wl (Ls r) (Ls r)
  | 0 => Edge.nil Wl
  | r + 1 => recast (eWW.trans (lows r)) rfl rfl

theorem highs : ∀ t, Edge Zh Zs (As (t + 1)) (As t ++ [1, 1])
  | 0 => eHZ
  | t + 1 => recast (eHH.trans (highs t)) rfl rfl

/-- The output after `t` extra highs: `o` itself, or `oh`, `(12)^(t-1)` and `11`. -/
def outT (o oh : List ℕ) : ℕ → List ℕ
  | 0 => o
  | t + 1 => oh ++ (As t ++ [1, 1])

theorem ext {s : State} {w o oh : List ℕ} (e : Edge s Zs w o) (eh : Edge s Zh w oh) :
    ∀ t, Edge s Zs (w ++ As t) (outT o oh t)
  | 0 => recast e (List.append_nil w).symm rfl
  | t + 1 => eh.trans (highs t)

theorem good_outT {o oh : List ℕ} (go : Good o) (goh : Good oh) : ∀ t, Good (outT o oh t)
  | 0 => go
  | t + 1 => good_append goh (good_append (good_As t) (good_of_list _ (by decide)))

theorem outT_ne {o oh : List ℕ} (no : o ≠ []) (noh : oh ≠ []) : ∀ t, outT o oh t ≠ []
  | 0 => no
  | t + 1 => by simp [outT, noh]

/-- A row edge with a good nonempty output. -/
def Out (s t : State) (u : List ℕ) : Prop := ∃ v, v ≠ [] ∧ Good v ∧ Edge s t u v

theorem out_ext {s : State} {w o oh : List ℕ} (e : Edge s Zs w o) (eh : Edge s Zh w oh)
    (go : ∀ a ∈ o, 0 < a) (goh : ∀ a ∈ oh, 0 < a) (no : o ≠ []) (noh : oh ≠ []) (t : ℕ) :
    Out s Zs (w ++ As t) :=
  ⟨_, outT_ne no noh t, good_outT go goh t, ext e eh t⟩

theorem rowZ1 (t : ℕ) : Out Zs Zs ([2] ++ As 3 ++ As t) :=
  out_ext e1 e1h (by decide) (by decide) (by simp) (by simp) t

theorem rowZ3 (t : ℕ) : Out Zs Zs ([2, 1, 2, 2, 2] ++ As 2 ++ As t) :=
  out_ext e3 e3h (by decide) (by decide) (by simp) (by simp) t

theorem rowZ2 : ∀ r t, Out Zs Zs (Ls (r + 2) ++ As 3 ++ As t)
  | 0, t => out_ext e2 e2h (by decide) (by decide) (by simp) (by simp) t
  | r + 1, t => by
    obtain ⟨v, nv, gv, e⟩ := out_ext eWZ eWZh (by decide) (by decide) (by simp) (by simp) t
    refine ⟨[1, 1, 1, 1] ++ (Ls r ++ v), by simp, good_append (good_of_list _ (by decide))
      (good_append (good_Ls r) gv), recast (eW.trans ((lows r).trans e)) ?_ rfl⟩
    rw [show r + 1 + 2 = r + 3 by omega, Ls_split]
    simp only [List.append_assoc]
    rfl

theorem rowZE : ∀ r, Out Zs Es (Ls (r + 2) ++ [1, 2])
  | 0 => ⟨_, by simp, good_of_list _ (by decide), eZE⟩
  | r + 1 => by
    refine ⟨[1, 1, 1, 1] ++ (Ls r ++ [5]), by simp, good_append (good_of_list _ (by decide))
      (good_append (good_Ls r) (good_of_list _ (by decide))),
      recast (eW.trans ((lows r).trans eWE)) ?_ rfl⟩
    rw [show r + 1 + 2 = r + 3 by omega, Ls_split]
    simp only [List.append_assoc]
    rfl

theorem rowEZ (j t : ℕ) (h1 : 2 ≤ j) (h2 : j ≤ 4) : Out Es Zs (Ls j ++ As 3 ++ As t) := by
  obtain rfl | rfl | rfl : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  · exact out_ext eEZ2 eEZ2h (by decide) (by decide) (by simp) (by simp) t
  · exact out_ext eEZ3 eEZ3h (by decide) (by decide) (by simp) (by simp) t
  · exact out_ext eEZ4 eEZ4h (by decide) (by decide) (by simp) (by simp) t

theorem rowFZ (j t : ℕ) (h1 : 2 ≤ j) (h2 : j ≤ 4) : Out Fs Zs (Ls j ++ As 3 ++ As t) := by
  obtain rfl | rfl | rfl : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  · exact out_ext eFZ2 eFZ2h (by decide) (by decide) (by simp) (by simp) t
  · exact out_ext eFZ3 eFZ3h (by decide) (by decide) (by simp) (by simp) t
  · exact out_ext eFZ4 eFZ4h (by decide) (by decide) (by simp) (by simp) t

/-- The rows of the graph between the cut states `l` and `l'`. -/
def Row : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, 0, x, y => (∃ t, RunsWord ([2] ++ As 3 ++ As t) x y) ∨
      (∃ r t, RunsWord (Ls (r + 2) ++ As 3 ++ As t) x y) ∨
      (∃ t, RunsWord ([2, 1, 2, 2, 2] ++ As 2 ++ As t) x y)
  | 0, 1, x, y => ∃ r, RunsWord (Ls (r + 2) ++ [1, 2]) x y
  | 1, 0, x, y => ∃ j t, 2 ≤ j ∧ j ≤ 4 ∧ RunsWord (Ls j ++ As 3 ++ As t) x y
  | 1, 1, x, y => RunsWord [2, 2, 1, 2] x y ∨ RunsWord [2, 2, 2, 1, 2] x y
  | 1, 2, x, y => RunsWord [2, 2, 2, 2, 1, 2] x y
  | 2, 0, x, y => ∃ j t, 2 ≤ j ∧ j ≤ 4 ∧ RunsWord (Ls j ++ As 3 ++ As t) x y
  | 2, 1, x, y => RunsWord [2, 2, 1, 2] x y ∨ RunsWord [2, 2, 2, 1, 2] x y
  | 2, 2, x, y => RunsWord [2, 2, 2, 2, 1, 2] x y
  | _, _, _, _ => False

theorem mk {s t : State} (nu : u ≠ []) (o : Out s t u) (h : RunsWord u x y) : Pair s t x y := by
  obtain ⟨v, nv, gv, e⟩ := o
  exact ⟨u, v, nu, nv, h, gv, check_iff.mpr e⟩

theorem mk' {s t : State} (nu : u ≠ []) (nv : v ≠ []) (gv : ∀ a ∈ v, 0 < a) (e : Edge s t u v)
    (h : RunsWord u x y) : Pair s t x y :=
  ⟨u, v, nu, nv, h, gv, check_iff.mpr e⟩

theorem hop : ∀ {l l' : ℕ}, Row l l' x y → Pair (st l) (st l') x y
  | 0, 0, h => by
    rcases h with ⟨t, h⟩ | ⟨r, t, h⟩ | ⟨t, h⟩
    · exact mk (by simp) (rowZ1 t) h
    · exact mk (by simp [Ls]) (rowZ2 r t) h
    · exact mk (by simp) (rowZ3 t) h
  | 0, 1, h => by
    obtain ⟨r, h⟩ := h
    exact mk (by simp [Ls]) (rowZE r) h
  | 1, 0, h => by
    obtain ⟨j, t, h1, h2, h⟩ := h
    exact mk (by simp [Ls]; omega) (rowEZ j t h1 h2) h
  | 1, 1, h => by
    rcases h with h | h
    · exact mk' (by simp) (by simp) (by decide) eE2 h
    · exact mk' (by simp) (by simp) (by decide) eE3 h
  | 1, 2, h => mk' (by simp) (by simp) (by decide) eE4 h
  | 2, 0, h => by
    obtain ⟨j, t, h1, h2, h⟩ := h
    exact mk (by simp [Ls]; omega) (rowFZ j t h1 h2) h
  | 2, 1, h => by
    rcases h with h | h
    · exact mk' (by simp) (by simp) (by decide) eF2 h
    · exact mk' (by simp) (by simp) (by decide) eF3 h
  | 2, 2, h => mk' (by simp) (by simp) (by decide) eF4 h
  | 0, _ + 2, h => h.elim
  | 1, _ + 3, h => h.elim
  | 2, _ + 3, h => h.elim
  | _ + 3, _, h => h.elim

/-- The cuts `X` follow a path of rows from the cut state `l`. -/
def Path (l : ℕ) (X : ℕ → ℕ) : Prop :=
  ∃ L : ℕ → ℕ, L 0 = l ∧ ∀ i, Row (L i) (L (i + 1)) (X i) (X (i + 1))

theorem follow {l : ℕ} {X : ℕ → ℕ} (p : Path l X) (r0 : Rel (st l) (X 0) y)
    (a : Reaches m (X 0)) (b : Reaches z y ∨ Reaches z (3 * y + 1)) :
    ¬ Reaches z 1 ∧ (HasBound m ↔ HasBound z) := by
  obtain ⟨L, hL, hp⟩ := p
  subst hL
  exact forced_follow (s := fun i => st (L i)) (K := 1271) (fun i => small_st _)
    (fun i => forced_st _) (fun i w => big_st _ _ w) (fun i => hop (hp i)) r0 a b

/-- Start at `z` with `Rel S m z`; the entry edge lands on the forced cut state `t`. -/
theorem enter {S t : State} {X : ℕ → ℕ} {l : ℕ} (ht : t = st l) (p : Path l X)
    (r : Rel S m z) (h : RunsWord u m (X 0)) (nu : u ≠ []) (nv : v ≠ []) (gv : ∀ a ∈ v, 0 < a)
    (e : Edge S t u v) : ¬ Reaches z 1 ∧ (HasBound m ↔ HasBound z) := by
  subst ht
  obtain ⟨y, ey, ry⟩ := forced r h (check_iff.mpr e) (forced_st l)
  exact follow p ry (h.moves nu).reaches (Or.inl (eqn_ahead gv nv ey).reaches)

/-! ## The four results -/

/-- `P(m) = (2283m + 1175)/2048` is a second start along the same path. -/
theorem twin {X : ℕ → ℕ} (hA : RunsWord (As (n + 4)) m (X 0)) (p : Path 0 X) :
    ¬ Reaches ((2283 * m + 1175) / 2048) 1 ∧
      (HasBound m ↔ HasBound ((2283 * m + 1175) / 2048)) := by
  have d : 8 ^ 4 ∣ m + 5 := As_dvd hA
  norm_num at d
  have r : Rel Pst m ((2283 * m + 1175) / 2048) := by
    show 2048 * ((2283 * m + 1175) / 2048) + 0 = 2283 * m + 1175
    omega
  have g : ∀ a ∈ As n ++ [1, 1], 0 < a := by
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ha | ha
    · exact good_As n a ha
    · simp at ha; omega
  refine enter rfl p r hA (by simp [As]) (by simp) g (recast ((loopA ePP n).trans ePZ) ?_ rfl)
  rw [As_add 4 n]
  rfl

/-- At `m ≡ 18 mod 27` the start `(761m - 387)/864` is smaller. -/
theorem residue {X : ℕ → ℕ} (hA : RunsWord (As (n + 4)) m (X 0)) (p : Path 0 X)
    (h : m % 27 = 18) : Descent m := by
  have d : 8 ^ 4 ∣ m + 5 := As_dvd hA
  norm_num at d
  have r : Rel S0 m ((761 * m - 387) / 864) := by
    show 864 * ((761 * m - 387) / 864) + 387 = 761 * m + 0
    omega
  have g : ∀ a ∈ [1, 1, 2, 2] ++ (As n ++ [1, 1]), 0 < a := by
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ha | ha | ha
    · simp at ha; omega
    · exact good_As n a ha
    · simp at ha; omega
  refine ⟨_, by omega, by omega, enter rfl p r hA (by simp [As]) (by simp) g
    (recast (eP0.trans ((loopA ePP n).trans ePZ)) ?_ rfl)⟩
  rw [As_add 4 n]
  rfl

theorem residue_exit {X : ℕ → ℕ} (hA : RunsWord (As (n + 4)) m (X 0)) (p : Path 0 X)
    (below : ∀ z, 0 < z → z < m → HasBound z) (bad : ¬ HasBound m) : m % 27 ≠ 18 :=
  fun h => bad (exit_divergent (residue hA p h) below)

theorem residue_cycle {X : ℕ → ℕ} (hA : RunsWord (As (n + 4)) m (X 0)) (p : Path 0 X)
    (below : ∀ z, 0 < z → z < m → HasBound z → Reaches z 1) (b : HasBound m) : m % 27 ≠ 18 :=
  fun h => exit_cycle (residue hA p h) below b

/-- Opening `L^6 H^2`: the start `761(m + 5)/2^(n+10) - 1` meets the companion at the next low. -/
theorem opening62 {X : ℕ → ℕ} (hA : RunsWord (As (n + 7)) m w) (h : RunsWord (Ls 6 ++ As 2) w (X 0))
    (p : Path 0 X) : Descent m := by
  -- the companion at the next cut
  have h' : RunsWord ([2, 2, 2, 2, 2] ++ ([2] ++ As 2)) w (X 0) := h
  obtain ⟨a1, -, r1⟩ := split _ h'
  obtain ⟨b1, s1, s2⟩ := split _ r1
  have e1 := s1.eqn
  have e2 := As_eqn 2 s2
  have ox := stop _ s2
  simp only [Eqn, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil] at e1
  norm_num at e1 e2
  have r0 : Rel Zs (X 0) ((761 * X 0 - 1055) / 486) := by
    show 486 * ((761 * X 0 - 1055) / 486) + 1055 = 761 * X 0 + 0
    omega
  -- the start
  have d0 : 8 ^ (n + 7) ∣ m + 5 :=
    As_dvd (n := 0) (k := n + 7) (y := w) (by rw [Nat.zero_add]; exact hA)
  have d1 : 2 ^ (n + 10) ∣ m + 5 := by
    refine (pow_dvd_pow 2 (by omega : n + 10 ≤ 3 * (n + 7))).trans ?_
    rwa [pow_mul, show (2 : ℕ) ^ 3 = 8 by norm_num]
  obtain ⟨c, hc⟩ := d1
  have hP : 1024 ≤ 2 ^ (n + 10) := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with c0 | c0
    · rw [c0, mul_zero] at hc; omega
    · exact c0
  have r : Rel (Sk (n + 10)) m (761 * c - 1) := by
    show 2 ^ (n + 10) * (761 * c - 1) + 2 ^ (n + 10) = 761 * m + 3805
    have : 2 ^ (n + 10) * (761 * c - 1) + 2 ^ (n + 10) = 761 * (2 ^ (n + 10) * c) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      ring
    rw [this, ← hc]
    ring
  have lt : 761 * c - 1 < m := by
    have : 1024 * c ≤ 2 ^ (n + 10) * c := Nat.mul_le_mul_right c hP
    omega
  -- the entry edge, ending at 3 Z + 1
  have l := loops 5 (n + 5)
  rw [show 5 + (n + 5) = n + 10 by omega] at l
  have e : Edge (Sk (n + 10)) Z3 (As (n + 7) ++ (Ls 6 ++ As 2))
      (Ones (n + 5) ++ ([1, 2] ++ [2, 1, 1, 1, 1, 4, 5, 2])) := by
    refine recast (l.trans (eSh.trans eShZ)) ?_ rfl
    rw [show n + 7 = n + 5 + 2 by omega, As_add 2 (n + 5), List.append_assoc]
    rfl
  obtain ⟨y, ey, ry⟩ := forced r (join _ hA h) (check_iff.mpr e) forced_Z3
  have g : Good (Ones (n + 5) ++ ([1, 2] ++ [2, 1, 1, 1, 1, 4, 5, 2])) :=
    good_append (good_Ones _) (good_of_list _ (by decide))
  have a := eqn_ahead g (by simp) ey
  have hy : y = 3 * ((761 * X 0 - 1055) / 486) + 1 := by
    change 486 * y + 2679 = 2283 * X 0 + 0 at ry
    change 486 * ((761 * X 0 - 1055) / 486) + 1055 = 761 * X 0 + 0 at r0
    omega
  rw [hy] at a
  exact ⟨_, by omega, lt, follow p r0 ((join _ hA h).moves (by simp [As])).reaches
    (Or.inr a.reaches)⟩

/-- Opening `L^4 H` followed by a path from `F`: the start `(761m - 1315)/1024`. -/
theorem opening41F {X : ℕ → ℕ} (hA : RunsWord (As (n + 4)) m w)
    (h : RunsWord (Ls 4 ++ [1, 2]) w (X 0)) (p : Path 2 X) : Descent m := by
  have d : 8 ^ 4 ∣ m + 5 := As_dvd hA
  norm_num at d
  have r : Rel S1 m ((761 * m - 1315) / 1024) := by
    show 1024 * ((761 * m - 1315) / 1024) + 1315 = 761 * m + 0
    omega
  have g : ∀ a ∈ As n ++ [1, 3, 1, 1, 1, 2, 2, 1, 1, 1], 0 < a := by
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ha | ha
    · exact good_As n a ha
    · simp at ha; omega
  refine ⟨_, by omega, by omega, enter rfl p r (join _ hA h) (by simp [As]) (by simp) g
    (recast ((loopA eS1 n).trans eS1F) ?_ rfl)⟩
  rw [As_add 4 n, List.append_assoc]
  rfl

/-- Opening `L^4 H L H^(3+t)` followed by a path from `Z`: the start `(761m - 6435)/2048`. -/
theorem opening41Z {X : ℕ → ℕ} (t : ℕ) (hA : RunsWord (As (n + 4)) m w)
    (h : RunsWord (Ls 4 ++ [1, 2] ++ ([2] ++ As 3 ++ As t)) w (X 0)) (p : Path 0 X) :
    Descent m := by
  have d : 8 ^ 4 ∣ m + 5 := As_dvd hA
  norm_num at d
  have r : Rel S2 m ((761 * m - 6435) / 2048) := by
    show 2048 * ((761 * m - 6435) / 2048) + 6435 = 761 * m + 0
    omega
  obtain ⟨v, nv, gv, ev⟩ := out_ext eYZ eYZh (by decide) (by decide) (by simp) (by simp) t
  have g : ∀ a ∈ As n ++ ([1, 1, 2, 1, 4, 1, 2, 1] ++ v), 0 < a := by
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ha | ha | ha
    · exact good_As n a ha
    · simp at ha; omega
    · exact gv a ha
  refine ⟨_, by omega, by omega, enter rfl p r (join _ hA h) (by simp [As]) (by simp) g
    (recast ((loopA eS2 n).trans (eS2Y.trans ev)) ?_ rfl)⟩
  rw [As_add 4 n]
  simp only [List.append_assoc]
  rfl

#print axioms key
#print axioms forced
#print axioms eqn_ahead
#print axioms forced_follow
#print axioms hop
#print axioms twin
#print axioms residue
#print axioms residue_exit
#print axioms residue_cycle
#print axioms opening62
#print axioms opening41F
#print axioms opening41Z

end CollatzConjecture.OddLowCompanion
