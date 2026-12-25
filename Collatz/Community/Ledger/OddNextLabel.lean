import Collatz.Community.Ledger.OddRunCompanions

/-!
# Companions chosen by the upcoming block, and every word over `12` and `1112`

Exponent words as in `OddBlockDescent.Graph`: `RunsWord u x y` is an exact odd trajectory from `x`
to `y` with halving counts `u`.

`next_descent` is a form of `Graph.propagate` in which the state at a cut is a function `L x y` of
the block `x → y` that starts there, and the companion value is `f x y`. The facts at a cut may use
the previous and the next block, so propagation starts at the second cut; an `entry` hypothesis
supplies a smaller start `z < m` that reaches the companion there.

The application is anton's paper theorem n-097ed1fb59: for `A = 12`, `B = 1112`, every infinite
concatenation of `A` and `B` is excluded at a least start, with no congruence on `m`. The states are
`C(x) = (23x - 53)/24` before `A` and `U(x) = (23x - 25)/32` before `B`, with the four edges
`C A/21 C`, `C A/311 U`, `U B/111 C`, `U B/1211 U`. The entry is `U(m)` if the word starts with
`B`, `U(A(m))` if it starts with `AB`, and `(23m - 45)/32`, one odd step before `C(A(m))`, if it
starts with `AA` (`entry`).

Main results: `descentAB`, `must_exit_divergentAB`, `must_exit_cycleAB`.
-/

namespace CollatzConjecture.OddNextLabel

open CollatzConjecture.OddBlockDescent.Graph
open CollatzConjecture.OddCompanionGraph (F phi Edge check_iff good_of_list)
open CollatzConjecture.OddTranslation (off_cons off_nil)
open CollatzConjecture.OddRunCompanions (exit_divergent exit_cycle res12)

variable {x y z w v m : ℕ}

/-! ## Propagation with labels from the upcoming block -/

/-- The state at a cut is `L x y` for the block `x → y` starting there. -/
theorem next_descent {Hop : ℕ → ℕ → Prop} {L : ℕ → ℕ → State} {f : ℕ → ℕ → ℕ} {K : ℕ}
    (moves : ∀ x y, Hop x y → OddBlockDescent.Reaches x y)
    (small : ∀ x y, Hop x y → Small K (L x y))
    (cut : ∀ w x y z, Hop w x → Hop x y → Hop y z →
      Rel (L x y) x (f x y) ∧ f x y % 2 = 1 ∧ 4 < f x y)
    (pair : ∀ x y z, Hop x y → Hop y z → Pair (L x y) (L y z) x y)
    (entry : ∀ x y w v, Hop x y → Hop y w → Hop w v →
      ∃ z, 0 < z ∧ z < x ∧ OddBlockDescent.Reaches z (f y w))
    (g : ∃ X : ℕ → ℕ, X 0 = m ∧ ∀ i, Hop (X i) (X (i + 1))) : Descent m := by
  obtain ⟨X, rfl, h⟩ := g
  obtain ⟨z, z0, zm, rz⟩ := entry _ _ _ _ (h 0) (h 1) (h 2)
  refine ⟨z, z0, zm, ?_⟩
  exact propagate (X := fun i => X (i + 1)) (Y := fun i => f (X (i + 1)) (X (i + 2)))
    (s := fun i => L (X (i + 1)) (X (i + 2))) (K := K) (moves _ _ (h 0)) rz
    (fun i => small _ _ (h (i + 1)))
    (fun i => (cut _ _ _ _ (h i) (h (i + 1)) (h (i + 2))).1)
    (fun i => (cut _ _ _ _ (h i) (h (i + 1)) (h (i + 2))).2.1)
    (fun i => (cut _ _ _ _ (h i) (h (i + 1)) (h (i + 2))).2.2)
    (fun i => pair _ _ _ (h (i + 1)) (h (i + 2)))

/-- A companion at a cut reaches the companion at the next cut. -/
theorem reach_next {s t : State} {z z' : ℕ} (r : Rel s x z) (p : Pair s t x y) (q : Rel t y z')
    (o : z' % 2 = 1) : OddBlockDescent.Reaches z z' := by
  obtain ⟨u, v', -, nv, h, gv, c⟩ := p
  exact ((transfer r q c gv o h).moves nv).reaches

/-! ## n-097ed1fb59: words over `A = 12` and `B = 1112` -/

/-- `C(x) = (23x - 53)/24`, before `A`. -/
def SC : State := ⟨23, 0, 53, 24, by decide, by decide⟩
/-- `U(x) = (23x - 25)/32`, before `B`. -/
def SU : State := ⟨23, 0, 25, 32, by decide, by decide⟩

theorem eCC : Edge SC SC [1, 2] [2, 1] := by
  intro q
  simp only [phi, F, SC, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eCU : Edge SC SU [1, 2] [3, 1, 1] := by
  intro q
  simp only [phi, F, SC, SU, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eUC : Edge SU SC [1, 1, 1, 2] [1, 1, 1] := by
  intro q
  simp only [phi, F, SC, SU, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem eUU : Edge SU SU [1, 1, 1, 2] [1, 2, 1, 1] := by
  intro q
  simp only [phi, F, SU, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

def HopAB (x y : ℕ) : Prop := RunsWord [1, 2] x y ∨ RunsWord [1, 1, 1, 2] x y

/-- An infinite itinerary cut into blocks `12` and `1112`, in any order. -/
def WalkAB (m : ℕ) : Prop := ∃ X : ℕ → ℕ, X 0 = m ∧ ∀ i, HopAB (X i) (X (i + 1))

open Classical in
/-- The state before the block `x → y`. -/
noncomputable def lab (x y : ℕ) : State := if RunsWord [1, 1, 1, 2] x y then SU else SC

open Classical in
/-- The companion value before the block `x → y`. -/
noncomputable def val (x y : ℕ) : ℕ :=
  if RunsWord [1, 1, 1, 2] x y then (23 * x - 25) / 32 else (23 * x - 53) / 24

theorem endA (h : RunsWord [1, 2] x y) : 8 * y = 9 * x + 5 := by
  obtain ⟨-, hx, t, ht, -, h1, u, hu, e, hy⟩ := h
  norm_num at ht hu
  omega

theorem endB (h : RunsWord [1, 1, 1, 2] x y) : 32 * y = 81 * x + 65 := by
  obtain ⟨-, hx, t, ht, -, h1, u, hu, -, h2, v, hv, -, h3, r, hr, e, hy⟩ := h
  norm_num at ht hu hv hr
  omega

theorem start1 {u : List ℕ} (h : RunsWord (1 :: u) x y) : x % 4 = 3 := by
  obtain ⟨-, hx, t, ht, r⟩ := h
  have := r.start
  norm_num at ht
  omega

theorem startAB (h : HopAB x y) : x % 4 = 3 := by
  rcases h with h | h
  · exact start1 h
  · exact start1 h

theorem after (h : HopAB x y) : y % 9 = 4 := by
  rcases h with h | h
  · have := endA h
    omega
  · have := endB h
    omega

theorem excl (h : RunsWord [1, 2] x y) (k : RunsWord [1, 1, 1, 2] x z) : False := by
  obtain ⟨-, -, t, ht, -, -, u, hu, rfl, hu'⟩ := h
  obtain ⟨-, -, t', ht', -, -, v, hv, -, hv', -⟩ := k
  norm_num at ht hu ht' hv
  omega

theorem resA (h : RunsWord [1, 2] x y) (n : y % 4 = 3) : x % 32 = 27 := by
  have := endA h
  omega

theorem resB (h : RunsWord [1, 1, 1, 2] x y) (n : y % 4 = 3) : x % 128 = 111 := by
  have := endB h
  omega

theorem labA (h : RunsWord [1, 2] x y) : lab x y = SC ∧ val x y = (23 * x - 53) / 24 := by
  have nb : ¬ RunsWord [1, 1, 1, 2] x y := fun k => excl h k
  exact ⟨by simp only [lab, nb, ↓reduceIte], by simp only [val, nb, ↓reduceIte]⟩

theorem labB (h : RunsWord [1, 1, 1, 2] x y) : lab x y = SU ∧ val x y = (23 * x - 25) / 32 :=
  ⟨by simp only [lab, h, ↓reduceIte], by simp only [val, h, ↓reduceIte]⟩

theorem small_lab (x y : ℕ) : Small 53 (lab x y) := by
  by_cases c : RunsWord [1, 1, 1, 2] x y
  · simp only [lab, c, ↓reduceIte]
    show 23 ≤ 53 ∧ 0 ≤ 53 ∧ 25 ≤ 53 ∧ 32 ≤ 53
    omega
  · simp only [lab, c, ↓reduceIte]
    show 23 ≤ 53 ∧ 0 ≤ 53 ∧ 53 ≤ 53 ∧ 24 ≤ 53
    omega

/-- The companion at a cut `x` of a `B` block followed by any block. -/
theorem cutB (h : RunsWord [1, 1, 1, 2] x y) (k : HopAB y z) :
    Rel SU x ((23 * x - 25) / 32) ∧ (23 * x - 25) / 32 % 2 = 1 ∧ 4 < (23 * x - 25) / 32 := by
  have r := resB h (startAB k)
  refine ⟨?_, ?_, ?_⟩
  · show 32 * ((23 * x - 25) / 32) + 25 = 23 * x + 0
    omega
  · omega
  · omega

/-- The companion at a noninitial cut `x` of an `A` block followed by any block. -/
theorem cutA (p : HopAB w x) (h : RunsWord [1, 2] x y) (k : HopAB y z) :
    Rel SC x ((23 * x - 53) / 24) ∧ (23 * x - 53) / 24 % 2 = 1 ∧ 4 < (23 * x - 53) / 24 := by
  have r := resA h (startAB k)
  have r9 := after p
  refine ⟨?_, ?_, ?_⟩
  · show 24 * ((23 * x - 53) / 24) + 53 = 23 * x + 0
    omega
  · omega
  · omega

theorem cut (p : HopAB w x) (h : HopAB x y) (k : HopAB y z) :
    Rel (lab x y) x (val x y) ∧ val x y % 2 = 1 ∧ 4 < val x y := by
  rcases h with h | h
  · obtain ⟨e1, e2⟩ := labA h
    rw [e1, e2]
    exact cutA p h k
  · obtain ⟨e1, e2⟩ := labB h
    rw [e1, e2]
    exact cutB h k

theorem pair (h : HopAB x y) (k : HopAB y z) : Pair (lab x y) (lab y z) x y := by
  rcases h with h | h <;> rcases k with k | k
  · rw [(labA h).1, (labA k).1]
    exact ⟨_, [2, 1], by simp, by simp, h, good_of_list _ (by decide), check_iff.mpr eCC⟩
  · rw [(labA h).1, (labB k).1]
    exact ⟨_, [3, 1, 1], by simp, by simp, h, good_of_list _ (by decide), check_iff.mpr eCU⟩
  · rw [(labB h).1, (labA k).1]
    exact ⟨_, [1, 1, 1], by simp, by simp, h, good_of_list _ (by decide), check_iff.mpr eUC⟩
  · rw [(labB h).1, (labB k).1]
    exact ⟨_, [1, 2, 1, 1], by simp, by simp, h, good_of_list _ (by decide),
      check_iff.mpr eUU⟩

theorem moves (h : HopAB x y) : OddBlockDescent.Reaches x y := by
  rcases h with h | h
  · exact (h.moves (by simp)).reaches
  · exact (h.moves (by simp)).reaches

/-- The smaller start: `U(m)`, `U(A(m))` or `(23m - 45)/32`. -/
theorem entry (h0 : HopAB x y) (h1 : HopAB y w) (h2 : HopAB w v) :
    ∃ z, 0 < z ∧ z < x ∧ OddBlockDescent.Reaches z (val y w) := by
  have cy := cut h0 h1 h2
  rcases h0 with h0 | h0
  · rcases h1 with h1 | h1
    · -- `AA`: one odd step from `(23x - 45)/32` to `C(y)`
      have e8 := endA h0
      have ry := resA h1 (startAB h2)
      have v1 := (labA h1).2
      rw [v1] at cy ⊢
      obtain ⟨-, o, -⟩ := cy
      refine ⟨(23 * x - 45) / 32, by omega, by omega, ?_⟩
      have r : RunsWord [1] ((23 * x - 45) / 32) ((23 * y - 53) / 24) :=
        ⟨by norm_num, by omega, (23 * y - 53) / 24, by rw [pow_one]; omega, rfl, o⟩
      exact (r.moves (by simp)).reaches
    · -- `AB`: the companion `U(y)` itself
      have e8 := endA h0
      have v1 := (labB h1).2
      rw [v1] at cy ⊢
      obtain ⟨-, -, big⟩ := cy
      exact ⟨(23 * y - 25) / 32, by omega, by omega, ⟨0, rfl⟩⟩
  · -- `B` first: the companion `U(x)` at the first cut
    obtain ⟨r0, o0, b0⟩ := cutB h0 h1
    have p := pair (Or.inr h0) h1
    rw [(labB h0).1] at p
    exact ⟨(23 * x - 25) / 32, by omega, by omega, reach_next r0 p cy.1 cy.2.1⟩

theorem descentAB (g : WalkAB m) : Descent m :=
  next_descent (Hop := HopAB) (L := lab) (f := val) (K := 53)
    (fun _ _ h => moves h) (fun x y _ => small_lab x y)
    (fun _ _ _ _ a b c => cut a b c) (fun _ _ _ a b => pair a b)
    (fun _ _ _ _ a b c => entry a b c) g

theorem must_exit_divergentAB (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z)
    (bad : ¬ OddBlockDescent.HasBound m) : ¬ WalkAB m :=
  fun g => bad (exit_divergent (descentAB g) below)

theorem must_exit_cycleAB
    (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z → OddBlockDescent.Reaches z 1)
    (b : OddBlockDescent.HasBound m) : ¬ WalkAB m :=
  fun g => exit_cycle (descentAB g) below b

#print axioms next_descent
#print axioms reach_next
#print axioms cut
#print axioms pair
#print axioms entry
#print axioms descentAB
#print axioms must_exit_divergentAB
#print axioms must_exit_cycleAB

end CollatzConjecture.OddNextLabel
