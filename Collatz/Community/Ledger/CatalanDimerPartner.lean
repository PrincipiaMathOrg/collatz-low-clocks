import Collatz.Ledger.ShortcutRepresentatives
import Collatz.Ledger.LastExit

/-!
# A second embedding of the two branches of Yolcu, Aaronson and Heule

For the ordinary Collatz map, both 8z + 1 and 11z + 1 realize the partial
map in Prop. 4.15 of "An Automated Approach to the Collatz Conjecture".
The second embedding yields a strict comparison at a minimum priced by
13 times its value on multiples of three and 12 times its value elsewhere.

The conclusion below concerns a least weighted example of each type.
Conjecture 4.14 about *every* nonconvergent trajectory remains separate.
Paper argument and the first-visit question: Principia n-615152fa22.
-/

namespace CollatzConjecture.CatalanDimerPartner

open Function

/-- A visit to either excluded odd residue, at an ordinary Collatz time. -/
def Hit (x : ℕ) : Prop :=
  ∃ i : ℕ, collatzStep^[i] x % 8 = 5 ∨ collatzStep^[i] x % 8 = 7

/-- The rank is slightly larger on starts with no odd predecessor. -/
def price (x : ℕ) : ℕ := if x % 3 = 0 then 13*x else 12*x

/-- Use K = id for eventual extra cycles, Not for escape, or a constant
true predicate for failure to reach 1 of either kind. -/
def Bad (K : Prop → Prop) (x : ℕ) : Prop :=
  0 < x ∧ ¬ ReachesOne x ∧ K (HasBoundedOrbit x)

def Least (K : Prop → Prop) (m : ℕ) : Prop :=
  Bad K m ∧ ∀ v : ℕ, Bad K v → price m ≤ price v

private theorem oddStep {x : ℕ} (hx : x%2 = 1) : collatzStep x = 3*x+1 := by
  simp [collatzStep, Nat.even_iff, hx]

private theorem evenStep {x : ℕ} (hx : x%2 = 0) : collatzStep x = x/2 := by
  simp [collatzStep, Nat.even_iff, hx]

private theorem twoSteps {x : ℕ} (hx : x%2 = 1) :
    collatzStep^[2] x = (3*x+1)/2 := by
  change collatzStep (collatzStep x) = _
  rw [oddStep hx, evenStep (by omega)]

private theorem threeSteps {x : ℕ} (hx : x%4 = 1) :
    collatzStep^[3] x = (3*x+1)/4 := by
  change collatzStep (collatzStep^[2] x) = _
  rw [twoSteps (by omega), evenStep (by omega)]
  omega

private theorem forwardAvoid {x y j : ℕ} (ha : ¬ Hit x) (h : collatzStep^[j] x = y) :
    ¬ Hit y := by
  rintro ⟨i, hi⟩
  exact ha ⟨i+j, by rwa [iterate_add_apply, h]⟩

private theorem bad_iff {K : Prop → Prop} {x y j : ℕ} (hx : 0 < x)
    (h : collatzStep^[j] x = y) : Bad K x ↔ Bad K y := by
  subst y
  have hp := iterate_collatzStep_pos hx j
  simp only [Bad, hx, hp, true_and, reachesOne_iff_iterate, hasBoundedOrbit_iterate_iff]

/-- Only the two branches of the partial map H can occur under avoidance. -/
theorem alternatives {z : ℕ} (ha : ¬ Hit (8*z+1)) : z%4 = 0 ∨ z%8 = 7 := by
  have h3 : collatzStep^[3] (8*z+1) = 6*z+1 := by
    rw [threeSteps (by omega)]
    omega
  have h : (6*z+1)%8 ≠ 5 ∧ (6*z+1)%8 ≠ 7 := by
    constructor
    · intro h
      exact ha ⟨3, Or.inl (by rwa [h3])⟩
    · intro h
      exact ha ⟨3, Or.inr (by rwa [h3])⟩
  have h5 : collatzStep^[5] (8*z+1) = 9*z+2 := by
    rw [show (5 : ℕ) = 2+3 from rfl, iterate_add_apply, h3, twoSteps (by omega)]
    omega
  have h' : (9*z+2)%8 ≠ 5 := by
    intro hbad
    exact ha ⟨5, Or.inl (by rwa [h5])⟩
  have hz : z = 8*(z/8) + z%8 := by omega
  have hb : z%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases hz8 : z%8 <;> omega

theorem both_A {z : ℕ} (h : z%4 = 0) :
    collatzStep^[3] (8*z+1) = 8*(3*z/4)+1 ∧
    collatzStep^[3] (11*z+1) = 11*(3*z/4)+1 := by
  constructor <;> rw [threeSteps (by omega)] <;> omega

theorem both_B {z : ℕ} (h : z%8 = 7) :
    collatzStep^[5] (8*z+1) = 8*((9*z+1)/8)+1 ∧
    collatzStep^[5] (11*z+1) = 11*((9*z+1)/8)+1 := by
  constructor
  · rw [show (5 : ℕ) = 2+3 from rfl, iterate_add_apply,
        threeSteps (by omega), twoSteps (by omega)]
    omega
  · rw [show (5 : ℕ) = 2+(2+1) from rfl, iterate_add_apply,
        iterate_add_apply collatzStep 2 1, iterate_one, evenStep (by omega),
        twoSteps (x := (11*z+1)/2) (by omega), twoSteps (by omega)]
    omega

private theorem nextPair {z : ℕ} (ha : ¬ Hit (8*z+1)) :
    ∃ p w : ℕ, 0 < p ∧ p ≤ 5 ∧ collatzStep^[p] (8*z+1) = 8*w+1 ∧
      collatzStep^[p] (11*z+1) = 11*w+1 := by
  rcases alternatives ha with h | h
  · exact ⟨3, _, by decide, by decide, both_A h⟩
  · exact ⟨5, _, by decide, by decide, both_B h⟩

/-- The two orbits stay synchronized at return times separated by at most five. -/
theorem synchronized (t z : ℕ) (ha : ¬ Hit (8*z+1)) :
    ∃ k w : ℕ, t ≤ k ∧ k ≤ t+4 ∧ collatzStep^[k] (8*z+1) = 8*w+1 ∧
      collatzStep^[k] (11*z+1) = 11*w+1 := by
  induction t using Nat.strong_induction_on generalizing z with
  | ind t ih =>
    by_cases ht : t = 0
    · subst t
      exact ⟨0, z, le_rfl, by decide, rfl, rfl⟩
    obtain ⟨p, w, hp, h5, hx, hy⟩ := nextPair ha
    by_cases hpt : t ≤ p
    · exact ⟨p, w, hpt, by omega, hx, hy⟩
    obtain ⟨k, v, hl, hu, h8, h11⟩ := ih (t-p) (by omega) w (forwardAvoid ha hx)
    refine ⟨k+p, v, by omega, by omega, ?_, ?_⟩
    · rwa [iterate_add_apply, hx]
    · rwa [iterate_add_apply, hy]

private theorem fourBack (x t k : ℕ) (h : t ≤ k) (h' : k ≤ t+4) :
    collatzStep^[t] x ≤ 16 * collatzStep^[k] x := by
  have step (i : ℕ) : collatzStep^[i] x ≤ 2 * collatzStep^[i+1] x := by
    rw [iterate_succ_apply']
    unfold collatzStep
    split_ifs with he
    · have := Nat.even_iff.mp he
      omega
    · omega
  have h0 := step t
  have h1 : collatzStep^[t+1] x ≤ 2 * collatzStep^[t+2] x := step (t+1)
  have h2 : collatzStep^[t+2] x ≤ 2 * collatzStep^[t+3] x := step (t+2)
  have h3 : collatzStep^[t+3] x ≤ 2 * collatzStep^[t+4] x := step (t+3)
  have hk : k=t ∨ k=t+1 ∨ k=t+2 ∨ k=t+3 ∨ k=t+4 := by omega
  rcases hk with h | h | h | h | h <;> subst k <;> omega

theorem bounded_iff {z : ℕ} (ha : ¬ Hit (8*z+1)) :
    HasBoundedOrbit (8*z+1) ↔ HasBoundedOrbit (11*z+1) := by
  constructor
  · rintro ⟨B, hb⟩
    refine ⟨32*B, fun t => ?_⟩
    obtain ⟨k, w, hl, hu, hx, hy⟩ := synchronized t z ha
    have he := fourBack (11*z+1) t k hl hu
    rw [hy] at he
    specialize hb k
    rw [hx] at hb
    omega
  · rintro ⟨B, hb⟩
    refine ⟨16*B, fun t => ?_⟩
    obtain ⟨k, w, hl, hu, hx, hy⟩ := synchronized t z ha
    have he := fourBack (8*z+1) t k hl hu
    rw [hx] at he
    specialize hb k
    rw [hy] at hb
    omega

/-- Every avoiding counterexample has a partner of the same orbit type. -/
theorem partner {z : ℕ} {K : Prop → Prop} (ha : ¬ Hit (8*z+1))
    (hx : Bad K (8*z+1)) : Bad K (11*z+1) := by
  refine ⟨by omega, ?_, by rw [← bounded_iff ha]; exact hx.2.2⟩
  rintro ⟨t, ht⟩
  obtain ⟨k, w, hl, _, h8, h11⟩ := synchronized t z ha
  have : 0 < w := by
    by_contra! hzero
    exact hx.2.1 ⟨k, by omega⟩
  have he : collatzStep^[k-t] 1 = 11*w+1 := by
    calc
      _ = collatzStep^[k-t] (collatzStep^[t] (11*z+1)) := congrArg _ ht.symm
      _ = _ := by rw [← iterate_add_apply, Nat.sub_add_cancel hl, h11]
  have := iterate_one_mem (k-t)
  omega


private theorem preAvoid {z : ℕ} (ha : ¬ Hit (6*z+1)) : ¬ Hit (8*z+1) := by
  have ha3 : collatzStep^[3] (8*z+1) = 6*z+1 := by
    rw [threeSteps (by omega)]
    omega
  rintro ⟨i, hi⟩
  by_cases h : 3 ≤ i
  · apply ha
    refine ⟨i-3, ?_⟩
    rw [← ha3, ← iterate_add_apply, Nat.sub_add_cancel h]
    exact hi
  · interval_cases i
    · change (8*z+1)%8 = 5 ∨ (8*z+1)%8 = 7 at hi
      omega
    · rw [iterate_one, oddStep (by omega)] at hi
      omega
    · rw [twoSteps (by omega)] at hi
      omega

private theorem beforeA {z : ℕ} (h : z%4 = 0) :
    collatzStep^[6] (8*z+1) = 9*z/2+1 := by
  have h3 : collatzStep^[3] (8*z+1) = 6*z+1 := by
    rw [threeSteps (by omega)]
    omega
  rw [show (6 : ℕ) = 3+3 from rfl, iterate_add_apply, h3, threeSteps (by omega)]
  omega

/-- The companion after taking the one available half. -/
private theorem halfPartner {z : ℕ} {K : Prop → Prop} (ho : z%2 = 1)
    (ha : ¬ Hit (8*z+1)) (hx : Bad K (8*z+1)) : Bad K ((11*z+1)/2) := by
  have h : collatzStep^[1] (11*z+1) = (11*z+1)/2 := evenStep (by omega)
  exact (bad_iff (by omega) h).mp (partner ha hx)

private theorem residueOne {K : Prop → Prop} {m : ℕ} (hl : Least K m)
    (ha : ¬ Hit m) (hm : m%8 = 3) (hr : m%3 = 1) : False := by
  let z := (m-1)/6
  have hz : m = 6*z+1 := by dsimp [z]; omega
  have ho : z%2 = 1 := by omega
  have he : collatzStep^[3] (8*z+1) = m := by
    rw [threeSteps (by omega)]
    omega
  have hb : Bad K (8*z+1) := (bad_iff (by omega) he).mpr hl.1
  have hv := halfPartner ho (preAvoid (by rw [← hz]; exact ha)) hb
  have hle := hl.2 _ hv
  unfold price at hle
  split_ifs at hle <;> omega

private theorem residueZero {K : Prop → Prop} {m : ℕ} (hl : Least K m)
    (ha : ¬ Hit m) (hm : m%8 = 3) (hr : m%3 = 0) : False := by
  have h2 : collatzStep^[2] m = (3*m+1)/2 := twoSteps (by omega)
  have hn : (3*m+1)/2%8 ≠ 5 := fun h => ha ⟨2, Or.inl (by rwa [h2])⟩
  let z := ((3*m+1)/2-1)/8
  have hz : (3*m+1)/2 = 8*z+1 := by dsimp [z]; omega
  have he : collatzStep^[2] m = 8*z+1 := h2.trans hz
  have hb : Bad K (8*z+1) := (bad_iff hl.1.1 he).mp hl.1
  have ha' := forwardAvoid ha he
  rcases alternatives ha' with h | h
  · have hv := (bad_iff hb.1 (beforeA h)).mp hb
    have hle := hl.2 _ hv
    unfold price at hle
    split_ifs at hle <;> omega
  · have hv := halfPartner (by omega) ha' hb
    have hle := hl.2 _ hv
    have hu : (11*z+1)/2%3 = 1 := by omega
    unfold price at hle
    split_ifs at hle <;> omega

private theorem residueTwo {K : Prop → Prop} {m : ℕ} (hl : Least K m)
    (ho : m%2 = 1) (hr : m%3 = 2) : False := by
  let v := (2*m-1)/3
  have hv : 0 < v := by dsimp [v]; omega
  have he : collatzStep^[2] v = m := by
    dsimp only [v]
    rw [twoSteps (by omega)]
    omega
  have hle := hl.2 v ((bad_iff hv he).mpr hl.1)
  unfold price at hle
  dsimp [v] at hle
  split_ifs at hle <;> omega

/-- The family eliminated by the second embedding, on a common well-founded rank. -/
theorem least_hit {K : Prop → Prop} {m : ℕ} (hl : Least K m) : Hit m := by
  have hpos := hl.1.1
  have hm : 1 < m := by
    by_contra! h
    exact hl.1.2.1 ⟨0, by change m = 1; omega⟩
  have ho : m%2 = 1 := by
    by_contra! h
    have he : collatzStep^[1] m = m/2 := evenStep (by omega)
    have hle := hl.2 _ ((bad_iff hpos he).mp hl.1)
    unfold price at hle
    split_ifs at hle <;> omega
  have h4 : m%4 ≠ 1 := by
    intro h
    have hle := hl.2 _ ((bad_iff hpos (threeSteps h)).mp hl.1)
    unfold price at hle
    split_ifs at hle <;> omega
  by_contra ha
  have hn : m%8 ≠ 7 := fun he => ha ⟨0, Or.inr he⟩
  have h8 : m%8 = 3 := by omega
  rcases (show m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 by omega) with h | h | h
  · exact residueZero hl ha h8 h
  · exact residueOne hl ha h8 h
  · exact residueTwo hl ho h


/-- The remaining family has a *first* such visit, including time zero. -/
def Remaining (K : Prop → Prop) : Prop :=
  ∃ m t : ℕ, Least K m ∧
    (collatzStep^[t] m % 8 = 5 ∨ collatzStep^[t] m % 8 = 7) ∧
    ∀ j < t, collatzStep^[j] m % 8 ≠ 5 ∧ collatzStep^[j] m % 8 ≠ 7

theorem remaining_iff (K : Prop → Prop) : Remaining K ↔ ∃ x, Bad K x := by
  classical
  constructor
  · rintro ⟨m, _, hm, _⟩
    exact ⟨m, hm.1⟩
  · rintro ⟨x, hx⟩
    have h : ∃ r, ∃ v, Bad K v ∧ price v = r := ⟨price x, x, hx, rfl⟩
    obtain ⟨m, hbad, hprice⟩ := Nat.find_spec h
    have hl : Least K m := by
      refine ⟨hbad, fun v hv => ?_⟩
      rw [hprice]
      exact Nat.find_min' h ⟨v, hv, rfl⟩
    have hit := least_hit hl
    unfold Hit at hit
    refine ⟨m, Nat.find hit, hl, Nat.find_spec hit, ?_⟩
    intro j hj
    exact not_or.mp (Nat.find_min hit hj)

theorem noDivergentOrbit_iff : NoDivergentOrbit ↔ ¬ Remaining (fun b => ¬ b) := by
  rw [remaining_iff]
  constructor
  · rintro h ⟨x, hp, _, hu⟩
    exact hu (h x hp)
  · intro h x hx
    change HasBoundedOrbit x
    by_contra hu
    refine h ⟨x, hx, ?_, hu⟩
    rintro ⟨t, ht⟩
    apply hu
    rw [← hasBoundedOrbit_iterate_iff x t, ht]
    exact ⟨4, fun i => by have := iterate_one_mem i; omega⟩

theorem noNontrivialCycle_iff : NoNontrivialCycle ↔ ¬ Remaining (fun b => b) := by
  rw [remaining_iff]
  constructor
  · rintro hc ⟨x, hp, hn, B, hb⟩
    obtain ⟨i, p, hpos, hrep⟩ := exists_periodic_of_bounded hb
    have h := hc _ p (iterate_collatzStep_pos hp i) hpos hrep
    apply hn
    rw [← reachesOne_iff_iterate i x]
    rcases h with h | h | h <;> rw [h]
    · exact ⟨0, rfl⟩
    · exact ⟨1, collatzStep_two⟩
    · exact ⟨2, by decide⟩
  · intro h x p hx hp hper
    have hb : HasBoundedOrbit x :=
      orbit_bounded_of_repeat (f := collatzStep) (a := x) hp hper.symm
    have hc : ReachesOne x := by
      by_contra hn
      exact h ⟨x, hx, hn, hb⟩
    obtain ⟨t, ht⟩ := hc
    have hpt : IsPeriodicPt collatzStep p x := hper
    have hle : t ≤ p*t := Nat.le_mul_of_pos_left t hp
    have he : collatzStep^[p*t-t] 1 = x := by
      rw [← ht, ← iterate_add_apply, Nat.sub_add_cancel hle]
      exact (hpt.mul_const t).eq
    simpa only [he] using iterate_one_mem (p*t-t)

#print axioms alternatives
#print axioms both_A
#print axioms both_B
#print axioms synchronized
#print axioms bounded_iff
#print axioms partner
#print axioms remaining_iff
#print axioms noDivergentOrbit_iff
#print axioms noNontrivialCycle_iff
#print axioms least_hit

end CollatzConjecture.CatalanDimerPartner
