import Collatz.Community.Ledger.SparseTernaryDepthObstruction

/-! All-representative isolation of the upper arm for canonical ternary balls.

Generalizes `TernaryAffineIsolation.no_walk_at_one` (k = 1, end 2339) to every
canonical representative r: the upper arm 9B-1 of B = 10+144r ends, after four
uniform shortcut moves, at the odd-slope form with intercept N(r) = 152+2187r.
If N(r) lies in no shortcut orbit of an affordable gate c, of its arm 9c-1, or
of an affordable paid label, then no walk joins the two arms, at any depth.
Slope conditions on gates and labels are relaxed, as in `Edge`. -/
/-  Credits: the isolation criterion and the finite checker / `evader_2001` were drafted by
parallel Claude Code (Opus 5.5) sessions of @michaelcole (think-c2470ce94318, findings
n-61f48084f6); assembled and checked for part lean-597277649d94. -/
namespace CollatzConjecture.TernaryIsolationAllReps

open TernaryAffineIsolation

/-- Forms whose uniform forward run ends at odd slope with intercept N. -/
inductive MarkN (N : Nat) : Form → Prop
| stop (f : Form) : f.1 = N → f.2 % 2 = 1 → MarkN N f
| forward (f : Form) : f.2 % 2 = 0 → MarkN N (advance f) → MarkN N f

theorem markN_advance {N : Nat} {f : Form} (he : f.2 % 2 = 0) :
    MarkN N f ↔ MarkN N (advance f) := by
  constructor
  · intro h
    cases h with
    | stop _ _ ho => omega
    | forward _ _ h => exact h
  · exact MarkN.forward f he

/-- The shortcut orbit of y avoids N. -/
def OrbitAvoids (y N : Nat) : Prop := ∀ m, shortcut^[m] y ≠ N

theorem markN_hits {N : Nat} {f : Form} (h : MarkN N f) : ∃ m, shortcut^[m] f.1 = N := by
  induction h with
  | stop f h _ => exact ⟨0, h⟩
  | forward f _ _ ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m+1, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hm

theorem not_markN_of_avoids {N : Nat} {f : Form} (h : OrbitAvoids f.1 N) : ¬ MarkN N f := by
  intro hm
  obtain ⟨m, hm⟩ := markN_hits hm
  exact h m hm

/-- Every affordable gate, gate arm and paid label at base price b₀ avoids N. -/
def Isolated (N b₀ : Nat) : Prop :=
  (∀ c, c % 144 = 10 → c < b₀ → OrbitAvoids c N ∧ OrbitAvoids (9*c-1) N) ∧
  (∀ x, 0 < x → 196609*x ≤ b₀ → OrbitAvoids x N)

def markedN (N : Nat) : Option Form → Prop
| none => False
| some f => MarkN N f

theorem edge_preservesN {N b₀ : Nat} (hI : Isolated N b₀) {u v : Option Form}
    (h : Edge b₀ u v) : markedN N u ↔ markedN N v := by
  cases h with
  | move f he => exact markN_advance he
  | gate c hmod hlt =>
    obtain ⟨h1, h2⟩ := hI.1 c.1 hmod hlt
    exact ⟨fun h => False.elim (not_markN_of_avoids h1 h),
      fun h => False.elim (not_markN_of_avoids (f := (9*c.1-1, 9*c.2)) h2 h)⟩
  | label x hp hcost =>
    have h1 := hI.2 x.1 hp hcost
    exact ⟨fun h => not_markN_of_avoids h1 h, fun h => False.elim h⟩

theorem walk_preservesN {N b₀ : Nat} (hI : Isolated N b₀) {u v : Option Form}
    (h : Walk b₀ u v) : markedN N u ↔ markedN N v := by
  induction h with
  | refl => rfl
  | cons h _ ih =>
    rcases h with h|h
    · exact (edge_preservesN hI h).trans ih
    · exact (edge_preservesN hI h).symm.trans ih

theorem advance_even {a b : Nat} (ha : a % 2 = 0) : advance (a,b) = (a/2, b/2) := by
  simp [advance, shortcut, ha]

theorem advance_odd {a b : Nat} (ha : a % 2 = 1) : advance (a,b) = ((3*a+1)/2, 3*(b/2)) := by
  simp [advance, shortcut, ha]

/-- The upper arm 89+1296r with odd stride q ends at 152+2187r with slope 2187q. -/
theorem upper_mark (r q : Nat) (hq : q % 2 = 1) :
    MarkN (152+2187*r) (89+1296*r, 1296*q) := by
  have e0 : advance (89+1296*r, 1296*q) = (134+1944*r, 1944*q) := by
    rw [advance_odd (by omega)]; ext <;> simp <;> omega
  have e1 : advance (134+1944*r, 1944*q) = (67+972*r, 972*q) := by
    rw [advance_even (by omega)]; ext <;> simp <;> omega
  have e2 : advance (67+972*r, 972*q) = (101+1458*r, 1458*q) := by
    rw [advance_odd (by omega)]; ext <;> simp <;> omega
  have e3 : advance (101+1458*r, 1458*q) = (152+2187*r, 2187*q) := by
    rw [advance_odd (by omega)]; ext <;> simp <;> omega
  apply MarkN.forward _ (by dsimp; omega)
  rw [e0]
  apply MarkN.forward _ (by dsimp; omega)
  rw [e1]
  apply MarkN.forward _ (by dsimp; omega)
  rw [e2]
  apply MarkN.forward _ (by dsimp; omega)
  rw [e3]
  exact MarkN.stop _ rfl (by dsimp; omega)

/-- The lower arm 10+144r ends at 2+27r with odd slope, so it is unmarked. -/
theorem lower_unmarked (r q : Nat) (hq : q % 2 = 1) :
    ¬ MarkN (152+2187*r) (10+144*r, 144*q) := by
  have e0 : advance (10+144*r, 144*q) = (5+72*r, 72*q) := by
    rw [advance_even (by omega)]; ext <;> simp <;> omega
  have e1 : advance (5+72*r, 72*q) = (8+108*r, 108*q) := by
    rw [advance_odd (by omega)]; ext <;> simp <;> omega
  have e2 : advance (8+108*r, 108*q) = (4+54*r, 54*q) := by
    rw [advance_even (by omega)]; ext <;> simp <;> omega
  have e3 : advance (4+54*r, 54*q) = (2+27*r, 27*q) := by
    rw [advance_even (by omega)]; ext <;> simp <;> omega
  rw [markN_advance (by dsimp; omega), e0, markN_advance (by dsimp; omega), e1,
    markN_advance (by dsimp; omega), e2, markN_advance (by dsimp; omega), e3]
  intro h
  cases h with
  | stop _ h1 _ => dsimp at h1; omega
  | forward _ h2 _ => dsimp at h2; omega

/-- Isolation at the representative r kills every walk on the odd-stride ball. -/
theorem no_walk_of_isolated (r q : Nat) (hq : q % 2 = 1)
    (hI : Isolated (152+2187*r) (10+144*r)) :
    ¬ Walk (10+144*r) (some (10+144*r, 144*q)) (some (89+1296*r, 1296*q)) := by
  intro h
  exact lower_unmarked r q hq ((walk_preservesN hI h).mpr (upper_mark r q hq))

theorem odd_pow_three (d : Nat) : 3^d % 2 = 1 := by
  induction d with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Canonical ball of depth d around k: isolation at its representative suffices. -/
theorem no_hasWalk_of_isolated (d k : Nat)
    (hI : Isolated (152+2187*(k % 3^d)) (10+144*(k % 3^d))) : ¬ hasWalk d k := by
  unfold hasWalk
  exact no_walk_of_isolated _ _ (odd_pow_three d) hI

/-- All-depth evasion from isolation at every ternary truncation of k. -/
theorem all_depth_of_isolated (k : Nat)
    (hI : ∀ d, Isolated (152+2187*(k % 3^d)) (10+144*(k % 3^d))) :
    ∀ d, ¬ hasWalk d k := fun d => no_hasWalk_of_isolated d k (hI d)


/-! ### A sound finite checker for `Isolated` -/

def avoidsFuel : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f+1, y, N => if y = N then false else if y = 1 then true else avoidsFuel f (shortcut y) N

theorem orbit_one (m : Nat) : shortcut^[m] 1 = 1 ∨ shortcut^[m] 1 = 2 := by
  induction m with
  | zero => left; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h <;> rw [h]
    · right; rfl
    · left; rfl

theorem avoids_sound : ∀ f y N, avoidsFuel f y N = true → N ≠ 1 → N ≠ 2 → OrbitAvoids y N
  | 0, y, N, h, _, _ => by simp [avoidsFuel] at h
  | f+1, y, N, h, h1, h2 => by
    unfold avoidsFuel at h
    by_cases hy : y = N
    · simp [hy] at h
    · by_cases hy1 : y = 1
      · subst hy1
        intro m hm
        rcases orbit_one m with e|e <;> rw [e] at hm <;> omega
      · simp only [hy, hy1, ite_false] at h
        have ih := avoids_sound f _ N h h1 h2
        intro m hm
        cases m with
        | zero => exact hy hm
        | succ m =>
          rw [Function.iterate_succ_apply] at hm
          exact ih m hm

def isoCheck (fuel r : Nat) : Bool :=
  (List.range r).all (fun j => avoidsFuel fuel (10+144*j) (152+2187*r) &&
      avoidsFuel fuel (89+1296*j) (152+2187*r)) &&
  (List.range ((10+144*r)/196609+1)).all (fun x => x == 0 || avoidsFuel fuel x (152+2187*r))

theorem isolated_of_check (fuel r : Nat) (h : isoCheck fuel r = true) :
    Isolated (152+2187*r) (10+144*r) := by
  have hN1 : 152+2187*r ≠ 1 := by omega
  have hN2 : 152+2187*r ≠ 2 := by omega
  unfold isoCheck at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨hg, hl⟩ := h
  constructor
  · intro c hc hlt
    have hj : (c-10)/144 ∈ List.range r := List.mem_range.2 (by omega)
    have hcj : c = 10+144*((c-10)/144) := by omega
    have e : 9*c-1 = 89+1296*((c-10)/144) := by omega
    have hh := hg _ hj
    rw [Bool.and_eq_true] at hh
    refine ⟨?_, ?_⟩
    · rw [hcj]; exact avoids_sound _ _ _ hh.1 hN1 hN2
    · rw [e]; exact avoids_sound _ _ _ hh.2 hN1 hN2
  · intro x hx hcost
    have hle : x ≤ (10+144*r)/196609 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
    have hxr : x ∈ List.range ((10+144*r)/196609+1) := List.mem_range.2 (by omega)
    have hh := hl x hxr
    rw [Bool.or_eq_true, beq_iff_eq] at hh
    rcases hh with h0|h0
    · omega
    · exact avoids_sound _ _ _ h0 hN1 hN2

#print axioms all_depth_of_isolated
#print axioms no_walk_of_isolated
#print axioms isolated_of_check
end CollatzConjecture.TernaryIsolationAllReps
