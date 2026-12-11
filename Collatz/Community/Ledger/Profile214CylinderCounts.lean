import Collatz.Community.Ledger.Profile214DensityLimits

/-!
# Exact cylinder counts behind the first-hit weight `(H/β)^2`

An affine node `a + b*h` (unit coefficient: `3 ∤ b`) is followed backwards through the ordinary
inverse moves `D : x ↦ 2x` and `I : x ↦ (2x-1)/3` (legal iff `x % 3 = 2`).  `I` is legal for exactly
one value of the ternary digit `h % 3`; it replaces the node by
`(2(a+b(h%3))-1)/3 + 2b*(h/3)` in the new variable `h/3`, so every slope allowance triples.
`hitsWithin fuel C a b h` says: within `fuel` reverse moves the node of `h` gets coefficient at most
the (rescaled) allowance `C`.  `cylinder_count`: among the `3^n` residues `h < 3^n` (`fuel ≤ n`) at
most `3^n * (C/b)^2` hit, for every depth and every ternary modulus.  No probabilistic assumption.
-/

namespace CollatzConjecture.Profile214CylinderCounts
open Finset

/-- The two reverse moves are genuine shortcut preimages. -/
theorem reverse_D (x : ℕ) : shortcutStep (2*x) = x := by
  rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega

theorem reverse_I {x : ℕ} (legal : x%3 = 2) : shortcutStep ((2*x-1)/3) = x := by
  rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega

/-- The conditioned inverse on an affine node, in the next ternary variable `h/3`. -/
theorem reverse_I_affine {a b h : ℕ} (legal : (a+b*h)%3 = 2) :
    (2*(a+b*h)-1)/3 = (2*(a+b*(h%3))-1)/3 + 2*b*(h/3) := by
  have split : b*h = b*(h%3) + 3*(b*(h/3)) := by
    calc b*h = b*(h%3 + 3*(h/3)) := by rw [Nat.mod_add_div]
      _ = b*(h%3) + 3*(b*(h/3)) := by ring
  have assoc : 2*b*(h/3) = 2*(b*(h/3)) := by ring
  rw [assoc]
  rw [split] at legal ⊢
  generalize b*(h%3) = y at legal ⊢
  generalize b*(h/3) = z at legal ⊢
  omega

/-- A node with coefficient at most the allowance is reached within `fuel` reverse moves. -/
def hitsWithin : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, C, _, b, _ => b ≤ C
  | fuel+1, C, a, b, h =>
      b ≤ C ∨ hitsWithin fuel C (2*a) (2*b) h ∨
      ((a+b*h)%3 = 2 ∧ hitsWithin fuel (3*C) ((2*(a+b*(h%3))-1)/3) (2*b) (h/3))

/-- Number of `h < 3^n` with a property: the exact count on the ternary cylinder of depth `n`. -/
noncomputable def cnt (n : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact ((range (3^n)).filter P).card

theorem cnt_le (n : ℕ) (P : ℕ → Prop) : cnt n P ≤ 3^n := by
  classical
  unfold cnt
  calc ((range (3^n)).filter P).card ≤ (range (3^n)).card := card_filter_le _ _
    _ = 3^n := card_range _

theorem cnt_mono {n : ℕ} {P Q : ℕ → Prop} (sub : ∀ h, P h → Q h) : cnt n P ≤ cnt n Q := by
  classical
  unfold cnt
  apply card_le_card
  intro h mem
  rw [mem_filter] at mem ⊢
  exact ⟨mem.1, sub h mem.2⟩

theorem cnt_or {n : ℕ} {P Q R : ℕ → Prop} (sub : ∀ h, P h → Q h ∨ R h) :
    cnt n P ≤ cnt n Q + cnt n R := by
  classical
  unfold cnt
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro h mem
  rw [mem_filter] at mem
  rw [mem_union, mem_filter, mem_filter]
  rcases sub h mem.2 with q | r
  · exact Or.inl ⟨mem.1, q⟩
  · exact Or.inr ⟨mem.1, r⟩

theorem cnt_false {n : ℕ} {P : ℕ → Prop} (none : ∀ h, ¬ P h) : cnt n P = 0 := by
  classical
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro h _ hit
  exact none h hit

/-- Number of residues `h < 3^n` that hit. -/
noncomputable def count (n fuel C a b : ℕ) : ℕ := cnt n (hitsWithin fuel C a b)

theorem count_le_all (n fuel C a b : ℕ) : count n fuel C a b ≤ 3^n := by
  unfold count
  exact cnt_le _ _

theorem digit_unique {a b h h' : ℕ} (unit : ¬ 3 ∣ b) (one : (a+b*h)%3 = 2)
    (two : (a+b*h')%3 = 2) : h%3 = h'%3 := by
  have coprime : Nat.gcd 3 b = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr unit
  have same : a+b*h ≡ a+b*h' [MOD 3] := by
    unfold Nat.ModEq
    rw [one, two]
  exact Nat.ModEq.cancel_left_of_coprime coprime (Nat.ModEq.add_left_cancel' a same)

theorem small_slope {n fuel C a b : ℕ} (small : b ≤ C) :
    count n fuel C a b * b^2 ≤ 3^n * C^2 :=
  Nat.mul_le_mul (count_le_all n fuel C a b) (Nat.pow_le_pow_left small 2)

/-- **Exact cylinder count of first hits.** -/
theorem cylinder_count (fuel : ℕ) : ∀ (n C a b : ℕ), fuel ≤ n → ¬ 3 ∣ b →
    count n fuel C a b * b^2 ≤ 3^n * C^2 := by
  classical
  induction fuel with
  | zero =>
    intro n C a b _ _
    by_cases small : b ≤ C
    · exact small_slope small
    · have empty : count n 0 C a b = 0 := by
        unfold count
        exact cnt_false (fun h hit => small hit)
      rw [empty]
      simp
  | succ fuel ih =>
    intro n C a b deep unit
    by_cases small : b ≤ C
    · exact small_slope small
    · obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
      have unit2 : ¬ 3 ∣ 2*b := by omega
      -- the two successor events
      let S1 := (range (3^(m+1))).filter (fun h => hitsWithin fuel C (2*a) (2*b) h)
      let S2 := (range (3^(m+1))).filter (fun h => (a+b*h)%3 = 2 ∧
        hitsWithin fuel (3*C) ((2*(a+b*(h%3))-1)/3) (2*b) (h/3))
      have cover : count (m+1) (fuel+1) C a b ≤ S1.card + S2.card := by
        unfold count cnt
        refine le_trans (card_le_card ?_) (card_union_le S1 S2)
        intro h mem
        rw [mem_filter] at mem
        rw [mem_union]
        rcases mem.2 with hit | hit | hit
        · exact absurd hit small
        · exact Or.inl (mem_filter.mpr ⟨mem.1, hit⟩)
        · exact Or.inr (mem_filter.mpr ⟨mem.1, hit⟩)
      have first : S1.card * (2*b)^2 ≤ 3^(m+1) * C^2 := by
        have := ih (m+1) C (2*a) (2*b) (by omega) unit2
        unfold count cnt at this
        exact this
      have second : ∃ d, S2.card ≤ count m fuel (3*C) ((2*(a+b*d)-1)/3) (2*b) := by
        by_cases none : S2 = ∅
        · exact ⟨0, by rw [none]; simp⟩
        · obtain ⟨h0, mem0⟩ := nonempty_iff_ne_empty.mpr none
          have legal0 : (a+b*h0)%3 = 2 := (mem_filter.mp mem0).2.1
          refine ⟨h0%3, ?_⟩
          unfold count cnt
          refine card_le_card_of_injOn (fun h => h/3) ?_ ?_
          · intro h mem
            have mem' : h ∈ S2 := mem
            have facts := mem_filter.mp mem'
            have digit : h%3 = h0%3 := digit_unique unit facts.2.1 legal0
            have inside : h/3 < 3^m := by
              apply Nat.div_lt_of_lt_mul
              have := mem_range.mp facts.1
              rwa [pow_succ'] at this
            have goal : h/3 ∈ (range (3^m)).filter
                (fun h => hitsWithin fuel (3*C) ((2*(a+b*(h0%3))-1)/3) (2*b) h) := by
              rw [mem_filter, mem_range]
              refine ⟨inside, ?_⟩
              rw [← digit]
              exact facts.2.2
            exact goal
          · intro x memx y memy same
            have memx' : x ∈ S2 := memx
            have memy' : y ∈ S2 := memy
            have dx : x%3 = h0%3 := digit_unique unit (mem_filter.mp memx').2.1 legal0
            have dy : y%3 = h0%3 := digit_unique unit (mem_filter.mp memy').2.1 legal0
            have same' : x/3 = y/3 := same
            omega
      obtain ⟨d, second⟩ := second
      have third := ih m (3*C) ((2*(a+b*d)-1)/3) (2*b) (by omega) unit2
      have e1 : 4*(S1.card * b^2) ≤ 3*(3^m * C^2) := by
        calc 4*(S1.card * b^2) = S1.card * (2*b)^2 := by ring
          _ ≤ 3^(m+1) * C^2 := first
          _ = 3*(3^m * C^2) := by ring
      have e2 : 4*(S2.card * b^2) ≤ 9*(3^m * C^2) := by
        calc 4*(S2.card * b^2) = S2.card * (2*b)^2 := by ring
          _ ≤ count m fuel (3*C) ((2*(a+b*d)-1)/3) (2*b) * (2*b)^2 :=
              Nat.mul_le_mul_right _ second
          _ ≤ 3^m * (3*C)^2 := third
          _ = 9*(3^m * C^2) := by ring
      have e3 : count (m+1) (fuel+1) C a b * b^2 ≤ S1.card * b^2 + S2.card * b^2 := by
        calc count (m+1) (fuel+1) C a b * b^2 ≤ (S1.card + S2.card) * b^2 :=
              Nat.mul_le_mul_right _ cover
          _ = S1.card * b^2 + S2.card * b^2 := by ring
      have e4 : 3^(m+1) * C^2 = 3*(3^m * C^2) := by ring
      rw [e4]
      omega

/-- The same count at any modulus `3^n` with `fuel ≤ n`, against the certificate's cap
`H = 663552`: at most the fraction `(H/b)^2` of the residues can ever reach a gate-size slope. -/
theorem cylinder_count_cap {n fuel a b : ℕ} (deep : fuel ≤ n) (unit : ¬ 3 ∣ b) :
    count n fuel Profile214IncidenceCertificate.cap a b * b^2
      ≤ 3^n * Profile214IncidenceCertificate.cap^2 :=
  cylinder_count fuel n _ a b deep unit

/-! ## The known ternary prefix and the certificate's integer bound

While `3^e ∣ b` with `e > 0` the residue of the node mod 3 is `a % 3` for every `h`, so the reverse
moves are deterministic: `D` always, `I` iff `a % 3 = 2`, giving `((2a-1)/3, 2b/3)` with one known
factor 3 used up.  `gate p a b h` is the physical gate test of the certificate at the node value
`x = a + b*h`: `16 ∣ b` and either the lower gate (`x ≡ 10 mod 144`, slope below `sourceSlope` or
equal with smaller intercept) or the upper gate (`x ≡ 89 mod 1296`, slope below `cap`).
`Ev p F e a b h`: within `F` reverse moves from the node with `e` known factors a gate is met, or the
prefix is used up and the unit-coefficient node gets slope at most `cap` (`hitsWithin`, which every
later gate needs).  `bnd` is the certificate's integer function `bound` verbatim (its inner loop is
private there); `sound` proves that it bounds the exact cylinder count of `Ev` for every depth `F`
and every ternary modulus `3^n` with `F + 4 ≤ n`.
-/

open Profile214IncidenceCertificate (unit cap sourceSlope ceil incidence)

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def gate (p a b h : ℕ) : Prop :=
  b%16 = 0 ∧
  (((a+b*h)%16 = 10 ∧ (b < sourceSlope ∨ b = sourceSlope ∧ a < p) ∧ (a+b*h)%9 = 1) ∨
   ((a+b*h)%16 = 9 ∧ (b < cap ∨ b = cap ∧ a < 9*p-1) ∧ (a+b*h)%81 = 8))

def Ev (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, 0, a, b, h => hitsWithin 0 cap a b h
  | fuel+1, 0, a, b, h => hitsWithin (fuel+1) cap a b h
  | 0, _+1, a, b, h => gate p a b h
  | fuel+1, e+1, a, b, h =>
      gate p a b h ∨ Ev p fuel (e+1) (2*a) (2*b) h ∨
      (a%3 = 2 ∧ Ev p fuel e ((2*a-1)/3) (2*b/3) h)

theorem Ev_unit (p F a b h : ℕ) : Ev p F 0 a b h = hitsWithin F cap a b h := by
  cases F <;> first | rfl | simp only [Ev]

theorem Ev_zero (p e a b h : ℕ) : Ev p 0 (e+1) a b h = gate p a b h := by
  first | rfl | simp only [Ev]

theorem Ev_succ (p F e a b h : ℕ) : Ev p (F+1) (e+1) a b h =
    (gate p a b h ∨ Ev p F (e+1) (2*a) (2*b) h ∨
      (a%3 = 2 ∧ Ev p F e ((2*a-1)/3) (2*b/3) h)) := by
  first | rfl | simp only [Ev]

theorem Ev_congr {p F F' e a a' b b' h : ℕ} (hF : F = F') (ha : a = a') (hb : b = b') :
    Ev p F e a b h → Ev p F' e a' b' h := by
  subst hF ha hb
  exact id

theorem gate_congr {p a a' b b' h : ℕ} (ha : a = a') (hb : b = b') :
    gate p a b h → gate p a' b' h := by
  subst ha hb
  exact id

theorem gate_small {p a b h : ℕ} (g : gate p a b h) : b ≤ cap := by
  have hs : sourceSlope = 73728 := rfl
  have hc : cap = 663552 := rfl
  rcases g with ⟨_, ⟨_, s, _⟩ | ⟨_, s, _⟩⟩ <;> omega

theorem gate_mod3 {p a b h : ℕ} (three : 3 ∣ b) (g : gate p a b h) : a%3 ≠ 0 := by
  obtain ⟨c, rfl⟩ := three
  have assoc : 3*c*h = 3*(c*h) := Nat.mul_assoc _ _ _
  rcases g with ⟨_, ⟨_, _, y⟩ | ⟨_, _, y⟩⟩
  · rw [assoc] at y
    omega
  · rw [assoc] at y
    omega

theorem gate_far {p a b h : ℕ} (g : gate p (4*a) (4*b) h) : False := by
  have assoc : 4*a+4*b*h = 4*(a+b*h) := by ring
  rcases g with ⟨_, ⟨x, _, _⟩ | ⟨x, _, _⟩⟩
  · rw [assoc] at x
    omega
  · rw [assoc] at x
    omega

/-- A node divisible by 3 on a known prefix never meets a gate. -/
theorem Ev_dead (p e : ℕ) : ∀ (F a b h : ℕ), a%3 = 0 → 3 ∣ b → ¬ Ev p F (e+1) a b h := by
  intro F
  induction F with
  | zero =>
    intro a b h dead three ev
    rw [Ev_zero] at ev
    exact gate_mod3 three ev dead
  | succ F ih =>
    intro a b h dead three ev
    rw [Ev_succ] at ev
    rcases ev with g | d | i
    · exact gate_mod3 three g dead
    · exact ih (2*a) (2*b) h (by omega) (Dvd.dvd.mul_left three 2) d
    · omega

theorem pot_arith {c c1 c2 b q M : ℕ} (hq : 2*b = 3*q) (cov : c ≤ c1 + c2)
    (first : c1*(2*b)^2 ≤ 3*M) (second : c2*q^2 ≤ M) : c*b^2 ≤ 3*M := by
  have e2 : c2*(2*b)^2 = 9*(c2*q^2) := by rw [hq]; ring
  have e1 : c1*(2*b)^2 = 4*(c1*b^2) := by ring
  have e2' : c2*(2*b)^2 = 4*(c2*b^2) := by ring
  have e3 : c*b^2 ≤ c1*b^2 + c2*b^2 := by
    calc c*b^2 ≤ (c1+c2)*b^2 := Nat.mul_le_mul_right _ cov
      _ = c1*b^2 + c2*b^2 := by ring
  omega

theorem big_slope {b k : ℕ} (big : cap*3^k < b*2^k) : cap < b := by
  by_contra small
  have le : b ≤ cap := by omega
  have := Nat.mul_le_mul le (Nat.pow_le_pow_left (show 2 ≤ 3 by norm_num) k)
  omega

/-- **Potential on the known prefix.** Once `b*(2/3)^e > cap` no gate is affordable before the
prefix is used up, and the exact count of later hits is at most `3^e*(cap/b)^2` of the cylinder:
the balance `1/4 + (1/3)(9/4) = 1` with the factor 3 paid by the known digit. -/
theorem known_potential (p : ℕ) : ∀ (e F n a b b' : ℕ), F ≤ n → b = 3^e*b' → ¬ 3 ∣ b' →
    cap*3^e < b*2^e → cnt n (Ev p F e a b) * b^2 ≤ 3^e*cap^2*3^n := by
  intro e
  induction e with
  | zero =>
    intro F n a b b' deep hb unit3 _
    rw [pow_zero, Nat.one_mul] at hb
    rw [← hb] at unit3
    have cc := cylinder_count_cap (n := n) (fuel := F) (a := a) (b := b) deep unit3
    have ee : Ev p F 0 a b = hitsWithin F cap a b := funext (fun h => Ev_unit p F a b h)
    rw [ee]
    calc cnt n (hitsWithin F cap a b) * b^2 = count n F cap a b * b^2 := by unfold count; rfl
      _ ≤ 3^n * cap^2 := cc
      _ = 3^0*cap^2*3^n := by ring
  | succ e ih =>
    intro F
    induction F with
    | zero =>
      intro n a b b' _ _ _ big
      have z : cnt n (Ev p 0 (e+1) a b) = 0 := cnt_false (fun h ev => by
        rw [Ev_zero] at ev
        have := gate_small ev
        have := big_slope big
        omega)
      rw [z, Nat.zero_mul]
      exact Nat.zero_le _
    | succ F ihF =>
      intro n a b b' deep hb unit3 big
      have cap_lt := big_slope big
      have cover : cnt n (Ev p (F+1) (e+1) a b) ≤
          cnt n (Ev p F (e+1) (2*a) (2*b)) + cnt n (Ev p F e ((2*a-1)/3) (2*b/3)) :=
        cnt_or (fun h ev => by
          rw [Ev_succ] at ev
          rcases ev with g | d | i
          · have := gate_small g
            omega
          · exact Or.inl d
          · exact Or.inr i.2)
      have unit6 : ¬ 3 ∣ 2*b' := by omega
      have hb1 : 2*b/3 = 3^e*(2*b') := by
        rw [hb]
        have : 2*(3^(e+1)*b') = 3*(3^e*(2*b')) := by ring
        rw [this]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      have hq : 2*b = 3*(2*b/3) := by
        rw [hb1, hb]
        ring
      have big2 : cap*3^(e+1) < 2*b*2^(e+1) := by
        refine Nat.lt_of_lt_of_le big ?_
        rw [Nat.mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by norm_num)
      have big1 : cap*3^e < 2*b/3*2^e := by
        rw [hb1]
        have l : cap*3^(e+1) = 3*(cap*3^e) := by ring
        have r : b*2^(e+1) = 3*(3^e*(2*b')*2^e) := by rw [hb]; ring
        rw [l, r] at big
        omega
      have first := ihF n (2*a) (2*b) (2*b') (by omega) (by rw [hb]; ring) unit6 big2
      have second := ih F n ((2*a-1)/3) (2*b/3) (2*b') (by omega) hb1 unit6 big1
      have split : 3^(e+1)*cap^2*3^n = 3*(3^e*cap^2*3^n) := by ring
      rw [split] at first ⊢
      exact pot_arith hq cover first second

theorem cnt_inj {n m : ℕ} {P : ℕ → Prop} (f : ℕ → ℕ) (maps : ∀ h, h < 3^n → P h → f h < m)
    (inj : ∀ x y, P x → P y → f x = f y → x = y) : cnt n P ≤ m := by
  classical
  unfold cnt
  have key : ((range (3^n)).filter P).card ≤ (range m).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro h mem
      have mem' : h ∈ (range (3^n)).filter P := mem
      have facts := mem_filter.mp mem'
      have goal : f h ∈ range m := mem_range.mpr (maps h (mem_range.mp facts.1) facts.2)
      exact goal
    · intro x memx y memy same
      have memx' : x ∈ (range (3^n)).filter P := memx
      have memy' : y ∈ (range (3^n)).filter P := memy
      exact inj x y (mem_filter.mp memx').2 (mem_filter.mp memy').2 same
  rw [card_range] at key
  exact key

/-- Residues: a congruence mod `3^k` on a node with `e ≤ k` known factors holds for exactly the
fraction `3^(e-k)` of the cylinder (when the known part is compatible), by injecting into `h/3^(k-e)`. -/
theorem residue_count {n k e a b' t : ℕ} (unit3 : ¬ 3 ∣ b') (deep : k - e ≤ n) :
    cnt n (fun h => (a+3^e*b'*h)%3^k = t) * 3^(k-e) ≤ 3^n := by
  rcases Nat.lt_or_ge k e with big | small
  · have z : k - e = 0 := by omega
    rw [z, pow_zero, Nat.mul_one]
    exact cnt_le _ _
  · have inj' : cnt n (fun h => (a+3^e*b'*h)%3^k = t) ≤ 3^(n-(k-e)) := by
      refine cnt_inj (fun h => h/3^(k-e)) ?_ ?_
      · intro h hlt _
        have inside : h/3^(k-e) < 3^(n-(k-e)) := by
          apply Nat.div_lt_of_lt_mul
          rw [← pow_add, Nat.add_sub_of_le deep]
          exact hlt
        exact inside
      · intro x y fx fy same
        have fx : (a+3^e*b'*x)%3^k = t := fx
        have fy : (a+3^e*b'*y)%3^k = t := fy
        have same' : x/3^(k-e) = y/3^(k-e) := same
        have cong : 3^e*b'*x ≡ 3^e*b'*y [MOD 3^k] := by
          apply Nat.ModEq.add_left_cancel' a
          unfold Nat.ModEq
          rw [fx, fy]
        have pk : 3^k = 3^e*3^(k-e) := by rw [← pow_add, Nat.add_sub_of_le small]
        have cong' : 3^e*(b'*x) ≡ 3^e*(b'*y) [MOD 3^e*3^(k-e)] := by
          rw [← pk, ← Nat.mul_assoc, ← Nat.mul_assoc]
          exact cong
        have c2 : b'*x ≡ b'*y [MOD 3^(k-e)] :=
          Nat.ModEq.mul_left_cancel' (pow_ne_zero e (by norm_num)) cong'
        have coprime : Nat.gcd (3^(k-e)) b' = 1 :=
          Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr unit3)
        have c3 : x ≡ y [MOD 3^(k-e)] := Nat.ModEq.cancel_left_of_coprime coprime c2
        have c4 : x % 3^(k-e) = y % 3^(k-e) := c3
        calc x = 3^(k-e)*(x/3^(k-e)) + x%3^(k-e) := (Nat.div_add_mod x _).symm
          _ = 3^(k-e)*(y/3^(k-e)) + y%3^(k-e) := by rw [same', c4]
          _ = y := Nat.div_add_mod y _
    calc cnt n (fun h => (a+3^e*b'*h)%3^k = t) * 3^(k-e)
        ≤ 3^(n-(k-e)) * 3^(k-e) := Nat.mul_le_mul_right _ inj'
      _ = 3^n := by rw [← pow_add, Nat.sub_add_cancel deep]

theorem residue_known {a b' e k t h : ℕ} (hx : (a+3^e*b'*h)%3^k = t) :
    a%3^(min k e) = t%3^(min k e) := by
  obtain ⟨q, hq⟩ : 3^(min k e) ∣ 3^e := pow_dvd_pow 3 (min_le_right k e)
  have h1 : (a+3^e*b'*h) % 3^(min k e) = a % 3^(min k e) := by
    have : 3^e*b'*h = 3^(min k e)*(q*b'*h) := by rw [hq]; ring
    rw [this, Nat.add_mul_mod_self_left]
  have h2 : (a+3^e*b'*h) % 3^(min k e) = t % 3^(min k e) := by
    rw [← hx, Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (min_le_left k e))]
  exact h1.symm.trans h2

theorem ceil_spec (m : ℕ) {d : ℕ} (pos : 0 < d) : m ≤ ceil m d * d := by
  unfold ceil
  have h1 := Nat.div_add_mod (m+d-1) d
  have h2 := Nat.mod_lt (m+d-1) pos
  rw [Nat.mul_comm]
  omega

/-- Passing from an exact count inequality to the certificate's rounded units. -/
theorem to_units {c D N n : ℕ} (pos : 0 < D) (le : c * D ≤ N * 3^n) :
    unit * c ≤ ceil (unit*N) D * 3^n := by
  have s := ceil_spec (unit*N) pos
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc unit*c*D = unit*(c*D) := by ring
    _ ≤ unit*(N*3^n) := Nat.mul_le_mul_left _ le
    _ = unit*N*3^n := by ring
    _ ≤ ceil (unit*N) D * D * 3^n := Nat.mul_le_mul_right _ s
    _ = ceil (unit*N) D * 3^n * D := by ring

theorem le_min_mul {x u v w : ℕ} (h1 : x ≤ u*w) (h2 : x ≤ v*w) : x ≤ min u v * w := by
  rcases Nat.le_total u v with le | le
  · rw [Nat.min_eq_left le]
    exact h1
  · rw [Nat.min_eq_right le]
    exact h2

/-- One gate site: its exact count against the certificate's `incidence` summand. -/
theorem site_count {n e a b b' k t r : ℕ} (S : Prop) [Decidable S] (hb : b = 3^e*b')
    (unit3 : ¬ 3 ∣ b') (deep : k ≤ n) :
    unit * cnt n (fun h => b%16 = 0 ∧ (a+b*h)%16 = r ∧ S ∧ (a+b*h)%3^k = t) ≤
      (if a%16 = r ∧ S ∧ a%3^(min k e) = t%3^(min k e) then ceil unit (3^(k-e)) else 0) * 3^n := by
  subst hb
  by_cases c : a%16 = r ∧ S ∧ a%3^(min k e) = t%3^(min k e)
  · rw [if_pos c]
    have r1 := residue_count (n := n) (k := k) (e := e) (a := a) (b' := b') (t := t) unit3
      (by omega)
    have m : cnt n (fun h => (3^e*b')%16 = 0 ∧ (a+3^e*b'*h)%16 = r ∧ S ∧ (a+3^e*b'*h)%3^k = t) ≤
        cnt n (fun h => (a+3^e*b'*h)%3^k = t) := cnt_mono (fun h hh => hh.2.2.2)
    have t1 := to_units (c := cnt n (fun h => (3^e*b')%16 = 0 ∧ (a+3^e*b'*h)%16 = r ∧ S ∧
      (a+3^e*b'*h)%3^k = t)) (D := 3^(k-e)) (N := 1) (n := n) (pow_pos (by norm_num) _)
      (by rw [Nat.one_mul]; exact le_trans (Nat.mul_le_mul_right _ m) r1)
    rw [Nat.mul_one] at t1
    exact t1
  · rw [if_neg c]
    have z : cnt n (fun h => (3^e*b')%16 = 0 ∧ (a+3^e*b'*h)%16 = r ∧ S ∧
        (a+3^e*b'*h)%3^k = t) = 0 := cnt_false (fun h hh => by
      apply c
      obtain ⟨c16, h16⟩ := Nat.dvd_of_mod_eq_zero hh.1
      have x16 := hh.2.1
      rw [h16, Nat.mul_assoc, Nat.add_mul_mod_self_left] at x16
      exact ⟨x16, hh.2.2.1, residue_known hh.2.2.2⟩)
    rw [z]
    simp

/-- Both gate sites of a node: exact count against `incidence`. -/
theorem gate_count {p n e a b b' : ℕ} (hb : b = 3^e*b') (unit3 : ¬ 3 ∣ b') (deep : 4 ≤ n) :
    unit * cnt n (gate p a b) ≤ incidence p a b e * 3^n := by
  have n9 : (3:ℕ)^2 = 9 := by norm_num
  have n81 : (3:ℕ)^4 = 81 := by norm_num
  have L := site_count (n := n) (e := e) (a := a) (b := b) (b' := b') (k := 2) (t := 1) (r := 10)
    (b < sourceSlope ∨ b = sourceSlope ∧ a < p) hb unit3 (by omega)
  have U := site_count (n := n) (e := e) (a := a) (b := b) (b' := b') (k := 4) (t := 8) (r := 9)
    (b < cap ∨ b = cap ∧ a < 9*p-1) hb unit3 deep
  by_cases h16 : b%16 ≠ 0
  · have z : cnt n (gate p a b) = 0 := cnt_false (fun h g => h16 g.1)
    rw [z]
    simp
  · have split : cnt n (gate p a b) ≤
        cnt n (fun h => b%16 = 0 ∧ (a+b*h)%16 = 10 ∧
          (b < sourceSlope ∨ b = sourceSlope ∧ a < p) ∧ (a+b*h)%3^2 = 1) +
        cnt n (fun h => b%16 = 0 ∧ (a+b*h)%16 = 9 ∧
          (b < cap ∨ b = cap ∧ a < 9*p-1) ∧ (a+b*h)%3^4 = 8) :=
      cnt_or (fun h g => by
        rcases g with ⟨g16, ⟨x, s, y⟩ | ⟨x, s, y⟩⟩
        · exact Or.inl ⟨g16, x, s, by rw [n9]; exact y⟩
        · exact Or.inr ⟨g16, x, s, by rw [n81]; exact y⟩)
    have s2 := Nat.mul_le_mul_left unit split
    rw [Nat.mul_add] at s2
    unfold incidence
    rw [if_neg h16, Nat.add_mul]
    exact le_trans s2 (Nat.add_le_add L U)

/-- The certificate's inner loop over even-run lengths (verbatim, with the `let`s inlined). -/
def loop (recurse : ℕ→ℕ→ℕ) (a b e denom : ℕ) : ℕ→ℕ→ℕ→ℕ
  | 0, _, _ => unit
  | fuel+1, r, mass =>
    if unit ≤ mass then unit else
    if b*2^(r+1)*2^(e-1) > cap*3^e ∧ 4*denom*(16*cap^2*3^(e+1)) < 15*(b*2^(r+1))^2 then
      min unit (mass+ceil (unit*(16*cap^2*3^(e+1))) (15*(b*2^(r+1))^2))
    else loop recurse a b e denom fuel (r+2) (mass+recurse ((a*2^(r+1)-1)/3) (b*2^(r+1)/3))

/-- The certificate's integer bound (verbatim copy of `Profile214IncidenceCertificate.bound`). -/
def bnd (parent : ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ
  | 0, _, b, _ => min unit (ceil (unit*cap^2) (b*b))
  | e+1, a, b, denom =>
    if a%3=0 then 0 else
    if b*2^(e+1)>cap*3^(e+1) ∧ denom*cap^2*3^(e+1)<b*b then
      ceil (unit*cap^2*3^(e+1)) (b*b)
    else
      loop (fun x y=>bnd parent e x y (8*denom)) a b (e+1) denom 80
        (if a%3=2 then 0 else 1)
        (incidence parent a b (e+1)+incidence parent (2*a) (2*b) (e+1))

theorem loop_zero (recurse : ℕ→ℕ→ℕ) (a b e denom r mass : ℕ) :
    loop recurse a b e denom 0 r mass = unit := by
  first | rfl | simp only [loop]

theorem loop_succ (recurse : ℕ→ℕ→ℕ) (a b e denom fuel r mass : ℕ) :
    loop recurse a b e denom (fuel+1) r mass =
    (if unit ≤ mass then unit else
    if b*2^(r+1)*2^(e-1) > cap*3^e ∧ 4*denom*(16*cap^2*3^(e+1)) < 15*(b*2^(r+1))^2 then
      min unit (mass+ceil (unit*(16*cap^2*3^(e+1))) (15*(b*2^(r+1))^2))
    else loop recurse a b e denom fuel (r+2)
      (mass+recurse ((a*2^(r+1)-1)/3) (b*2^(r+1)/3))) := by
  first | rfl | simp only [loop]

theorem bnd_zero (p a b d : ℕ) : bnd p 0 a b d = min unit (ceil (unit*cap^2) (b*b)) := by
  first | rfl | simp only [bnd]

theorem bnd_succ (p e a b denom : ℕ) : bnd p (e+1) a b denom =
    (if a%3=0 then 0 else
    if b*2^(e+1)>cap*3^(e+1) ∧ denom*cap^2*3^(e+1)<b*b then
      ceil (unit*cap^2*3^(e+1)) (b*b)
    else
      loop (fun x y=>bnd p e x y (8*denom)) a b (e+1) denom 80
        (if a%3=2 then 0 else 1)
        (incidence p a b (e+1)+incidence p (2*a) (2*b) (e+1))) := by
  first | rfl | simp only [bnd]

/-- The inverse after exactly `r` doublings, and the inverses after `r` or more doublings. -/
def firstInverse (p e F a b r h : ℕ) : Prop :=
  r < F ∧ Ev p (F-1-r) e ((a*2^(r+1)-1)/3) (b*2^(r+1)/3) h

def lateInverse (p e F a b r h : ℕ) : Prop :=
  ∃ j, r ≤ j ∧ j < F ∧ (a*2^j)%3 = 2 ∧ Ev p (F-1-j) e ((a*2^(j+1)-1)/3) (b*2^(j+1)/3) h

/-- Along an even run: a gate at some doubling, or the odd inverse after some doubling. -/
theorem even_run (p e h : ℕ) : ∀ (F a b : ℕ), Ev p F (e+1) a b h →
    ∃ j, gate p (a*2^j) (b*2^j) h ∨
      (j < F ∧ (a*2^j)%3 = 2 ∧ Ev p (F-1-j) e ((a*2^(j+1)-1)/3) (b*2^(j+1)/3) h) := by
  intro F
  induction F with
  | zero =>
    intro a b ev
    rw [Ev_zero] at ev
    exact ⟨0, Or.inl (gate_congr (by ring) (by ring) ev)⟩
  | succ F ih =>
    intro a b ev
    rw [Ev_succ] at ev
    rcases ev with g | d | i
    · exact ⟨0, Or.inl (gate_congr (by ring) (by ring) g)⟩
    · obtain ⟨j, hj⟩ := ih (2*a) (2*b) d
      refine ⟨j+1, ?_⟩
      rcases hj with g | ⟨lt, m3, c⟩
      · exact Or.inl (gate_congr (by ring) (by ring) g)
      · have ea : a*2^(j+1) = 2*a*2^j := by ring
        refine Or.inr ⟨by omega, by rw [ea]; exact m3, ?_⟩
        refine Ev_congr (by omega) ?_ ?_ c
        · have : 2*a*2^(j+1) = a*2^(j+1+1) := by ring
          rw [this]
        · have : 2*b*2^(j+1) = b*2^(j+1+1) := by ring
          rw [this]
    · refine ⟨0, Or.inr ⟨by omega, by rw [pow_zero, Nat.mul_one]; exact i.1, ?_⟩⟩
      refine Ev_congr (by omega) ?_ ?_ i.2
      · have : a*2^(0+1) = 2*a := by ring
        rw [this]
      · have : b*2^(0+1) = 2*b := by ring
        rw [this]

theorem late_split {p e F a b r h : ℕ} (m3 : (a*2^r)%3 = 2) (late : lateInverse p e F a b r h) :
    firstInverse p e F a b r h ∨ lateInverse p e F a b (r+2) h := by
  obtain ⟨j, rj, jF, mj, ev⟩ := late
  by_cases eq : j = r
  · rw [eq] at ev jF
    exact Or.inl ⟨jF, ev⟩
  · have ne : j ≠ r+1 := by
      intro e1
      rw [e1] at mj
      have : a*2^(r+1) = 2*(a*2^r) := by ring
      rw [this] at mj
      omega
    exact Or.inr ⟨j, by omega, jF, mj, ev⟩

theorem tail_arith {c child Y q M T2 : ℕ} (hY : Y = 3*q) (K : child*(Y/3)^2 ≤ M)
    (cov : c ≤ child + T2) (I : T2*(15*(4*Y)^2) ≤ 144*M) : c*(15*Y^2) ≤ 144*M := by
  have hq : Y/3 = q := by
    rw [hY]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hq] at K
  subst hY
  have e1 : child*(15*(3*q)^2) = 135*(child*q^2) := by ring
  have e2 : T2*(15*(4*(3*q))^2) = 16*(T2*(15*(3*q)^2)) := by ring
  have e3 : c*(15*(3*q)^2) ≤ child*(15*(3*q)^2) + T2*(15*(3*q)^2) := by
    calc c*(15*(3*q)^2) ≤ (child+T2)*(15*(3*q)^2) := Nat.mul_le_mul_right _ cov
      _ = child*(15*(3*q)^2) + T2*(15*(3*q)^2) := by ring
  rw [e2] at I
  omega

/-- **Parity-fixed geometric tail.** Successive admissible even-run lengths differ by two, so once
no gate is affordable the inverses after `r` or more doublings have exact count at most
`(16/15)*3^(e+2)*(cap/(b*2^(r+1)))^2` of the cylinder. -/
theorem tail_count (p e F n a b b' : ℕ) (deep : F ≤ n) (hb : b = 3^(e+1)*b')
    (unit3 : ¬ 3 ∣ b') : ∀ (k r : ℕ), F < r + 2*k → (a*2^r)%3 = 2 →
    cap*3^(e+1) < b*2^(r+1)*2^e →
    cnt n (lateInverse p e F a b r) * (15*(b*2^(r+1))^2) ≤ 16*cap^2*3^(e+1+1)*3^n := by
  intro k
  induction k with
  | zero =>
    intro r far _ _
    have z : cnt n (lateInverse p e F a b r) = 0 := cnt_false (fun h late => by
      obtain ⟨j, rj, jF, _⟩ := late
      omega)
    rw [z, Nat.zero_mul]
    exact Nat.zero_le _
  | succ k ih =>
    intro r far m3 big
    have cover : cnt n (lateInverse p e F a b r) ≤
        cnt n (Ev p (F-1-r) e ((a*2^(r+1)-1)/3) (b*2^(r+1)/3)) +
        cnt n (lateInverse p e F a b (r+2)) :=
      cnt_or (fun h late => by
        rcases late_split m3 late with f | l
        · exact Or.inl f.2
        · exact Or.inr l)
    have unit' : ¬ 3 ∣ b'*2^(r+1) := by
      intro d
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp d with d1 | d2
      · exact unit3 d1
      · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three d2
        omega
    have hY : b*2^(r+1) = 3*(3^e*(b'*2^(r+1))) := by rw [hb]; ring
    have hy : b*2^(r+1)/3 = 3^e*(b'*2^(r+1)) := by
      rw [hY]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    have big1 : cap*3^e < b*2^(r+1)/3*2^e := by
      rw [hy]
      have l : cap*3^(e+1) = 3*(cap*3^e) := by ring
      have rr : b*2^(r+1)*2^e = 3*(3^e*(b'*2^(r+1))*2^e) := by rw [hb]; ring
      rw [l, rr] at big
      omega
    have K := known_potential p e (F-1-r) n ((a*2^(r+1)-1)/3) (b*2^(r+1)/3) (b'*2^(r+1))
      (by omega) hy unit' big1
    have m3' : (a*2^(r+2))%3 = 2 := by
      have : a*2^(r+2) = 4*(a*2^r) := by ring
      rw [this]
      omega
    have big' : cap*3^(e+1) < b*2^(r+2+1)*2^e := by
      have : b*2^(r+2+1)*2^e = 4*(b*2^(r+1)*2^e) := by ring
      rw [this]
      omega
    have I := ih (r+2) (by omega) m3' big'
    have s1 : b*2^(r+2+1) = 4*(b*2^(r+1)) := by ring
    have s2 : 16*cap^2*3^(e+1+1)*3^n = 144*(3^e*cap^2*3^n) := by ring
    rw [s1, s2] at I
    rw [s2]
    exact tail_arith hY K cover I

/-- Soundness of the inner loop, for any child bound `recurse` that is sound one level down. -/
theorem loop_sound (p e F n a b b' denom : ℕ) (recurse : ℕ→ℕ→ℕ) (deep : F+4 ≤ n)
    (hb : b = 3^(e+1)*b') (unit3 : ¬ 3 ∣ b')
    (hrec : ∀ f x y y', f+4 ≤ n → y = 3^e*y' → ¬ 3 ∣ y' →
      unit * cnt n (Ev p f e x y) ≤ recurse x y * 3^n) :
    ∀ (fuel r mass : ℕ) (P A : ℕ → Prop), (a*2^r)%3 = 2 →
      (∀ h, P h → A h ∨ lateInverse p e F a b r h) → unit * cnt n A ≤ mass * 3^n →
      unit * cnt n P ≤ loop recurse a b (e+1) denom fuel r mass * 3^n := by
  have b'pos : 0 < b' := Nat.pos_of_ne_zero (fun z => unit3 (z ▸ dvd_zero 3))
  have bpos : 0 < b := by
    rw [hb]
    exact Nat.mul_pos (pow_pos (by norm_num) _) b'pos
  intro fuel
  induction fuel with
  | zero =>
    intro r mass P A _ _ _
    rw [loop_zero]
    exact Nat.mul_le_mul_left _ (cnt_le n P)
  | succ fuel ih =>
    intro r mass P A m3 cov hA
    have all : unit * cnt n P ≤ unit * 3^n := Nat.mul_le_mul_left _ (cnt_le n P)
    rw [loop_succ]
    by_cases full : unit ≤ mass
    · rw [if_pos full]
      exact all
    · rw [if_neg full]
      by_cases tail : b*2^(r+1)*2^(e+1-1) > cap*3^(e+1) ∧
          4*denom*(16*cap^2*3^(e+1+1)) < 15*(b*2^(r+1))^2
      · rw [if_pos tail]
        have t1 : cap*3^(e+1) < b*2^(r+1)*2^e := by
          have := tail.1
          rw [Nat.add_sub_cancel] at this
          exact this
        have tc := tail_count p e F n a b b' (by omega) hb unit3 (F+1) r (by omega) m3 t1
        have posD : 0 < 15*(b*2^(r+1))^2 :=
          Nat.mul_pos (by norm_num) (pow_pos (Nat.mul_pos bpos (pow_pos (by norm_num) _)) 2)
        have tu := to_units (c := cnt n (lateInverse p e F a b r)) (D := 15*(b*2^(r+1))^2)
          (N := 16*cap^2*3^(e+1+1)) (n := n) posD tc
        have s1 := Nat.mul_le_mul_left unit (cnt_or (n := n) cov)
        rw [Nat.mul_add] at s1
        have s2 := le_trans s1 (Nat.add_le_add hA tu)
        rw [← Nat.add_mul] at s2
        exact le_min_mul all s2
      · rw [if_neg tail]
        refine ih (r+2) _ P (fun h => A h ∨ firstInverse p e F a b r h) ?_ ?_ ?_
        · have : a*2^(r+2) = 4*(a*2^r) := by ring
          rw [this]
          omega
        · intro h ph
          rcases cov h ph with x | l
          · exact Or.inl (Or.inl x)
          · rcases late_split m3 l with c | l2
            · exact Or.inl (Or.inr c)
            · exact Or.inr l2
        · by_cases rF : r < F
          · have unit' : ¬ 3 ∣ b'*2^(r+1) := by
              intro d
              rcases (Nat.Prime.dvd_mul Nat.prime_three).mp d with d1 | d2
              · exact unit3 d1
              · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three d2
                omega
            have hy : b*2^(r+1)/3 = 3^e*(b'*2^(r+1)) := by
              have hY : b*2^(r+1) = 3*(3^e*(b'*2^(r+1))) := by rw [hb]; ring
              rw [hY]
              exact Nat.mul_div_cancel_left _ (by norm_num)
            have hr := hrec (F-1-r) ((a*2^(r+1)-1)/3) (b*2^(r+1)/3) (b'*2^(r+1)) (by omega)
              hy unit'
            have s1 := Nat.mul_le_mul_left unit (cnt_or (n := n)
              (P := fun h => A h ∨ firstInverse p e F a b r h) (Q := A)
              (R := Ev p (F-1-r) e ((a*2^(r+1)-1)/3) (b*2^(r+1)/3))
              (fun h hh => hh.elim Or.inl (fun c => Or.inr c.2)))
            rw [Nat.mul_add] at s1
            rw [Nat.add_mul]
            exact le_trans s1 (Nat.add_le_add hA hr)
          · have s1 := Nat.mul_le_mul_left unit (cnt_mono (n := n)
              (P := fun h => A h ∨ firstInverse p e F a b r h) (Q := A)
              (fun h hh => hh.elim id (fun c => absurd c.1 rF)))
            exact le_trans (le_trans s1 hA) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-- **Soundness of the certificate's bound on exact cylinder counts.** For a node `a + b*h` with
exactly `e` known factors of 3 in `b`, every search depth `F` and every ternary modulus `3^n` with
`F + 4 ≤ n`: the number of `h < 3^n` whose reverse search meets a gate, as a fraction of `3^n`, is
at most `bnd/10^9`. -/
theorem sound (p : ℕ) : ∀ (e F n a b b' denom : ℕ), F+4 ≤ n → b = 3^e*b' → ¬ 3 ∣ b' →
    unit * cnt n (Ev p F e a b) ≤ bnd p e a b denom * 3^n := by
  intro e
  induction e with
  | zero =>
    intro F n a b b' denom deep hb unit3
    rw [pow_zero, Nat.one_mul] at hb
    rw [← hb] at unit3
    have bpos : 0 < b := Nat.pos_of_ne_zero (fun z => unit3 (z ▸ dvd_zero 3))
    have cc := cylinder_count_cap (n := n) (fuel := F) (a := a) (b := b) (by omega) unit3
    have ee : Ev p F 0 a b = hitsWithin F cap a b := funext (fun h => Ev_unit p F a b h)
    rw [ee, bnd_zero]
    have c2 : cnt n (hitsWithin F cap a b) * (b*b) ≤ cap^2 * 3^n := by
      calc cnt n (hitsWithin F cap a b) * (b*b) = count n F cap a b * b^2 := by
            unfold count
            ring
        _ ≤ 3^n * cap^2 := cc
        _ = cap^2 * 3^n := Nat.mul_comm _ _
    have tu := to_units (Nat.mul_pos bpos bpos) c2
    exact le_min_mul (Nat.mul_le_mul_left _ (cnt_le _ _)) tu
  | succ e ih =>
    intro F n a b b' denom deep hb unit3
    have three : 3 ∣ b := ⟨3^e*b', by rw [hb]; ring⟩
    have b'pos : 0 < b' := Nat.pos_of_ne_zero (fun z => unit3 (z ▸ dvd_zero 3))
    have bpos : 0 < b := by
      rw [hb]
      exact Nat.mul_pos (pow_pos (by norm_num) _) b'pos
    rw [bnd_succ]
    by_cases dead : a%3 = 0
    · rw [if_pos dead]
      have z : cnt n (Ev p F (e+1) a b) = 0 :=
        cnt_false (fun h => Ev_dead p e F a b h dead three)
      rw [z]
      simp
    · rw [if_neg dead]
      by_cases big : b*2^(e+1)>cap*3^(e+1) ∧ denom*cap^2*3^(e+1)<b*b
      · rw [if_pos big]
        have K := known_potential p (e+1) F n a b b' (by omega) hb unit3 big.1
        have c2 : cnt n (Ev p F (e+1) a b) * (b*b) ≤ cap^2*3^(e+1) * 3^n := by
          calc cnt n (Ev p F (e+1) a b) * (b*b) = cnt n (Ev p F (e+1) a b) * b^2 := by ring
            _ ≤ 3^(e+1)*cap^2*3^n := K
            _ = cap^2*3^(e+1) * 3^n := by ring
        have tu := to_units (Nat.mul_pos bpos bpos) c2
        have ea : unit*cap^2*3^(e+1) = unit*(cap^2*3^(e+1)) := Nat.mul_assoc _ _ _
        rw [ea]
        exact tu
      · rw [if_neg big]
        have g0 := gate_count (p := p) (n := n) (e := e+1) (a := a) (b := b) (b' := b') hb unit3
          (by omega)
        have g1 := gate_count (p := p) (n := n) (e := e+1) (a := 2*a) (b := 2*b) (b' := 2*b')
          (by rw [hb]; ring) (by omega) (by omega)
        refine loop_sound p e F n a b b' denom (fun x y => bnd p e x y (8*denom)) deep hb unit3
          (fun f x y y' df hy uy => ih f n x y y' (8*denom) df hy uy) 80 _ _
          (Ev p F (e+1) a b) (fun h => gate p a b h ∨ gate p (2*a) (2*b) h) ?_ ?_ ?_
        · by_cases two : a%3 = 2
          · rw [if_pos two, pow_zero, Nat.mul_one]
            exact two
          · rw [if_neg two, pow_one]
            omega
        · intro h ev
          obtain ⟨j, hj⟩ := even_run p e h F a b ev
          rcases hj with g | ⟨jF, m3, c⟩
          · rcases j with _ | _ | j
            · exact Or.inl (Or.inl (gate_congr (by ring) (by ring) g))
            · exact Or.inl (Or.inr (gate_congr (by ring) (by ring) g))
            · exact (gate_far (gate_congr (a' := 4*(a*2^j)) (b' := 4*(b*2^j)) (by ring) (by ring)
                g)).elim
          · refine Or.inr ⟨j, ?_, jF, m3, c⟩
            by_cases two : a%3 = 2
            · rw [if_pos two]
              omega
            · rw [if_neg two]
              rcases j with _ | j
              · rw [pow_zero, Nat.mul_one] at m3
                exact absurd m3 two
              · omega
        · have s1 := Nat.mul_le_mul_left unit (cnt_or (n := n)
            (P := fun h => gate p a b h ∨ gate p (2*a) (2*b) h) (Q := gate p a b)
            (R := gate p (2*a) (2*b)) (fun h hh => hh))
          rw [Nat.mul_add] at s1
          rw [Nat.add_mul]
          exact le_trans s1 (Nat.add_le_add g0 g1)

/-- The copy evaluates to the certificate's number at seed 25. -/
theorem seed25_bnd : bnd 3610 11 8674 177147 10 = 716344760 := by
  decide +kernel

/-- **Seed 25, exact cylinder form.** For the upper normal form `8674 + 177147*h` (`177147 = 3^11`),
every reverse-search depth `F` and every ternary modulus `3^n` with `F + 4 ≤ n`, at most
`716344760/10^9` of the residues `h < 3^n` meet an affordable 214 gate. -/
theorem seed25_cylinder (F n : ℕ) (deep : F+4 ≤ n) :
    unit * cnt n (Ev 3610 F 11 8674 177147) ≤ 716344760 * 3^n := by
  have s := sound 3610 11 F n 8674 177147 1 10 deep (by norm_num) (by omega)
  rw [seed25_bnd] at s
  exact s

/-- Seed 25: strictly fewer than three quarters of every deep enough cylinder. -/
theorem seed25_cylinder_below_three_quarters (F n : ℕ) (deep : F+4 ≤ n) :
    4 * cnt n (Ev 3610 F 11 8674 177147) < 3 * 3^n := by
  have s := seed25_cylinder F n deep
  have hu : unit = 1000000000 := rfl
  have pos : 0 < 3^n := pow_pos (by norm_num) n
  rw [hu] at s
  omega

end CollatzConjecture.Profile214CylinderCounts
