import Mathlib
import Collatz.Community.Ledger.WordValueDecode

/-!
Pair-equation equivalence for the word value
(lean-bd863a5f276b stage 3, thinking-h gap45 pair
n-0eda269972).

Complement identity: if x (a positions) and c (g positions)
partition [0, l), a + g = l, both strictly monotone, then
  wordValue a x = 3^a - 2^l
    + sum_{j<g} 3^(a+j-c j) * 2^(c j)   (in Q, zpow exponent).
Pair form (g = 45 for Q/D, g = 43 for P/C, l >= 45):
  wordValue (l-45) q - wordValue (l-43) p
    = 3^(l-45) * (LHS - RHS + 1)
  LHS = sum_{j<45} 3^(j-d j) 2^(d j)
      = sum_j 3^(j-1) (2/3)^(d j)   (j 1-indexed in the note)
  RHS = 9 + 9 * sum_{i<43} 3^(i-c i) 2^(c i).
No scan/exclusion is asserted here.
-/

namespace Collatz.Community.Ledger.WordValuePair

open Collatz.Community.Ledger.WordValueDecode

def complementSum (a g : Nat) (c : Nat → Nat) : ℚ :=
  ∑ j ∈ Finset.range g,
    (3 : ℚ) ^ ((a : ℤ) + (j : ℤ) - (c j : ℤ)) * 2 ^ (c j)

/-- Shift down by 1 on the first n values; elsewhere f j + j,
so strict monotonicity is preserved with no hypothesis
beyond the first n values being positive. -/
def guardedShift (n : Nat) (f : Nat → Nat) (j : Nat) : Nat :=
  if j < n then f j - 1 else f j + j

theorem guardedShift_of_lt {n : Nat} {f : Nat → Nat} {j : Nat}
    (hj : j < n) : guardedShift n f j = f j - 1 := if_pos hj

theorem strictMono_guardedShift (n : Nat) (f : Nat → Nat)
    (hf : StrictMono f) (hpos : ∀ j : Nat, j < n → 1 ≤ f j) :
    StrictMono (guardedShift n f) := by
  intro i j hij
  have hlt : f i < f j := hf hij
  unfold guardedShift
  split_ifs with hi hj hj'
  · have := hpos i hi; omega
  · omega
  · omega
  · omega

theorem wordValue_congr (a : Nat) (x y : Nat → Nat)
    (h : ∀ j : Nat, j < a → x j = y j) :
    wordValue a x = wordValue a y := by
  unfold wordValue
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem complementSum_congr (a g : Nat) (c d : Nat → Nat)
    (h : ∀ j : Nat, j < g → c j = d j) :
    complementSum a g c = complementSum a g d := by
  unfold complementSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem complementSum_shift (a g : Nat) (c : Nat → Nat)
    (hpos : ∀ j : Nat, j < g → 1 ≤ c j) :
    complementSum (a + 1) g c
      = 2 * complementSum a g (fun j => c j - 1) := by
  unfold complementSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjg : j < g := Finset.mem_range.mp hj
  obtain ⟨k, hk⟩ : ∃ k, c j = k + 1 :=
    ⟨c j - 1, by have := hpos j hjg; omega⟩
  have hexp : ((a + 1 : Nat) : ℤ) + (j : ℤ) - (c j : ℤ)
      = (a : ℤ) + (j : ℤ) - ((c j - 1 : Nat) : ℤ) := by
    rw [hk]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  show (3 : ℚ) ^ (((a + 1 : Nat) : ℤ) + (j : ℤ) - (c j : ℤ))
        * 2 ^ (c j)
      = 2 * ((3 : ℚ) ^ ((a : ℤ) + (j : ℤ) - ((c j - 1 : Nat) : ℤ))
        * 2 ^ (c j - 1))
  rw [hexp, hk]
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  ring

theorem complementSum_head (a g : Nat) (c : Nat → Nat)
    (hc0 : c 0 = 0) (hpos : ∀ j : Nat, 1 ≤ c (j + 1)) :
    complementSum a (g + 1) c
      = (3 : ℚ) ^ a + 2 * complementSum a g (fun j => c (j + 1) - 1) := by
  unfold complementSum
  rw [Finset.sum_range_succ']
  have hhead : (3 : ℚ) ^ ((a : ℤ) + ((0 : Nat) : ℤ) - (c 0 : ℤ))
      * 2 ^ (c 0) = (3 : ℚ) ^ a := by
    rw [hc0]
    simp
  rw [hhead, Finset.mul_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨k, hk⟩ : ∃ k, c (j + 1) = k + 1 :=
    ⟨c (j + 1) - 1, by have := hpos j; omega⟩
  have hexp : (a : ℤ) + ((j + 1 : Nat) : ℤ) - (c (j + 1) : ℤ)
      = (a : ℤ) + (j : ℤ) - ((c (j + 1) - 1 : Nat) : ℤ) := by
    rw [hk]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  rw [hexp]
  show (3 : ℚ) ^ ((a : ℤ) + (j : ℤ) - ((c (j + 1) - 1 : Nat) : ℤ))
        * 2 ^ (c (j + 1))
      = 2 * ((3 : ℚ) ^ ((a : ℤ) + (j : ℤ)
          - ((c (j + 1) - 1 : Nat) : ℤ)) * 2 ^ (c (j + 1) - 1))
  rw [hk]
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  ring

theorem complement_identity : ∀ (l a g : Nat) (x c : Nat → Nat),
    StrictMono x → StrictMono c → a + g = l →
    (∀ j : Nat, j < a → x j < l) →
    (∀ j : Nat, j < g → c j < l) →
    (∀ i : Nat, i < a → ∀ j : Nat, j < g → x i ≠ c j) →
    (∀ t : Nat, t < l →
      (∃ i : Nat, i < a ∧ x i = t) ∨ (∃ j : Nat, j < g ∧ c j = t)) →
    (wordValue a x : ℚ)
      = (3 : ℚ) ^ a - 2 ^ l + complementSum a g c := by
  intro l
  induction l with
  | zero =>
      intro a g x c _ _ hag _ _ _ _
      have ha : a = 0 := by omega
      have hg : g = 0 := by omega
      subst ha; subst hg
      simp [wordValue, complementSum]
  | succ l ih =>
      intro a g x c hx hc hag hxlt hclt hdisj hcover
      rcases hcover 0 (Nat.zero_lt_succ l) with ⟨i, hi, hxi⟩ | ⟨j, hj, hcj⟩
      · have hi0 : i = 0 := by
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · rfl
          · have h : x 0 < x i := hx hipos
            omega
        subst hi0
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        have hcpos : ∀ j : Nat, j < g → 1 ≤ c j := by
          intro j hj
          have hne := hdisj 0 (Nat.zero_lt_succ a') j hj
          rw [hxi] at hne
          omega
        have hxpos_succ : ∀ j : Nat, 1 ≤ x (j + 1) := by
          intro j
          have h : x 0 < x (j + 1) := hx (Nat.zero_lt_succ j)
          omega
        have hih := ih a' g (fun j => x (j + 1) - 1)
          (guardedShift g c)
          (strictMono_shift_succ x hx hxpos_succ)
          (strictMono_guardedShift g c hc hcpos)
          (by omega)
          (by
            intro j hj
            have h1 := hxlt (j + 1) (by omega)
            have h2 := hxpos_succ j
            show x (j + 1) - 1 < l
            omega)
          (by
            intro j hj
            rw [guardedShift_of_lt hj]
            have h1 := hclt j hj
            have h2 := hcpos j hj
            omega)
          (by
            intro i hi j hj hEq
            rw [guardedShift_of_lt hj] at hEq
            have h2 := hcpos j hj
            have h3 : x (i + 1) = c j := by
              have := hxpos_succ i; omega
            exact hdisj (i + 1) (by omega) j hj h3)
          (by
            intro t ht
            rcases hcover (t + 1) (by omega) with
              ⟨i, hi, hxi'⟩ | ⟨j, hj, hcj'⟩
            · rcases Nat.eq_zero_or_pos i with rfl | hipos
              · rw [hxi] at hxi'; omega
              · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 :=
                  ⟨i - 1, by omega⟩
                exact Or.inl ⟨i', by omega, by show x (i' + 1) - 1 = t; omega⟩
            · exact Or.inr ⟨j, hj, by
                rw [guardedShift_of_lt hj]; omega⟩)
        have hcomp : complementSum a' g (guardedShift g c)
            = complementSum a' g (fun j => c j - 1) :=
          complementSum_congr a' g _ _
            (fun j hj => guardedShift_of_lt hj)
        rw [hcomp] at hih
        have hhead := wordValue_head a' x hxi hxpos_succ
        have hshift := complementSum_shift a' g c hcpos
        have hcast : (wordValue (a' + 1) x : ℚ)
            = (3 : ℚ) ^ a' + 2 * (wordValue a'
                (fun j => x (j + 1) - 1) : ℚ) := by
          rw [hhead]
          push_cast
          ring
        rw [hcast, hih, hshift, pow_succ, pow_succ]
        ring
      · have hj0 : j = 0 := by
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · rfl
          · have h : c 0 < c j := hc hjpos
            omega
        subst hj0
        obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
        have hxpos : ∀ i : Nat, i < a → 1 ≤ x i := by
          intro i hi
          have hne := hdisj i hi 0 (Nat.zero_lt_succ g')
          rw [hcj] at hne
          omega
        have hcpos_succ : ∀ j : Nat, 1 ≤ c (j + 1) := by
          intro j
          have h : c 0 < c (j + 1) := hc (Nat.zero_lt_succ j)
          omega
        have hih := ih a g' (guardedShift a x)
          (fun j => c (j + 1) - 1)
          (strictMono_guardedShift a x hx hxpos)
          (strictMono_shift_succ c hc hcpos_succ)
          (by omega)
          (by
            intro i hi
            rw [guardedShift_of_lt hi]
            have h1 := hxlt i hi
            have h2 := hxpos i hi
            omega)
          (by
            intro j hj
            have h1 := hclt (j + 1) (by omega)
            have h2 := hcpos_succ j
            show c (j + 1) - 1 < l
            omega)
          (by
            intro i hi j hj hEq
            rw [guardedShift_of_lt hi] at hEq
            have h2 := hxpos i hi
            have h3 : x i = c (j + 1) := by
              have := hcpos_succ j; omega
            exact hdisj i hi (j + 1) (by omega) h3)
          (by
            intro t ht
            rcases hcover (t + 1) (by omega) with
              ⟨i, hi, hxi'⟩ | ⟨j, hj, hcj'⟩
            · exact Or.inl ⟨i, hi, by
                rw [guardedShift_of_lt hi]; omega⟩
            · rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · rw [hcj] at hcj'; omega
              · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 :=
                  ⟨j - 1, by omega⟩
                exact Or.inr ⟨j', by omega, by show c (j' + 1) - 1 = t; omega⟩)
        have hword : wordValue a (guardedShift a x)
            = wordValue a (fun j => x j - 1) :=
          wordValue_congr a _ _
            (fun j hj => guardedShift_of_lt hj)
        rw [hword] at hih
        have hshift := wordValue_shift a x hxpos
        have hcomp := complementSum_head a g' c hcj hcpos_succ
        have hcast : (wordValue a x : ℚ)
            = 2 * (wordValue a (fun j => x j - 1) : ℚ) := by
          rw [hshift]
          push_cast
          ring
        rw [hcast, hih, hcomp, pow_succ]
        ring

/-- Pair-equation identity, gap 45 versus gap 43. -/
theorem pair_identity (l : Nat) (hl : 45 ≤ l)
    (p q c d : Nat → Nat)
    (hp : StrictMono p) (hq : StrictMono q)
    (hc : StrictMono c) (hd : StrictMono d)
    (hplt : ∀ j : Nat, j < l - 43 → p j < l)
    (hqlt : ∀ j : Nat, j < l - 45 → q j < l)
    (hclt : ∀ j : Nat, j < 43 → c j < l)
    (hdlt : ∀ j : Nat, j < 45 → d j < l)
    (hpdisj : ∀ i : Nat, i < l - 43 → ∀ j : Nat, j < 43 → p i ≠ c j)
    (hqdisj : ∀ i : Nat, i < l - 45 → ∀ j : Nat, j < 45 → q i ≠ d j)
    (hpcover : ∀ t : Nat, t < l →
      (∃ i : Nat, i < l - 43 ∧ p i = t) ∨
      (∃ j : Nat, j < 43 ∧ c j = t))
    (hqcover : ∀ t : Nat, t < l →
      (∃ i : Nat, i < l - 45 ∧ q i = t) ∨
      (∃ j : Nat, j < 45 ∧ d j = t)) :
    (wordValue (l - 45) q : ℚ) - (wordValue (l - 43) p : ℚ)
      = (3 : ℚ) ^ (l - 45) *
        ((∑ j ∈ Finset.range 45,
            (3 : ℚ) ^ ((j : ℤ) - (d j : ℤ)) * 2 ^ (d j))
          - (9 + 9 * ∑ i ∈ Finset.range 43,
            (3 : ℚ) ^ ((i : ℤ) - (c i : ℤ)) * 2 ^ (c i))
          + 1) := by
  have hq_id := complement_identity l (l - 45) 45 q d hq hd
    (by omega) hqlt hdlt hqdisj hqcover
  have hp_id := complement_identity l (l - 43) 43 p c hp hc
    (by omega) hplt hclt hpdisj hpcover
  have hfact_q : complementSum (l - 45) 45 d
      = (3 : ℚ) ^ (l - 45) * ∑ j ∈ Finset.range 45,
          (3 : ℚ) ^ ((j : ℤ) - (d j : ℤ)) * 2 ^ (d j) := by
    unfold complementSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hexp : ((l - 45 : Nat) : ℤ) + (j : ℤ) - (d j : ℤ)
        = ((l - 45 : Nat) : ℤ) + ((j : ℤ) - (d j : ℤ)) := by ring
    rw [hexp, zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
    rw [zpow_natCast]
    ring
  have hfact_p : complementSum (l - 43) 43 c
      = (3 : ℚ) ^ (l - 45) * (9 * ∑ i ∈ Finset.range 43,
          (3 : ℚ) ^ ((i : ℤ) - (c i : ℤ)) * 2 ^ (c i)) := by
    unfold complementSum
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hexp : ((l - 43 : Nat) : ℤ) + (i : ℤ) - (c i : ℤ)
        = ((l - 45 : Nat) : ℤ) + (2 + ((i : ℤ) - (c i : ℤ))) := by
      have h1 : ((l - 43 : Nat) : ℤ) = (l : ℤ) - 43 := by
        rw [Nat.cast_sub (by omega : 43 ≤ l)]; norm_num
      have h2 : ((l - 45 : Nat) : ℤ) = (l : ℤ) - 45 := by
        rw [Nat.cast_sub hl]; norm_num
      rw [h1, h2]; ring
    rw [hexp, zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0),
      zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
    rw [zpow_natCast, show (3 : ℚ) ^ (2 : ℤ) = 9 by norm_num]
    ring
  have hpow : (3 : ℚ) ^ (l - 43) = (3 : ℚ) ^ (l - 45) * 9 := by
    have h : l - 43 = (l - 45) + 2 := by omega
    rw [h, pow_add]
    norm_num
  rw [hq_id, hp_id, hfact_q, hfact_p, hpow]
  ring

end Collatz.Community.Ledger.WordValuePair
