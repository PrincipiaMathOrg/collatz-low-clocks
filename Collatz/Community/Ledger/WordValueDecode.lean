import Mathlib
import Collatz.Community.Ledger.WordValueMinParity

/-!
Greedy decode recovery for the word value (lean-bd863a5f276b
stage 2, thinking-h gap45 pair n-0eda269972).

wordValue a x = sum_{j<a} 3^(a-1-j) * 2^(x j), x strictly
monotone.  decode fuel B a is the greedy recursion: odd B takes
the current position, B := (B - 3^(a-1))/2, a := a-1; even B
skips it, B := B/2.  Positions returned are offsets from the
current step.  Recovery: if every x j (j < a) is < fuel then
decode fuel (wordValue a x) a = [x 0, ..., x (a-1)].
Uniqueness of the position list for fixed a and bound follows.
The pair-equation equivalence is NOT in this stage.
-/

namespace Collatz.Community.Ledger.WordValueDecode

open Collatz.Community.Ledger.WordValueMinParity

def wordValue (a : Nat) (x : Nat → Nat) : Nat :=
  ∑ j ∈ Finset.range a, 3 ^ (a - 1 - j) * 2 ^ (x j)

def decode : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, B, a =>
      if a = 0 then []
      else if Odd B then
        0 :: (decode fuel ((B - 3 ^ (a - 1)) / 2) (a - 1)).map (· + 1)
      else
        (decode fuel (B / 2) a).map (· + 1)

theorem wordValue_head (a : Nat) (x : Nat → Nat) (hx0 : x 0 = 0)
    (hpos : ∀ j : Nat, 1 ≤ x (j + 1)) :
    wordValue (a + 1) x
      = 3 ^ a + 2 * wordValue a (fun j => x (j + 1) - 1) := by
  unfold wordValue
  rw [Finset.sum_range_succ']
  have hhead : 3 ^ (a + 1 - 1 - 0) * 2 ^ (x 0) = 3 ^ a := by
    rw [hx0]; simp
  rw [hhead, Finset.mul_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hja : j < a := Finset.mem_range.mp hj
  obtain ⟨k, hk⟩ : ∃ k, x (j + 1) = k + 1 :=
    ⟨x (j + 1) - 1, by have := hpos j; omega⟩
  have hexp : a + 1 - 1 - (j + 1) = a - 1 - j := by omega
  rw [hexp]
  show 3 ^ (a - 1 - j) * 2 ^ (x (j + 1))
      = 2 * (3 ^ (a - 1 - j) * 2 ^ (x (j + 1) - 1))
  rw [hk]
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  ring

theorem wordValue_shift (a : Nat) (x : Nat → Nat)
    (hpos : ∀ j : Nat, j < a → 1 ≤ x j) :
    wordValue a x = 2 * wordValue a (fun j => x j - 1) := by
  unfold wordValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨k, hk⟩ : ∃ k, x j = k + 1 :=
    ⟨x j - 1, by have := hpos j (Finset.mem_range.mp hj); omega⟩
  show 3 ^ (a - 1 - j) * 2 ^ (x j)
      = 2 * (3 ^ (a - 1 - j) * 2 ^ (x j - 1))
  rw [hk]
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  ring

theorem strictMono_shift_succ (x : Nat → Nat) (hx : StrictMono x)
    (hpos : ∀ j : Nat, 1 ≤ x (j + 1)) :
    StrictMono (fun j => x (j + 1) - 1) := by
  intro i j hij
  have h := hx (show i + 1 < j + 1 by omega)
  have hi := hpos i
  have hj := hpos j
  simp only
  omega

theorem strictMono_shift (x : Nat → Nat) (hx : StrictMono x)
    (hpos : ∀ j : Nat, 1 ≤ x j) :
    StrictMono (fun j => x j - 1) := by
  intro i j hij
  have h := hx hij
  have hi := hpos i
  have hj := hpos j
  simp only
  omega

theorem decode_wordValue : ∀ (fuel a : Nat) (x : Nat → Nat),
    StrictMono x → (∀ j : Nat, j < a → x j < fuel) →
    decode fuel (wordValue a x) a = (List.range a).map x := by
  intro fuel
  induction fuel with
  | zero =>
      intro a x _ hbound
      cases a with
      | zero => simp [decode]
      | succ a =>
          have h := hbound 0 (Nat.zero_lt_succ a)
          omega
  | succ fuel ih =>
      intro a x hx hbound
      cases a with
      | zero => simp [decode]
      | succ a =>
          have hpos_succ : ∀ j : Nat, 1 ≤ x (j + 1) := by
            intro j
            have h : x 0 < x (j + 1) := hx (Nat.zero_lt_succ j)
            omega
          by_cases hx0 : x 0 = 0
          · have hodd : Odd (wordValue (a + 1) x) := by
              have h := (wordValue_odd_iff x hx (a := a + 1)
                (Nat.succ_pos a)).mpr hx0
              exact h
            have hstep : (wordValue (a + 1) x - 3 ^ (a + 1 - 1)) / 2
                = wordValue a (fun j => x (j + 1) - 1) := by
              rw [wordValue_head a x hx0 hpos_succ]
              have : a + 1 - 1 = a := rfl
              rw [this, Nat.add_sub_cancel_left]
              exact Nat.mul_div_cancel_left _ (by norm_num)
            have hih := ih a (fun j => x (j + 1) - 1)
              (strictMono_shift_succ x hx hpos_succ)
              (by
                intro j hj
                have h1 := hbound (j + 1) (by omega)
                have h2 := hpos_succ j
                show x (j + 1) - 1 < fuel
                omega)
            have hdec : decode (fuel + 1) (wordValue (a + 1) x) (a + 1)
                = 0 :: ((List.range a).map
                    (fun j => x (j + 1) - 1)).map (· + 1) := by
              show (if a + 1 = 0 then []
                else if Odd (wordValue (a + 1) x) then
                  0 :: (decode fuel
                    ((wordValue (a + 1) x - 3 ^ (a + 1 - 1)) / 2)
                    (a + 1 - 1)).map (· + 1)
                else _) = _
              rw [if_neg (Nat.succ_ne_zero a), if_pos hodd, hstep]
              have : a + 1 - 1 = a := rfl
              rw [this, hih]
            rw [hdec, List.range_succ_eq_map, List.map_cons, hx0]
            congr 1
            rw [List.map_map, List.map_map]
            apply List.map_congr_left
            intro j _
            simp only [Function.comp_apply]
            have := hpos_succ j
            show x (j + 1) - 1 + 1 = x j.succ
            rw [Nat.succ_eq_add_one]
            omega
          · have hx0pos : 1 ≤ x 0 := Nat.one_le_iff_ne_zero.mpr hx0
            have hpos : ∀ j : Nat, 1 ≤ x j := by
              intro j
              rcases Nat.eq_zero_or_pos j with rfl | hj
              · exact hx0pos
              · have h : x 0 < x j := hx hj
                omega
            have hnotodd : ¬ Odd (wordValue (a + 1) x) := by
              intro hodd
              have h := (wordValue_odd_iff x hx (a := a + 1)
                (Nat.succ_pos a)).mp hodd
              exact hx0 h
            have hstep : wordValue (a + 1) x / 2
                = wordValue (a + 1) (fun j => x j - 1) := by
              rw [wordValue_shift (a + 1) x (fun j _ => hpos j)]
              exact Nat.mul_div_cancel_left _ (by norm_num)
            have hih := ih (a + 1) (fun j => x j - 1)
              (strictMono_shift x hx hpos)
              (by
                intro j hj
                have h1 := hbound j hj
                have h2 := hpos j
                show x j - 1 < fuel
                omega)
            have hdec : decode (fuel + 1) (wordValue (a + 1) x) (a + 1)
                = ((List.range (a + 1)).map
                    (fun j => x j - 1)).map (· + 1) := by
              show (if a + 1 = 0 then []
                else if Odd (wordValue (a + 1) x) then _
                else (decode fuel (wordValue (a + 1) x / 2)
                  (a + 1)).map (· + 1)) = _
              rw [if_neg (Nat.succ_ne_zero a), if_neg hnotodd,
                hstep, hih]
            rw [hdec, List.map_map]
            apply List.map_congr_left
            intro j _
            simp only [Function.comp_apply]
            have := hpos j
            omega

theorem wordValue_inj (fuel a : Nat) (x y : Nat → Nat)
    (hx : StrictMono x) (hy : StrictMono y)
    (hxb : ∀ j : Nat, j < a → x j < fuel)
    (hyb : ∀ j : Nat, j < a → y j < fuel)
    (h : wordValue a x = wordValue a y) :
    (List.range a).map x = (List.range a).map y := by
  have h1 := decode_wordValue fuel a x hx hxb
  have h2 := decode_wordValue fuel a y hy hyb
  rw [h] at h1
  rw [← h1, h2]

end Collatz.Community.Ledger.WordValueDecode
