import Collatz.Community.Ledger.RegistryPooledOutputArith
import Collatz.Community.Ledger.RegistryPooledBoxBridge

/-! The same integer ballot counts recur across rational boxes. A table
entry is checked at its own rational height. Every use also checks the
one-sided ordering between that height and the height of the query. -/
namespace CollatzConjecture.RegistryPooledLookup

open RegistryPooledFastPascal RegistryPooledOutputArith
open RegistryPooledPhysicalInput RegistryPooledPhysicalOutput RegistryPooledBoxBridge
open RegistryBallotWords RegistryEndpointCounts RegistryTransferNumerics
open RegistrySpliceFamilies RegistryWeightTable Finset
open private all_card from Collatz.Community.Ledger.RegistrySpliceFamilies

/-- An unreduced positive-denominator rational, compared by cross-products. -/
structure Ratio where
  num : ℕ
  den : ℕ

def Ratio.val (r : Ratio) : ℚ := (r.num:ℚ)/r.den
def Ratio.Valid (r : Ratio) : Prop := 0 < r.den
def Ratio.LE (s t : Ratio) : Prop := s.num*t.den ≤ t.num*s.den
def Ratio.LT (s t : Ratio) : Prop := s.num*t.den < t.num*s.den

instance (s : Ratio) : Decidable s.Valid := inferInstanceAs (Decidable (0 < s.den))
instance (s t : Ratio) : Decidable (s.LE t) := inferInstanceAs (Decidable (s.num*t.den ≤ t.num*s.den))
instance (s t : Ratio) : Decidable (s.LT t) := inferInstanceAs (Decidable (s.num*t.den < t.num*s.den))

def Ratio.mul (s t : Ratio) : Ratio := ⟨s.num*t.num,s.den*t.den⟩
def Ratio.div (s t : Ratio) : Ratio := ⟨s.num*t.den,s.den*t.num⟩

theorem Ratio.mul_valid {s t : Ratio} (hs : s.Valid) (ht : t.Valid) : (s.mul t).Valid :=
  Nat.mul_pos hs ht

theorem Ratio.mul_val (s t : Ratio) : (s.mul t).val=s.val*t.val := by
  unfold Ratio.val Ratio.mul
  push_cast
  rw [div_mul_div_comm]

theorem Ratio.div_val {s t : Ratio} (hs : s.Valid) (ht : t.Valid) (hn : t.num≠0) :
    (s.div t).val=s.val/t.val := by
  have hs' : (s.den:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hs)
  have ht' : (t.den:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt ht)
  have hn' : (t.num:ℚ)≠0 := by exact_mod_cast hn
  unfold Ratio.val Ratio.div
  push_cast
  field_simp

theorem Ratio.le_iff {s t : Ratio} (hs : s.Valid) (ht : t.Valid) : s.LE t ↔ s.val ≤ t.val := by
  have sPos : (0:ℚ) < s.den := by exact_mod_cast hs
  have tPos : (0:ℚ) < t.den := by exact_mod_cast ht
  unfold Ratio.LE Ratio.val
  rw [div_le_div_iff₀ sPos tPos]
  exact_mod_cast (Iff.rfl : s.num*t.den ≤ t.num*s.den ↔ s.num*t.den ≤ t.num*s.den)

theorem Ratio.lt_iff {s t : Ratio} (hs : s.Valid) (ht : t.Valid) : s.LT t ↔ s.val < t.val := by
  have sPos : (0:ℚ) < s.den := by exact_mod_cast hs
  have tPos : (0:ℚ) < t.den := by exact_mod_cast ht
  unfold Ratio.LT Ratio.val
  rw [div_lt_div_iff₀ sPos tPos]
  exact_mod_cast (Iff.rfl : s.num*t.den < t.num*s.den ↔ s.num*t.den < t.num*s.den)

structure UpperSample where
  num : ℕ
  den : ℕ
  counts : List ℕ
deriving Inhabited

structure LowerSample where
  num : ℕ
  den : ℕ
  count : ℕ
deriving Inhabited

def UpperSample.ratio (e : UpperSample) : Ratio := ⟨e.num,e.den⟩
def LowerSample.ratio (e : LowerSample) : Ratio := ⟨e.num,e.den⟩
def UpperSample.height (e : UpperSample) : ℚ := e.ratio.val
def LowerSample.height (e : LowerSample) : ℚ := e.ratio.val

def history (g : Gate) : ℕ → List ℕ × List ℕ
  | 0 => ([1],[1])
  | i+1 =>
    let p := history g i
    let next := step (g (i+1)) 0 0 p.1
    (next,next.sum::p.2)

theorem history_eq (g : Gate) (D : ℕ) :
    history g D = (row g D, ((List.range (D+1)).map fun i => (row g i).sum).reverse) := by
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [history,ih,List.range_succ (n:=D+1),List.map_append,List.reverse_append]
    rfl

def upperOK (D : ℕ) (s : UpperSample) : Bool :=
  decide s.ratio.Valid && decide ((history (natGate false s.height) D).2.reverse=s.counts)

def lowerOK (R : ℕ) (s : LowerSample) : Bool :=
  decide s.ratio.Valid && decide (lowTail s.height R 5=s.count)

private theorem count_mono {s t : ℚ} (h : s ≤ t) (R : ℕ) :
    count (weakGate s) R (fun _=>true) ≤ count (weakGate t) R (fun _=>true) := by
  classical
  rw [←card_selected,←card_selected]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨len,pass,last⟩ := mem_selected.mp hw
  refine mem_selected.mpr ⟨len,?_,last⟩
  intro i pos hi
  apply decide_eq_true
  exact (of_decide_eq_true (pass i pos hi)).trans (mul_le_mul_of_nonneg_right h (by unfold height; positivity))

private theorem count_unlimited (s : ℚ) (R : ℕ) :
    count (weakGate s) R (fun _=>true) ≤ 2^R := by
  classical
  rw [←card_selected,←all_card]
  exact Finset.card_le_card (fun w hw => mem_all.mpr (mem_selected.mp hw).1)

private theorem upper_at {D R n : ℕ} {s : UpperSample} (cert : upperOK D s=true)
    (key : s.counts[R]?=some n) : n=count (weakGate s.height) R (fun _=>true) := by
  have eq := of_decide_eq_true ((Bool.and_eq_true_iff.mp cert).2)
  rw [history_eq,List.reverse_reverse] at eq
  rw [←eq,List.getElem?_map] at key
  have h : R < D+1 := by
    by_contra! exceed
    rw [List.getElem?_eq_none (by simpa using exceed)] at key
    contradiction
  rw [List.getElem?_range h] at key
  have get : (row (natGate false s.height) R).sum=n := Option.some.inj key
  rw [←get,row_eq,weak_eq]
  cases R with
  | zero => rfl
  | succ R =>
    have same : terminalGate (weakGate s.height) (R+1) (fun _=>true)=weakGate s.height := by
      funext i k
      simp only [terminalGate,ite_self,Bool.and_true]
    simp only [count,Nat.succ_ne_zero,if_false,same]

/-- The tree speeds up lookup. A wrong ordering can only lose a table
hit: the proof uses the direct one-sided height test. -/
inductive Bank (α : Type) where
  | empty
  | branch (small : Bank α) (sample : α) (big : Bank α)

def Bank.check (test : α → Bool) : Bank α → Bool
  | .empty => true
  | .branch l x r => (l.check test && test x) && r.check test

theorem Bank.check_branch (f : α → Bool) (l : Bank α) (x : α) (r : Bank α) :
    (Bank.branch l x r).check f = ((l.check f && f x) && r.check f) := rfl

def Bank.search (upper : Bool) (test : α → Bool) : Bank α → Option α
  | .empty => none
  | .branch l x r =>
    if test x then
      if upper then (l.search upper test).or (some x)
      else (r.search upper test).or (some x)
    else if upper then r.search upper test else l.search upper test

theorem Bank.search_checked {α : Type} {test good : α → Bool} {upper : Bool} {tree : Bank α} {e : α}
    (cert : tree.check good=true) (hit : tree.search upper test=some e) : good e=true := by
  induction tree generalizing e with
  | empty => simp [Bank.search] at hit
  | branch l x r il ir =>
    have both := Bool.and_eq_true_iff.mp cert
    obtain ⟨hl,hx⟩ := Bool.and_eq_true_iff.mp both.1
    have hr := both.2
    cases t : test x <;> cases upper
    · exact il hl (by simpa only [Bank.search,t,Bool.false_eq_true,if_false] using hit)
    · exact ir hr (by simpa only [Bank.search,t,Bool.false_eq_true,if_false,if_true] using hit)
    · simp only [Bank.search,t,if_true,Bool.false_eq_true,if_false] at hit
      cases found : r.search false test with
      | none => simp [found] at hit; exact hit ▸ hx
      | some e' => simp [found] at hit; exact hit ▸ ir hr found
    · simp only [Bank.search,t,if_true] at hit
      cases found : l.search true test with
      | none => simp [found] at hit; exact hit ▸ hx
      | some e' => simp [found] at hit; exact hit ▸ il hl found

def lowerQuery (xs : Bank LowerSample) (s : Ratio) (R : ℕ) : ℕ :=
  if (Ratio.mk (2^(R+8)) 1).LE s then (2^7/9)*2^R else
    match xs.search false (fun e => decide (e.ratio.LE s)) with
    | none => 0
    | some e => if e.ratio.LE s then e.count else 0

theorem lower_sound {xs : Bank LowerSample} {R : ℕ}
    (valid : xs.check (lowerOK R)=true) {s : Ratio} (sr : s.Valid) :
    lowerQuery xs s R ≤ tailCount s.val R 5 := by
  unfold lowerQuery
  split
  · rename_i saturation
    have h : (2:ℚ)^(R+5+3) ≤ s.val := by
      rw [show R+5+3=R+8 by omega]
      have m := (Ratio.le_iff (by change 0 < (1:ℕ); decide : (Ratio.mk (2^(R+8)) 1).Valid) sr).mp saturation
      simpa [Ratio.val] using m
    exact tail_saturated h
  · split
    · exact Nat.zero_le _
    · rename_i e key
      split
      · rename_i bound
        have sample : lowerOK R e=true := Bank.search_checked valid key
        have sound := Bool.and_eq_true_iff.mp sample
        rw [←of_decide_eq_true sound.2]
        have ord := (Ratio.le_iff (of_decide_eq_true sound.1) sr).mp bound
        exact (lowTail_le e.height R 5).trans (tail_mono ord R 5)
      · exact Nat.zero_le _

def headRatio (j : ℕ) : Ratio := ⟨3^(5+j),2^22⟩

theorem headRatio_val (j : ℕ) : (headRatio j).val=height 22 (5+j) := by
  unfold headRatio Ratio.val height
  push_cast
  rfl

def bottom (xs : Bank LowerSample) (head : ℕ → ℕ) (D : ℕ) (cut heightBound : Ratio) : ℕ :=
  ((List.range 17).map (fun j =>
    let h := headRatio j
    if cut.LT h then head j*lowerQuery xs (h.mul heightBound) D else 0)).sum

theorem bottom_sound {xs : Bank LowerSample} {D : ℕ} {head : ℕ → ℕ}
    (valid : xs.check (lowerOK D)=true)
    (headEq : ∀ j < 17, head j=headCount 16 j)
    {cut heightBound : Ratio} (hc : cut.Valid) (hh : heightBound.Valid) :
    bottom xs head D cut heightBound ≤ output D 5 cut.val heightBound.val := by
  unfold bottom output
  apply RegistryHistogramFold.sum_le
  intro j hj
  rw [headEq j (List.mem_range.mp hj)]
  dsimp only
  have pos : (headRatio j).Valid := by change 0 < (2:ℕ)^22; decide
  have hiff : cut.LT (headRatio j) ↔ cut.val < height 22 (5+j) := by
    simpa only [headRatio_val] using Ratio.lt_iff hc pos
  by_cases pass : cut.LT (headRatio j)
  · rw [if_pos pass,if_pos (hiff.mp pass)]
    apply Nat.mul_le_mul_left
    have h := lower_sound valid (Ratio.mul_valid pos hh)
    simpa only [Ratio.mul_val,headRatio_val] using h
  · rw [if_neg pass,if_neg (fun h => pass (hiff.mpr h))]

#print axioms bottom_sound
end CollatzConjecture.RegistryPooledLookup
