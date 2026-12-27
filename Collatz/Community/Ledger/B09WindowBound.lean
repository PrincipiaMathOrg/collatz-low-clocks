import Collatz.Community.Ledger.B09HighCount
import Collatz.Community.Ledger.B09PrefixTest

namespace CollatzConjecture.B09WindowBound
open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09PrefixTest B09AffineMoment B09HighCount

/-- Index positions in j = a + b*i which can still need work. -/
def cover (a b k : ℕ) : Finset ℕ :=
  range k ∪ (hits (48340+59049*a) (59049*b) 420 k ∪ hits (48341+59049*a) (59049*b) 420 k)

theorem contains {a b k i : ℕ} (hb : 0<b) (hi : i<2^k)
    (ex : Possible (a+b*i)) : i ∈ cover a b k := by
  by_cases l : i<k
  · exact mem_union_left _ (mem_range.mpr l)
  have h : i ≤ b*i := Nat.le_mul_of_pos_left _ hb
  have f := forced (k:=k) ex (by omega)
  unfold Risk at f
  rw [show 48340+59049*(a+b*i)=48340+59049*a+59049*b*i by ring,
      show 48341+59049*(a+b*i)=48341+59049*a+59049*b*i by ring] at f
  refine mem_union_right _ ?_
  exact mem_union.mpr (f.imp (fun x => mem_filter.mpr ⟨mem_range.mpr hi,x⟩)
    (fun x => mem_filter.mpr ⟨mem_range.mpr hi,x⟩))

theorem bound (a b k : ℕ) (hb : b%2=1) : ((cover a b k).card:ℝ) ≤ 42*rho^k := by
  have p := odd_product (by decide : 59049%2=1) hb
  have e : ((range k).card:ℝ) ≤ rho^k := by rw [card_range];exact short k
  have h (x : ℕ) := count (k:=k) (a:=x) (C:=420) p (by norm_num : (0:ℝ) ≤ 41/2) (by norm_num)
  exact (B09HighCount.union e (B09HighCount.union (h (48340+59049*a)) (h (48341+59049*a)))).trans (by ring_nf;exact le_rfl)

theorem any {a b k : ℕ} (hb : b%2=1) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i<2^k ∧ Possible (a+b*i)) :
    (S.card:ℝ) ≤ 42*rho^k := by
  have h : S ⊆ cover a b k := fun i hi => contains (by omega) (hs i hi).1 (hs i hi).2
  have hc : (S.card:ℝ) ≤ (cover a b k).card := by exact_mod_cast card_le_card h
  exact hc.trans (bound _ _ _ hb)

theorem blocks (a b r : ℕ) (hb : b%2=1) :
    (cover a b (20*r)).card ≤ 42*2^(19*r) := by
  have h := bound a b (20*r) hb
  rw [pow_mul] at h
  have p : 0 ≤ rho := by unfold rho;positivity
  have g : (rho^20)^r ≤ ((2:ℝ)^19)^r := by gcongr; exact gain.le
  have v := h.trans (mul_le_mul_of_nonneg_left g (by norm_num))
  rw [←pow_mul] at v
  exact_mod_cast v

#print axioms contains
#print axioms bound
#print axioms any
#print axioms blocks
end CollatzConjecture.B09WindowBound
