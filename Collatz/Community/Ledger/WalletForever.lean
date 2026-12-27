import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.WalletAllDonorWindow

/-!
# Truly unbounded donor clocks

The defect estimate compress_forever applies to any map. Apply finite
image compression twice, once to the donor seeds and once to the set of
buyer targets reached at arbitrarily late clocks. The bound uses the
original native price and both choices of port on the two physical rays.
-/

namespace CollatzConjecture.OrbitDefect
open Finset Function
variable {α : Type*} [DecidableEq α]

def swept (T : α → α) (E : Finset α) (n : ℕ) : Finset α :=
  (range n).biUnion fun j => E.image (T^[j])

theorem swept_le (T : α → α) (E : Finset α) (n : ℕ) :
    (swept T E n).card ≤ n * E.card := by
  unfold swept
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun _ _ => card_image_le)).trans_eq (by simp)

private theorem cover (T : α → α) (E A : Finset α)
    (h : ∀ a ∈ A, ∃ j : ℕ, ∃ z ∈ E, T^[j] z = a) :
    ∃ t, A ⊆ swept T E t := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,empty_subset _⟩
  | @insert b A _ ih =>
    obtain ⟨m,x,hx,rfl⟩ := h b (mem_insert_self _ _)
    obtain ⟨t,ht⟩ := ih (fun a ha => h a (mem_insert_of_mem ha))
    refine ⟨t+m+1,insert_subset ?_ ?_⟩
    · exact mem_biUnion.mpr ⟨m,mem_range.mpr (by omega),mem_image.mpr ⟨x,hx,rfl⟩⟩
    · intro a ha
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp (ht ha)
      exact mem_biUnion.mpr ⟨j,mem_range.mpr ((mem_range.mp hj).trans_le (by omega)),hj'⟩

/-- Restrict a union of forward orbits to any finite set of targets. The
defect of injectivity after m steps is at most m per starting point,
independently of when the targets were first visited. -/
theorem compress_forever (T : α → α) (E A : Finset α) (m : ℕ)
    (h : ∀ a ∈ A, ∃ j : ℕ, ∃ z ∈ E, T^[j] z = a) :
    A.card ≤ m * E.card + (A.image (T^[m])).card := by
  obtain ⟨t,ht⟩ := cover T E A h
  let P := swept T E t
  have sub : P ⊆ swept T E m ∪ (A.image (T^[m]) ∪ (P \ A).image (T^[m])) := by
    intro y hy
    obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hy
    by_cases l : j < m
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_range.mpr l,hz⟩)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have prev : T^[j-m] x ∈ P :=
      mem_biUnion.mpr ⟨j-m,mem_range.mpr (lt_of_le_of_lt (Nat.sub_le ..) (mem_range.mp hj)),
        mem_image.mpr ⟨x,hx,rfl⟩⟩
    have eq : T^[m] (T^[j-m] x) = T^[j] x := by
      rw [←iterate_add_apply,Nat.add_sub_of_le (by omega : m ≤ j)]
    apply mem_union_right
    by_cases ok : T^[j-m] x ∈ A
    · exact mem_union_left _ (mem_image.mpr ⟨_,ok,eq⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨prev,ok⟩,eq⟩)
  have u : P.card ≤ m * E.card + ((A.image (T^[m])).card + (P \ A).card) :=
    (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add (swept_le ..) ((card_union_le ..).trans
        (Nat.add_le_add le_rfl card_image_le))))
  change A ⊆ P at ht
  have v : A.card ≤ P.card := card_le_card ht
  rw [card_sdiff_of_subset ht] at u
  omega

#print axioms compress_forever
end CollatzConjecture.OrbitDefect

namespace CollatzConjecture.OrbitDefect
open Finset Function
noncomputable section
open scoped Classical
def out (T : ℕ → ℕ) (m C : ℕ) := (range (2^m*C)).image (T^[m])

def hit (T : ℕ → ℕ) (m C b a t : ℕ) : Prop :=
  ∃ z < 2^m*C, ∃ j, T^[m+j] z = b+a*t

/-- The donor can use any clock from m onwards, chosen individually. -/
theorem affine (T : ℕ → ℕ) (m C b a : ℕ) (ha : 0 < a) :
    ((range (2^m)).filter (hit T m C b a)).card ≤
    m * (out T m C).card + (out T m (b+a)).card := by
  let A := (range (2^m)).filter (hit T m C b a)
  let F : ℕ → ℕ := fun t => b+a*t
  have inj : Function.Injective F := by
    intro t u h
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel h)
  have orbit : ∀ v ∈ A.image F, ∃ j : ℕ, ∃ z ∈ out T m C, T^[j] z = v := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    obtain ⟨z,hz,j,e⟩ := (mem_filter.mp ht).2
    refine ⟨j,T^[m] z,mem_image.mpr ⟨z,mem_range.mpr hz,rfl⟩,?_⟩
    rw [←iterate_add_apply,Nat.add_comm]
    exact e
  have sub : (A.image F).image (T^[m]) ⊆ out T m (b+a) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨F t,mem_range.mpr ?_,rfl⟩
    have l := Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp ht).1) ha
    have u := Nat.le_mul_of_pos_left b (Nat.two_pow_pos m)
    unfold F
    rw [Nat.mul_add,Nat.mul_comm (2^m) a]
    omega
  have c := compress_forever T (out T m C) _ m orbit
  rw [card_image_of_injective _ inj] at c
  exact c.trans (Nat.add_le_add_left (card_le_card sub) _)

#print axioms affine
end
end CollatzConjecture.OrbitDefect

namespace CollatzConjecture.OrbitDefect
open WalletCriticalSeeds (raw bits)
open WalletCriticalWordShare (normalized normalized_val)
open WalletOrbitImageCount (endpoints compress)
open WalletAllDonorBound (C port starts)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Finset
noncomputable section
open scoped Classical

/-- All donors at strictly cheaper original price. The raw clock after
the cutoff may depend arbitrarily on both the buyer and the donor. -/
def canEver (b buyer : Bool) (m t : ℕ) : Prop :=
  ∃ (d : ℕ) (side : Bool) (j : ℕ), old d < old (raw b t) ∧
    shortcutStep^[m+j] (port side d) = shortcutStep^[bits b] (port buyer (raw b t))

def targetWidth (b buyer : Bool) : ℕ :=
  (normalized b buyer).base + (normalized b buyer).slope

theorem unlimited (b buyer : Bool) (m : ℕ) :
    ((range (2^m)).filter (canEver b buyer m)).card ≤
      m * (endpoints (C K b) m).card + (endpoints (targetWidth b buyer) m).card := by
  apply le_trans _ (affine shortcutStep m (C K b) (normalized b buyer).base
    (normalized b buyer).slope (normalized b buyer).odd.pos)
  apply card_le_card
  intro t h
  obtain ⟨ht,d,side,j,cost,eq⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨ht,port side d,starts old K WalletCurrentGateBlocks.floor
    WalletCriticalOriginalTickets.rates (mem_range.mp ht) cost side,j,?_⟩
  change shortcutStep^[m+j] (port side d) = WalletPairedWords.val (normalized b buyer) t
  rw [normalized_val]
  exact eq

/-- No clock horizon, even in the union over all native donors. -/
theorem unlimited_count (b buyer : Bool) (d r : ℕ) (hr : r < 256) :
    (((range (2^(256*d+r))).filter (canEver b buyer (256*d+r))).card : ℚ) ≤
      (((256*d+r:ℕ):ℚ) * C K b + targetWidth b buyer) *
      (1+(5/2:ℚ)^255) * ((2:ℚ)^248*(21/25))^d := by
  let m := 256*d+r
  have u : (((range (2^m)).filter (canEver b buyer m)).card : ℚ) ≤
      (m:ℚ) * (endpoints (C K b) m).card + (endpoints (targetWidth b buyer) m).card := by
    exact_mod_cast unlimited b buyer m
  refine u.trans ((add_le_add (mul_le_mul_of_nonneg_left (compress (C K b) d r hr)
    (Nat.cast_nonneg m)) (compress (targetWidth b buyer) d r hr)).trans_eq ?_)
  unfold m
  ring

#print axioms unlimited
#print axioms unlimited_count
end
end CollatzConjecture.OrbitDefect
