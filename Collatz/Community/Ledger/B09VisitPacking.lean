import Collatz.Community.Ledger.ShortcutBasics

/-! Counting distinct shortcut images on a binary interval.  A pair
(image, odd count) can be continued without knowing the seed that gave it. -/
namespace CollatzConjecture.B09VisitPacking
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

def state (k v : ℕ) : ℕ × ℕ := (shortcutStep^[k] v, shortcutOddCount k v)
def layer (k : ℕ) := (range (2^k)).image (state k)
def child (b : ℕ) (p : ℕ × ℕ) :=
  let z := p.1 + 3^p.2*b
  (shortcutStep z,p.2+z%2)

theorem extend (k v b : ℕ) : state (k+1) (v+2^k*b) = child b (state k v) := by
  unfold state child
  rw [Function.iterate_succ_apply', shortcutOddCount_succ_last,
    shortcutOddCount_add_pow, shortcutIterate_add_two_pow_mul]

theorem split (k : ℕ) :
    layer (k+1) = (layer k).image (child 0) ∪ (layer k).image (child 1) := by
  ext p
  rw [mem_union]
  constructor
  · rintro q
    obtain ⟨v,hv,rfl⟩ := mem_image.mp q
    rw [mem_range,pow_succ] at hv
    by_cases lt : v < 2^k
    · left
      exact mem_image.mpr ⟨state k v,mem_image.mpr ⟨v,mem_range.mpr lt,rfl⟩,
        by simpa using (extend k v 0).symm⟩
    · right
      refine mem_image.mpr ⟨state k (v-2^k),mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩,?_⟩
      rw [←extend,show v-2^k+2^k*1=v by omega]
  · have go (b : ℕ) (hb : b=0 ∨ b=1) (hp : p ∈ (layer k).image (child b)) :
        p ∈ layer (k+1) := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
      rw [mem_range] at hv
      refine mem_image.mpr ⟨v+2^k*b,mem_range.mpr ?_,extend k v b⟩
      rw [pow_succ]
      rcases hb with rfl|rfl <;> simp only [mul_zero,mul_one] <;> omega
    exact fun h => h.elim (go 0 (Or.inl rfl)) (go 1 (Or.inr rfl))

theorem size (k v m : ℕ) (lt : v<2^k*m) :
    shortcutStep^[k] v < 3^(shortcutOddCount k v)*m := by
  induction k generalizing v m with
  | zero => simpa [shortcutOddCount] using lt
  | succ k ih =>
    rw [Function.iterate_succ_apply,shortcutOddCount_succ_mod,pow_add,mul_assoc]
    apply ih
    rw [pow_succ,mul_right_comm] at lt
    rcases Nat.mod_two_eq_zero_or_one v with h|h
    · rw [h,pow_zero,one_mul,shortcutStep_of_mod_two_eq_zero h]
      omega
    · rw [h,pow_one,shortcutStep_of_mod_two_eq_one h,←mul_assoc,mul_right_comm]
      omega

/-- D consists of visits with k steps still inside the segment S.
Low images use the small-volume count in S. High images use distinct states. -/
theorem pack (S D : Finset ℕ) (k h : ℕ)
    (small : ∀ v ∈ D, v < 2^k) (inside : ∀ v ∈ D, shortcutStep^[k] v ∈ S)
    (inj : Set.InjOn (shortcutStep^[k]) ↑D) :
    D.card ≤ (S.filter (· < 2^h)).card +
      ((layer k).filter (fun p => 2^h < 3^p.2)).card := by
  let test := fun v => shortcutStep^[k] v < 2^h
  have lo : (D.filter test).card ≤ (S.filter (· < 2^h)).card := by
    apply card_le_card_of_injOn (shortcutStep^[k])
    · intro v hv
      obtain ⟨a,b⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨inside v a,b⟩
    · exact fun _ hv _ hw => inj (mem_filter.mp hv).1 (mem_filter.mp hw).1
  have hi : (D.filter (fun v => ¬test v)).card ≤
      ((layer k).filter (fun p => 2^h < 3^p.2)).card := by
    apply card_le_card_of_injOn (state k)
    · intro v hv
      obtain ⟨a,b⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_image.mpr ⟨v,mem_range.mpr (small v a),rfl⟩,?_⟩
      have lt := size k v 1 (by simpa using small v a)
      rw [mul_one] at lt
      exact lt_of_le_of_lt (le_of_not_gt b) lt
    · exact fun _ hv _ hw e => inj (mem_filter.mp hv).1 (mem_filter.mp hw).1 (congrArg Prod.fst e)
  exact (card_filter_add_card_filter_not (s:=D) test).symm.le.trans (Nat.add_le_add lo hi)

end CollatzConjecture.B09VisitPacking
