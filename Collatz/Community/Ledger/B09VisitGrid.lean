import Collatz.Community.Ledger.B09VisitPacking
namespace CollatzConjecture.B09VisitGrid
open B09VisitPacking Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000

def code (k v : ℕ) := (v / 2^k, state k (v%2^k))
def recover (p : ℕ × ℕ × ℕ) := p.2.1 + 3^p.2.2*p.1

theorem decoding (k v : ℕ) : recover (code k v) = shortcutStep^[k] v := by
  unfold code recover state
  dsimp
  rw [←shortcutIterate_add_two_pow_mul, Nat.mod_add_div]

theorem volume (S D : Finset ℕ) (k M j : ℕ)
    (small : ∀ v ∈ D, v < 2^k*M) (inside : ∀ v ∈ D, shortcutStep^[k] v ∈ S)
    (inj : Set.InjOn (shortcutStep^[k]) ↑D) :
    D.card ≤ (S.filter (· < 3^j*M)).card +
      M*((layer k).filter (fun p => j < p.2)).card := by
  let test := fun v => shortcutStep^[k] v < 3^j*M
  have lo : (D.filter test).card ≤ (S.filter (· < 3^j*M)).card := by
    apply card_le_card_of_injOn (shortcutStep^[k])
    · intro v hv
      obtain ⟨a,b⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨inside v a,b⟩
    · exact fun _ hv _ hw => inj (mem_filter.mp hv).1 (mem_filter.mp hw).1
  have hi : (D.filter (fun v => ¬test v)).card ≤
      ((range M) ×ˢ ((layer k).filter (fun p => j < p.2))).card := by
    apply card_le_card_of_injOn (code k)
    · intro v hv
      obtain ⟨a,b⟩ := mem_filter.mp hv
      refine mem_product.mpr ⟨mem_range.mpr ?_,mem_filter.mpr ⟨?_,?_⟩⟩
      · apply (Nat.div_lt_iff_lt_mul (by positivity : 0<2^k)).mpr
        rw [mul_comm]
        exact small v a
      · exact mem_image.mpr ⟨v%2^k,mem_range.mpr (Nat.mod_lt _ (by positivity)),rfl⟩
      · change j < shortcutOddCount k (v%2^k)
        rw [shortcutOddCount_mod_pow]
        by_contra! e
        exact b ((size k v M (small v a)).trans_le (Nat.mul_le_mul_right M
          (Nat.pow_le_pow_right (by decide) e)))
    · intro v hv w hw e
      exact inj (mem_filter.mp hv).1 (mem_filter.mp hw).1 (by
        rw [← decoding k v, ← decoding k w,e])
  rw [card_product,card_range] at hi
  exact (card_filter_add_card_filter_not (s:=D) test).symm.le.trans (Nat.add_le_add lo hi)

def level (k i : ℕ) := (layer k).filter (fun p => p.2=i)

def force (e : ℕ) (p : ℕ × ℕ) := child (if p.1%2=e then 0 else 1) p

theorem forced (p : ℕ × ℕ) {b : ℕ} (hb : b=0 ∨ b=1) :
    child b p = force ((p.1+3^p.2*b)%2) p := by
  have hp : 3^p.2%2=1 := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow)
  unfold force
  rcases hb with rfl|rfl
  · simp
  · rw [mul_one,ite_eq_right (by omega)]

theorem growth (k i : ℕ) :
    (level (k+1) (i+1)).card ≤ (level k (i+1)).card + (level k i).card := by
  have incl : level (k+1) (i+1) ⊆ (level k (i+1)).image (force 0) ∪
      (level k i).image (force 1) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    rw [B09VisitPacking.split,mem_union] at a
    have ex : ∃ q ∈ layer k, ∃ z, (z=0 ∨ z=1) ∧ child z q = p := by
      rcases a with l|r
      · obtain ⟨q,hq,e⟩ := mem_image.mp l
        exact ⟨q,hq,0,.inl rfl,e⟩
      · obtain ⟨q,hq,e⟩ := mem_image.mp r
        exact ⟨q,hq,1,.inr rfl,e⟩
    obtain ⟨q,hq,z,hz,rfl⟩ := ex
    change q.2+(q.1+3^q.2*z)%2=i+1 at b
    rw [mem_union,forced q hz]
    rcases Nat.mod_two_eq_zero_or_one (q.1+3^q.2*z) with a|a
    · left
      rw [a]
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,by omega⟩,rfl⟩
    · right
      rw [a]
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,by omega⟩,rfl⟩
  exact (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

end CollatzConjecture.B09VisitGrid
