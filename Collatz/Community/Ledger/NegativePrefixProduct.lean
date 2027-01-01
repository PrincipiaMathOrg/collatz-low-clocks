import Collatz.Community.Ledger.NegativePrefix

/- A finite-depth estimate for the existing NegativePrefix.Path.
   Compare the project discussion n-44e78e9066 of distortion on negative
   inverse paths. Here the sixth power telescopes over ordered inputs. -/
namespace CollatzConjecture.NegativePrefix
open Finset
set_option autoImplicit false
set_option maxHeartbeats 950000

private def A (k : ℕ) := (6*k+9)^6
private def B (k : ℕ) := (6*k+8)^6

private theorem factor {l k : ℕ} (h : l ≤ k) :
    (2*l+1)*A k ≤ (2*(l+1)+1)*B k := by
  have h1 : (2*k+1)*A k ≤ (2*k+3)*B k := by
    unfold A B
    ring_nf
    gcongr <;> norm_num
  have h2 : B k ≤ A k := Nat.pow_le_pow_left (by omega) _
  linarith only [h1,Nat.mul_le_mul_left k h2,Nat.mul_le_mul_left l h2,
    Nat.mul_le_mul_left (k-l) h2,congrArg (· * A k) (Nat.sub_add_cancel h),
    congrArg (· * B k) (Nat.sub_add_cancel h)]

private theorem product (s : Finset ℕ) :
    (∏ i ∈ s, A i) ≤ (2*s.card+1)*(∏ i ∈ s, B i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let k := s.max' hs
      have hk : k ∈ s := s.max'_mem hs
      let t := s.erase k
      have hkt : k ∉ t := notMem_erase _ _
      have ht : t ⊆ range k := by
        intro i hi
        obtain ⟨hn,hm⟩ := mem_erase.mp hi
        exact mem_range.mpr (lt_of_le_of_ne (le_max' _ _ hm) hn)
      have hl : t.card ≤ k := (card_le_card ht).trans_eq (card_range _)
      have hh := ih t (erase_ssubset hk)
      conv => lhs; rw [← insert_erase hk]
      conv => rhs; rw [← insert_erase hk]
      rw [prod_insert hkt,prod_insert hkt,card_insert_of_notMem hkt]
      calc
        _ ≤ A k * ((2*t.card+1) * ∏ i ∈ t, B i) := Nat.mul_le_mul_left _ hh
        _ = ((2*t.card+1)*A k)*(∏ i ∈ t, B i) := by ring
        _ ≤ ((2*(t.card+1)+1)*B k)*(∏ i ∈ t, B i) := Nat.mul_le_mul_right _ (factor hl)
        _ = _ := by ring
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp

/-- Encode a path's odd inverse inputs as u=3k+4. Uniqueness of the old
    project code forces all these k to be distinct. -/
private theorem record {w e u} (p : Path w e u) :
    ∃ s : Finset ℕ, s.card+e=w.length ∧
      (∀ i ∈ s, ∃ z d, Path z d (3*i+4) ∧ z.length < w.length) ∧
      (3^s.card*u)^6 * (∏ i ∈ s, B i) =
      (2^w.length)^6 * (∏ i ∈ s, A i) := by
  induction p with
  | root => exact ⟨∅,by simp⟩
  | @dbl w e u v p hv ih =>
    obtain ⟨s,hs,hi,he⟩ := ih
    refine ⟨s,by simp [hs,←add_assoc],?_,?_⟩
    · intro i h
      obtain ⟨z,d,hp,hl⟩ := hi i h
      exact ⟨z,d,hp,by simp; omega⟩
    · rw [List.length_cons,pow_succ,hv]
      linear_combination 2^6*he
  | @odd w e u v p hu hv ih =>
    obtain ⟨s,hs,hi,he⟩ := ih
    let k := (u-4)/3
    have hk : u=3*k+4 := by dsimp [k]; omega
    have hn : k ∉ s := by
      intro h
      obtain ⟨z,d,hp,hl⟩ := hi k h
      have := unique p hp hk
      subst z
      omega
    refine ⟨insert k s,?_,?_,?_⟩
    · rw [card_insert_of_notMem hn,List.length_cons]; omega
    · intro i h
      rcases mem_insert.mp h with rfl|h
      · exact ⟨w,e,hk ▸ p,by simp⟩
      · obtain ⟨z,d,hp,hl⟩ := hi i h
        exact ⟨z,d,hp,by simp; omega⟩
    · rw [card_insert_of_notMem hn,prod_insert hn,prod_insert hn,List.length_cons,
        pow_succ,pow_succ]
      have hb : B k=(2*u)^6 := by unfold B; rw [show 6*k+8=2*u by omega]
      have ha : A k=(3*v)^6 := by unfold A; rw [show 6*k+9=3*v by omega]
      rw [hb,ha]
      calc
        _ = (2*(3*v))^6 * ((3^s.card*u)^6 * (∏ i ∈ s, B i)) := by ring
        _ = _ := by rw [he]; ring

/-- For h odd inverses and e doublings, the excess factor over the
    linear prediction is at most (2h+1)^(1/6). -/
theorem sixth {w e u} (p : Path w e u) {h : ℕ} (hc : h+e=w.length) :
    (3^h*u)^6 ≤ (2^(h+e))^6 * (2*h+1) := by
  obtain ⟨s,hs,_,he⟩ := record p
  have hpos : 0 < ∏ i ∈ s, B i := Finset.prod_pos (by intro i _; unfold B; positivity)
  have eh : h=s.card := by omega
  rw [hc,eh]
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [he,mul_assoc]
  exact Nat.mul_le_mul_left _ (product s)

#print axioms sixth
end CollatzConjecture.NegativePrefix
