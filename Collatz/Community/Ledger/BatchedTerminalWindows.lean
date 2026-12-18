import Collatz.Community.Ledger.PairedTerminalWindow

/-! Bound all L-point windows by testing only aligned windows
of length L+B-1, including at a binary wrap. -/
namespace CollatzConjecture.BatchedTerminalWindows
open PairedTerminalWindow Q5InversePrefix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem inside (S I : ℕ → Prop) (h k a d L B u s v : ℕ) (hv : v < B) :
    ∃ w < 3^a, (window S I h k a d L u (s+v)).card ≤
      (window S I h k a d (L+B-1) w s).card := by
  let w := (u+v*(3^a-1))%3^a
  have hm : 0 < (3:ℕ)^a := by positivity
  have hw : w ≡ u+v*(3^a-1) [MOD 3^a] := by simp [w,Nat.ModEq]
  refine ⟨w,Nat.mod_lt _ hm,?_⟩
  apply Finset.card_le_card_of_injOn (fun t : ℕ => v+t)
  · intro t ht
    obtain ⟨ht',hts,hti⟩ := Finset.mem_filter.mp ht
    have hu : w+(v+t) ≡ u+t [MOD 3^a] := by
      apply (hw.add_right (v+t)).trans
      have he : u+v*(3^a-1)+(v+t)=u+t+v*3^a := by
        have hh : v*(3^a-1)+v=v*3^a := by
          rw [← Nat.mul_succ]
          exact congrArg (fun r : ℕ => v*r) (Nat.sub_add_cancel hm)
        omega
      rw [he]
      simp [Nat.ModEq]
    have hmod : (2^h*(w+(v+t)))%3^a=(2^h*(u+t))%3^a := hu.mul_left _
    have hlt := Finset.mem_range.mp ht'
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show v+t < L+B-1 by omega),?_,?_⟩
    · rw [hmod]
      exact hts
    · rw [←Nat.add_assoc s]
      exact hti
  · intro x _ y _ hxy
    exact Nat.add_left_cancel hxy

theorem aligned_cap (S I : ℕ → Prop) (r h a d L C B : ℕ) (hb : 0 < B)
    (hs : ∀ n ∈ fiber r h L, S (n%3^a))
    (hi : ∀ n ∈ fiber r h L, I ((shortcutStep^[h] n)%2^d))
    (hcap : ∀ u < 3^a, ∀ s < 2^d, B ∣ s →
      (window S I h (odds r h) a d (L+B-1) u s).card ≤ C) :
    (fiber r h L).card ≤ C := by
  apply paired_cap S I r h a d L C hs hi
  intro u _ s hs'
  have he : B*(s/B)+s%B=s := Nat.div_add_mod s B
  obtain ⟨w,hw,hw'⟩ := inside S I h (odds r h) a d L B u
    (B*(s/B)) (s%B) (Nat.mod_lt s hb)
  rw [he] at hw'
  exact hw'.trans (hcap w hw _ (by omega) (dvd_mul_right _ _))

#print axioms aligned_cap
end CollatzConjecture.BatchedTerminalWindows
