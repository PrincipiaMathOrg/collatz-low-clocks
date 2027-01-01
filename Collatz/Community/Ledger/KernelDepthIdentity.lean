import Collatz.Community.Ledger.KernelSectionTransport
import Mathlib.Data.Fintype.Order

namespace CollatzConjecture.KernelDepthIdentity

open KernelSectionTransport

variable {α : Type*}

/-- The residue `r` fixes the `m + 1` least significant bits of the input to `a`.
Every section at that depth agrees with an earlier section at every index `n`,
including zero. -/
theorem binFinite_iff_depthIdentity (a : ℕ → α) :
    BinFinite a ↔ ∃ m : ℕ, ∀ r : ℕ, r < 2^(m+1) →
      ∃ e : ℕ, e ≤ m ∧ ∃ s : ℕ, s < 2^e ∧
        ∀ n : ℕ, a (2^(m+1)*n+r) = a (2^e*n+s) := by
  constructor
  · intro ha
    classical
    let _ : Fintype (binarySections a) := Set.Finite.fintype ha
    let depth (g : binarySections a) : ℕ := Classical.choose g.property
    obtain ⟨m, h_bound⟩ := Finite.exists_le depth
    refine ⟨m, fun r hr => ?_⟩
    let g : binarySections a := ⟨fun n => a (2^(m+1)*n+r), m+1,r,hr,rfl⟩
    obtain ⟨s, hs, hs_eq⟩ := Classical.choose_spec g.property
    exact ⟨depth g, h_bound g, s, hs, congrFun hs_eq⟩
  · rintro ⟨m, h⟩
    have rep : ∀ e r : ℕ, r < 2^e →
        ∃ j : ℕ, j ≤ m ∧ ∃ s : ℕ, s < 2^j ∧
          ∀ n : ℕ, a (2^e*n+r) = a (2^j*n+s) := by
      intro e
      induction e using Nat.strong_induction_on with
      | ind e ih =>
        intro r hr
        by_cases he : e ≤ m
        · exact ⟨e, he, r, hr, fun _ => rfl⟩
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ e by omega)
          let q := r / 2^(m+1)
          let t := r % 2^(m+1)
          have r_split : t + 2^(m+1)*q = r := Nat.mod_add_div _ _
          have hq : q < 2^k :=
            (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by
              simpa only [pow_add, Nat.mul_comm] using hr)
          obtain ⟨j, hj, s, hs, h₁⟩ := h t (Nat.mod_lt _ (Nat.two_pow_pos _))
          have hs' : 2^j*q+s < 2^(j+k) := by
            rw [pow_add]
            have hmul := Nat.mul_le_mul_left (2^j) (show q+1 ≤ 2^k by omega)
            rw [Nat.mul_add, Nat.mul_one] at hmul
            omega
          obtain ⟨l, hl, u, hu, h₂⟩ := ih (j+k) (by omega) (2^j*q+s) hs'
          refine ⟨l, hl, u, hu, fun n => ?_⟩
          calc
            a (2^(m+1+k)*n+r) = a (2^(m+1)*(2^k*n+q)+t) := by
              rw [pow_add, ← r_split]
              congr 1
              ring
            _ = a (2^j*(2^k*n+q)+s) := h₁ _
            _ = a (2^(j+k)*n+(2^j*q+s)) := by
              rw [pow_add]
              congr 1
              ring
            _ = a (2^l*n+u) := h₂ n
    let run (state : Fin (m+1) × Fin (2^m)) (n : ℕ) :=
      a (2^state.1.val*n+state.2.val)
    refine (Set.finite_range run).subset ?_
    rintro _ ⟨e,r,hr,rfl⟩
    obtain ⟨j,hj,s,hs,h_eq⟩ := rep e r hr
    have hs_bound := hs.trans_le (Nat.pow_le_pow_right (by decide) hj)
    exact ⟨(⟨j, Nat.lt_succ_of_le hj⟩, ⟨s,hs_bound⟩), funext fun n => (h_eq n).symm⟩

end CollatzConjecture.KernelDepthIdentity

#print axioms CollatzConjecture.KernelDepthIdentity.binFinite_iff_depthIdentity
