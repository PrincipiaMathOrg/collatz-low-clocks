import Collatz.Community.Ledger.KernelSectionTransport
import Mathlib.Data.Fintype.Sigma

namespace CollatzConjecture.KernelResidueInterleave

open KernelSectionTransport

variable {α : Type*}

/-- Interleave finitely many affine subsequences of a sequence with finite binary kernel. -/
theorem binFinite_of_residue_affine {a g : ℕ → α} (ha : BinFinite a)
    {q : ℕ} (hq : 0 < q) (s t : Fin q → ℕ)
    (h : ∀ (r : Fin q) (n : ℕ), g (q*n+r.val) = a (s r*n+t r)) : BinFinite g := by
  classical
  let _ : Fintype (binarySections a) := Set.Finite.fintype ha
  let State := Fin q → Σ j : Fin q, Fin (s j+t j+1) × binarySections a
  let _ : Fintype State := by dsimp [State]; infer_instance
  let run (state : State) (n : ℕ) :=
    let slot := state ⟨n%q, Nat.mod_lt _ hq⟩
    slot.2.2.val (s slot.1*(n/q)+slot.2.1.val)
  refine (Set.finite_range run).subset ?_
  rintro _ ⟨e,r,hr,rfl⟩
  let input (i : Fin q) := 2^e*i.val+r
  let residue (i : Fin q) : Fin q := ⟨input i%q, Nat.mod_lt _ hq⟩
  let offset (i : Fin q) := s (residue i)*(input i/q)+t (residue i)
  have power : 0 < (2:ℕ)^e := Nat.two_pow_pos _
  have small (i : Fin q) : input i/q < 2^e := by
    apply (Nat.div_lt_iff_lt_mul hq).2
    have bound := Nat.mul_le_mul_left (2^e) (show i.val+1 ≤ q from i.isLt)
    dsimp [input]
    nlinarith
  have carry (i : Fin q) : offset i / 2^e < s (residue i)+t (residue i)+1 := by
    apply (Nat.div_lt_iff_lt_mul power).2
    have hm := Nat.mul_le_mul_left (s (residue i)) (Nat.le_of_lt (small i))
    have hb := Nat.le_mul_of_pos_right (t (residue i)) power
    dsimp only [offset]
    nlinarith
  let state : State := fun i =>
    ⟨residue i, ⟨offset i/2^e, carry i⟩,
      ⟨fun n => a (2^e*n+offset i%2^e), e, _, Nat.mod_lt _ power, rfl⟩⟩
  refine ⟨state, funext fun n => ?_⟩
  let i : Fin q := ⟨n%q, Nat.mod_lt _ hq⟩
  change a (2^e*(s (residue i)*(n/q)+offset i/2^e)+offset i%2^e) = g (2^e*n+r)
  have n_split : i.val + q*(n/q) = n := Nat.mod_add_div _ _
  have i_split : (residue i).val + q*(input i/q) = input i := Nat.mod_add_div _ _
  have address : q*(2^e*(n/q)+input i/q)+(residue i).val = 2^e*n+r := by
    calc
      _ = 2^e*(q*(n/q)) + ((residue i).val + q*(input i/q)) := by ring
      _ = 2^e*(q*(n/q)) + input i := by rw [i_split]
      _ = 2^e*(i.val+q*(n/q))+r := by dsimp only [input]; ring
      _ = _ := by rw [n_split]
  rw [← address, h]
  congr 1
  have offset_split := Nat.mod_add_div (offset i) (2^e)
  dsimp only [offset] at offset_split ⊢
  nlinarith

end CollatzConjecture.KernelResidueInterleave

#print axioms CollatzConjecture.KernelResidueInterleave.binFinite_of_residue_affine
