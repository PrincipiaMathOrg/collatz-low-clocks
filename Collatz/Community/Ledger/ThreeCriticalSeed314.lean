import Collatz.Community.Ledger.ThreeSeedTower314

/-! # The retained 314 comparison on a critical ternary seed

Kapoiosallos's variable-depth seed transfers the retained comparison at its
314 parent to the physical 224 helper. Four ordinary paths give the smaller
critical comparison at the same original parameter.
-/

namespace CollatzConjecture.ThreeCriticalSeed314

open ThreeSeedTowerCore

private theorem four_mod_three (j : ℕ) : 4^j%3=1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]

/-- The two guards select a positive odd 3-unit at every depth. -/
private theorem cofactor_form (g m w : ℕ)
    (hpow : 3^(g+11)*w=4096*(49+486*m)+257)
    (hphase : (4^(g+11)*w)%27=22) : ∃ c : ℕ, w=1+6*c := by
  have odd : w%2=1 := by
    by_contra bad
    have even : w%2=0 := by clear hpow hphase; omega
    have left : (3^(g+11)*w)%2=0 := by rw [Nat.mul_mod, even]; simp
    rw [hpow] at left
    clear hpow hphase bad
    omega
  have unit : w%3=1 := by
    have h := congrArg (fun a : ℕ => a%3) hphase
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)] at h
    rw [Nat.mul_mod, four_mod_three, Nat.one_mul, Nat.mod_mod] at h
    exact h
  exact ⟨w/6, by clear hpow hphase; omega⟩

private theorem ternary_shape (g m w : ℕ)
    (hpow : 3^(g+11)*w=4096*(49+486*m)+257) :
    3^(g+8)*w=7443+73728*m := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27)
  calc
    27*(3^(g+8)*w) = 3^(g+11)*w := by ring
    _ = 4096*(49+486*m)+257 := hpow
    _ = 27*(7443+73728*m) := by ring

private theorem numerator (v : ℕ) (phase : v%27=22) :
    (278+v)%27=3 ∧ 3*((278+v)/3)=278+v := by omega

private theorem parent_index (x : ℕ) (row : x%288=82) : x=82+288*(x/288) := by omega

private theorem retained_parent (z v : ℕ) (shape : 3*(82+288*z)=278+256*v) :
    ¬2^26 ∣ 46+162*z := by
  have residue : 27*z=1+8*v := by omega
  intro bad
  have small : 8 ∣ 46+162*z := dvd_trans (by decide : 8 ∣ (2:ℕ)^26) bad
  clear shape bad
  omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem ordinary_path (steps b d odds stride k : ℕ)
    (clock : qrun 1 steps b=(d,odds)) :
    P (b+2^steps*stride*k) ↔ P (d+3^odds*stride*k) := by
  have eq := shift_of (q:=1) (by decide) clock (x:=b+2^steps*stride*k) (y:=stride*k)
    (by simp only [one_mul, Nat.mul_assoc])
  simp only [one_mul, ← Nat.mul_assoc] at eq
  rw [← eq]
  exact iter_label hp steps _

private theorem ordinary_comparison (m : ℕ)
    (paid : P (7444+73728*m) ↔ P (9*(7444+73728*m)-1)) :
    P (49+486*m) ↔ P (1569+15552*m) := by
  have b := ordinary_path hp 13 7444 74 4 9 m (by decide +kernel)
  have r := ordinary_path hp 1 49 74 1 243 m (by decide +kernel)
  have bUpper := ordinary_path hp 12 66995 1325 4 162 m (by decide +kernel)
  have rUpper := ordinary_path hp 5 1569 1325 3 486 m (by decide +kernel)
  rw [show 9*(7444+73728*m)-1=66995+663552*m by omega] at paid
  exact r.trans (b.symm.trans (paid.trans (bUpper.trans rUpper.symm)))

/-- The retained 314 clause supplies the literal critical comparison on this ternary seed. -/
theorem critical_seed314
    (l314 : ∀ z : ℕ, ¬ 2^26 ∣ 46 + 162*z →
      (P (82 + 288*z) ↔ P (9*(82 + 288*z) - 1)))
    (g m w : ℕ)
    (hpow : 3^(g+11)*w = 4096*(49 + 486*m) + 257)
    (hphase : (4^(g+11)*w) % 27 = 22) :
    P (49 + 486*m) ↔ P (1569 + 15552*m) := by
  obtain ⟨c, rfl⟩ := cofactor_form g m w hpow hphase
  let w := 1+6*c
  let B := 7444+73728*m
  let x := (278+4^(g+11)*w)/3
  have power := ternary_shape g m w hpow
  obtain ⟨row27, hx⟩ := numerator (4^(g+11)*w) hphase
  have mod32 : 3^(g+8)*w%32=19 := by rw [power]; omega
  have helper : B=1+3^(g+8)*w := by rw [power]; dsimp [B]; ring
  obtain ⟨row, -, -, -, -, -, -, -, -, -, transfer⟩ :=
    ThreeSeedTower314.seed314 hp g w x B row27 mod32 hx helper
  let z := x/288
  have index : x=82+288*z := parent_index x row
  have shape : 3*(82+288*z)=278+256*(4^(g+7)*w) := by
    rw [← index, show 3*x=278+4^(g+11)*w from hx]
    ring
  have paid := l314 z (retained_parent z _ shape)
  rw [← index] at paid
  exact ordinary_comparison hp m (transfer.mp paid)

#print axioms critical_seed314

end CollatzConjecture.ThreeCriticalSeed314
