import Collatz.Community.Ledger.WalletPairedWords

namespace CollatzConjecture.WalletCanonicalGrades

local notation "T" => shortcutStep

def arm : ℕ → ℕ → ℕ
  | 0, u => u
  | k+1, u => 3 * arm k u + 1

theorem value (k u : ℕ) : 2 * arm k u + 1 = 3^k * (2*u+1) := by
  induction k with
  | zero => simp [arm]
  | succ k ih =>
    rw [arm, pow_succ]
    nlinarith only [ih]

private theorem two_period (j n u : ℕ) : arm (j+2*n) u % 2 = arm j u % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show j+2*(n+1)=(j+2*n)+1+1 by omega, arm, arm]
    omega

private theorem next_meets {x : ℕ} (hx : x%2=1) : T x = T (3*x+1) := by
  have a : ¬ Even x := by rw [Nat.even_iff]; omega
  have b : Even (3*x+1) := by rw [Nat.even_iff]; omega
  simp [shortcutStep,a,b]

theorem pair (j n u : ℕ) :
    T (arm j u) = T (arm (j+1) u) ∨
      T (arm (j+2*n+1) u) = T (arm (j+2*n+2) u) := by
  by_cases h : arm j u % 2 = 1
  · exact Or.inl (next_meets h)
  · apply Or.inr
    apply next_meets
    have eq := two_period j n u
    rw [arm]
    omega

theorem discard_even {j n u d : ℕ}
    (h : T^[d+1] (arm (j+2*n+2) u) = T^[d+1] (arm j u)) :
    T^[d+1] (arm (j+2*n+2) u) = T^[d+1] (arm (j+1) u) ∨
      T^[d+1] (arm (j+2*n+2) u) = T^[d+1] (arm (j+2*n+1) u) := by
  simp only [Function.iterate_succ_apply] at h ⊢
  rcases pair j n u with e|e
  · exact Or.inl (h.trans (congrArg (T^[d]) e))
  · exact Or.inr ((congrArg (T^[d]) e).symm)

theorem full_grade_cap {K U V g : ℕ} (shell : 3^130*U=5+2^K*V)
    (integral : 3^g ∣ 3^(K-1)*V) : g ≤ K-1 := by
  have nv : ¬3∣V := by
    intro hit
    have a : 3 ∣ 3^130*U := dvd_mul_of_dvd_left (dvd_pow_self 3 (by decide : 130≠0)) _
    have b : 3 ∣ 2^K*V := dvd_mul_of_dvd_right hit _
    rw [shell] at a
    have bad : 3∣5 := (Nat.dvd_add_iff_left b).mpr a
    exact (by decide : ¬3∣5) bad
  by_contra! lt
  have tower : 3^((K-1)+1) ∣ 3^g := Nat.pow_dvd_pow 3 lt
  have div := tower.trans integral
  rw [pow_succ] at div
  have out := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0<(3:ℕ)) (K-1))).mp div
  exact nv out

#print axioms value
#print axioms pair
#print axioms discard_even
#print axioms full_grade_cap

end CollatzConjecture.WalletCanonicalGrades
