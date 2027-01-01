import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace CollatzConjecture.CollatzEqualGapCarry

private theorem no_wrap {x r m : Nat} (e : x ≡ r [MOD m])
    (small : r < m) (width : x < r + m) : x = r := by
  change x % m = r % m at e
  rw [Nat.mod_eq_of_lt small] at e
  by_cases hx : x < m
  · rwa [Nat.mod_eq_of_lt hx] at e
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ x),
        Nat.mod_eq_of_lt (by omega : x-m < m)] at e
    omega

private theorem mersenne_coprime (h : Nat) (hh : 0 < h) :
    Nat.Coprime (2^h-1) 2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  have odd : (2^(j+1)-1)%2=1 := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos j
    omega
  change Nat.gcd (2^(j+1)-1) 2 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec 2 _, odd]
  decide

/-- A carry from p equal gaps gives either the full power lower bound
or exactly the Mersenne multiplier belonging to that gap. -/
theorem bound_or_mersenne (n h p a A₀ : Nat) (hn : 0 < n) (hh : 0 < h)
    (hp : 0 < p) (short : A₀ < 2^(a+1))
    (carry : (2^h-1)*(1+n*A₀) ≡ n*2^(a+h) [MOD 2^(a+p*h)]) :
    2^((p-1)*h) ≤ n ∨ n = 2^h-1 := by
  by_cases enough : 2^((p-1)*h) ≤ n
  · exact Or.inl enough
  right
  have split_exp : (2:Nat)^(a+p*h) = 2^(a+h)*2^((p-1)*h) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [← pow_add, Nat.succ_mul, Nat.succ_sub_one]
    congr 1
    omega
  have small : n*2^(a+h) < 2^(a+p*h) := by
    rw [split_exp, Nat.mul_comm n]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge enough) (Nat.two_pow_pos _)
  have low : 1+n*A₀ ≤ n*2^(a+1) := calc
    1+n*A₀ ≤ n+n*A₀ := by omega
    _ = n*(A₀+1) := by ring
    _ ≤ n*2^(a+1) := Nat.mul_le_mul_left n (by omega)
  have high : (2^h-1)*(1+n*A₀) ≤ 2*(n*2^(a+h)) := calc
    _ ≤ 2^h*(n*2^(a+1)) := Nat.mul_le_mul (Nat.sub_le _ _) low
    _ = _ := by simp only [pow_add,pow_one]; ac_rfl
  have eq := no_wrap carry small (by omega)
  apply Nat.dvd_antisymm
  · have tail : n ∣ (2^h-1)*(n*A₀) := ⟨(2^h-1)*A₀,by ac_rfl⟩
    apply (Nat.dvd_add_left tail).mp
    rw [Nat.mul_add, Nat.mul_one] at eq
    exact ⟨2^(a+h),eq⟩
  · apply ((mersenne_coprime h hh).pow_right (a+h)).dvd_of_dvd_mul_right
    exact ⟨1+n*A₀,eq.symm⟩


/-- The normalized original prefix has a mark at 200 and its next mark at 448.
Already its residue through bit 400 excludes the Mersenne alternative. -/
theorem bound_of_prefix (n h p a A₀ A : Nat) (hn : 0 < n) (hh : 0 < h)
    (hp : 0 < p) (short : A₀ < 2^(a+1))
    (carry : (2^h-1)*(1+n*A₀) ≡ n*2^(a+h) [MOD 2^(a+p*h)])
    (startBits : A ≡ 1+2^200 [MOD 2^401])
    (vanish : 1+n*A ≡ 0 [MOD 2^401]) : 2^((p-1)*h) ≤ n := by
  rcases bound_or_mersenne n h p a A₀ hn hh hp short carry with done | ex
  · exact done
  exfalso
  let K : Nat := 1+2^200
  have eq : n+1 = 2^h := by have := Nat.two_pow_pos h; omega
  have zero : 1+n*K ≡ 0 [MOD 2^401] :=
    ((startBits.mul_left n).add_left 1).symm.trans vanish
  have q : 2^h*K+1 ≡ K [MOD 2^401] := by
    rw [← eq, Nat.add_mul, Nat.one_mul]
    simpa only [Nat.zero_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      zero.add_right K
  by_cases small : h < 401
  · have test : ∀ j : Fin 401,
        ¬ (2^j.val*(1+2^200)+1 ≡ 1+2^200 [MOD 2^401]) := by decide +kernel
    exact test ⟨h,small⟩ q
  · have multiple : (2:Nat)^h ≡ 0 [MOD 2^401] :=
      Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))
    have one : 2^h*K+1 ≡ 1 [MOD 2^401] := by
      simpa only [Nat.zero_mul, Nat.zero_add] using (multiple.mul_right K).add_right 1
    exact (by decide +kernel : ¬ ((1:Nat) ≡ 1+2^200 [MOD 2^401])) (one.symm.trans q)

#print axioms bound_of_prefix

#print axioms bound_or_mersenne

end CollatzConjecture.CollatzEqualGapCarry
