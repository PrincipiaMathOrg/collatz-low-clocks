import Collatz.Community.Ledger.TriplingLowClockRank

namespace CollatzConjecture.TriplingLowClockFreeProfiles

open TriplingLowClockRank

/-- Every high-clock dyadic class through depth six occurs verbatim in the rank's ban list. -/
private theorem high_residues :
    ∀ i : Fin 7, ∀ j : Fin 2, ∀ r : Fin 32,
      (3 ^ (i.val + 2 + j.val) * r.val) % 32 = 1 →
      (2 ^ i.val * 32, 2 ^ i.val * r.val) ∈ banned := by decide +kernel

theorem bounds {d D g u v : ℕ} (free : Free (2^d*u)) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) : d≤6 ∧ g≤4 := by
  have small : d≤6 := by
    by_contra! h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 7≤d by omega)
    have hd := free (128,0) (by decide +kernel)
    simp [pow_add, Nat.mul_assoc] at hd
  refine ⟨small,?_⟩
  by_contra! large
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 5≤g by omega)
  have hmod : (3^D*(u%32))%32=1 := by
    rw [Nat.mul_mod_mod, shape, pow_add, Nat.mul_assoc]
    simp
  let i : Fin 7 := ⟨d,by omega⟩
  let r : Fin 32 := ⟨u%32,Nat.mod_lt _ (by decide)⟩
  have bad : (2^d*32,2^d*(u%32)) ∈ banned := by
    rcases phase with rfl | rfl
    · exact high_residues i 0 r hmod
    · exact high_residues i 1 r hmod
  exact free _ bad (Nat.mul_mod_mul_left _ _ _)

/-- The allowed coordinates comprise twelve possible physical profiles in each of clocks
two, three and four. Further exceptional congruences inside those profiles are charged. -/
def Profile (g d D : ℕ) : Prop :=
  (g=2 ∧ 1≤d ∧ d≤6 ∧ (D=d+2 ∨ D=d+3)) ∨
  ((g=3 ∨ g=4) ∧ ((d=0 ∧ D=3) ∨ (1≤d ∧ d≤5 ∧ (D=d+2 ∨ D=d+3)) ∨ (d=6 ∧ D=8)))

theorem of_free {d D g u v : ℕ} (free : Free (2^d*u)) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (hg : 2≤g) (odd : Odd v)
    (shape : 3^D*u=1+2^g*v) : Profile g d D := by
  obtain ⟨sd,sg⟩ := bounds free phase shape
  obtain ⟨w,hw⟩ := odd
  have zero : d=0 → D=3 ∧ g≠2 := by
    rintro rfl
    norm_num at free adm phase
    have four := free (4,1) (by decide +kernel)
    have seventyTwo := free (72,55) (by decide +kernel)
    change u%4≠1 at four
    change u%72≠55 at seventyTwo
    interval_cases g <;> rcases phase with rfl | rfl <;> norm_num at shape ⊢ <;> omega
  have six : d=6 → (g=3 ∨ g=4) → D=8 := by
    rintro rfl clocks
    norm_num at phase
    rcases phase with rfl | rfl
    · rfl
    · have first := free (1024,192) (by decide +kernel)
      have second := free (2048,1728) (by decide +kernel)
      change (64*u)%1024≠192 at first
      change (64*u)%2048≠1728 at second
      rcases clocks with rfl | rfl <;> norm_num at shape ⊢ <;> omega
  unfold Profile
  omega

#print axioms bounds
#print axioms of_free

end CollatzConjecture.TriplingLowClockFreeProfiles
