import Collatz.Community.Ledger.BankShellMembership

/-! Owner classes at three digits of normalized precision. All shells, including
the early ones where some of the rows have not yet become active. -/
namespace CollatzConjecture.BankDigitOwners
open BankShellAlgebra BankShellTest BankOriginalPurchases BankRayCoordinate BankRayDensity
noncomputable section
set_option maxHeartbeats 4000000

def modulus (i : Fin 5) (r : ℕ) := 3^(depth i r+3)
def fiber (i : Fin 5) (r x z : ℕ) : Prop :=
  ∃ u, Y (families i) z = 3^depth i r*u ∧ normalized i r u % 27 = x

theorem units (i : Fin 5) (r : ℕ) :
    Nat.Coprime (2^((families i).base+r)) 27 ∧
    Nat.Coprime (num (families i) 0) (modulus i r) :=
  ⟨(show Nat.Coprime 2 3 by decide).pow _ 3,
   (show Nat.Coprime 2 3 by decide).pow _ (depth i r+3)⟩

theorem progression (i : Fin 5) (r x : ℕ) :
    ∃ c, c < modulus i r ∧ (x < 27 → ∀ z, fiber i r x z ↔ z % modulus i r = c) := by
  obtain ⟨co,cy⟩ := units i r
  obtain ⟨v,vlt,hv⟩ := BankLinearCRT.linear (by decide : 0 < 27) co 0 x
  obtain ⟨c,lt,hc⟩ := BankLinearCRT.linear (by unfold modulus; positivity : 0 < modulus i r)
    cy (X (families i)) (3^depth i r*v)
  refine ⟨c,lt,?_⟩
  intro lx z
  have H (u : ℕ) : normalized i r u % 27 = x ↔ u%27 = v := by
    simpa only [zero_add,Nat.ModEq,Nat.mod_eq_of_lt lx,normalized] using hv u
  rw [← hc]
  change fiber i r x z ↔ Y (families i) z ≡ 3^depth i r*v [MOD 3^(depth i r+3)]
  constructor
  · rintro ⟨u,eu,h⟩
    rw [eu,cancel3]
    exact Eq.trans ((H u).mp h) (Nat.mod_eq_of_lt vlt).symm
  · intro h
    have D := h.of_dvd (pow_dvd_pow 3 (show depth i r ≤ depth i r+3 by omega))
    have dv : 3^depth i r ∣ Y (families i) z :=
      Nat.dvd_of_mod_eq_zero (Eq.trans D (Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)))
    obtain ⟨u,eu⟩ := dv
    rw [eu,cancel3] at h
    exact ⟨u,eu,(H u).mpr (Eq.trans h (Nat.mod_eq_of_lt vlt))⟩

def root (i : Fin 5) (r x : ℕ) := (progression i r x).choose

theorem root_lt (i : Fin 5) (r x : ℕ) : root i r x < modulus i r :=
  (progression i r x).choose_spec.1

theorem fiber_iff (i : Fin 5) (r z : ℕ) {x : ℕ} (hx : x < 27) :
    fiber i r x z ↔ z % modulus i r = root i r x :=
  (progression i r x).choose_spec.2 hx z

theorem disjoint {i : Fin 5} {r x y z : ℕ} (hx : fiber i r x z) (hy : fiber i r y z) :
    x = y := by
  obtain ⟨u,eu,h⟩ := hx
  obtain ⟨v,ev,k⟩ := hy
  have E := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^depth i r) (eu.symm.trans ev)
  subst v
  exact h.symm.trans k

theorem injective {i : Fin 5} {r x y : ℕ} (hx : x < 27) (hy : y < 27)
    (h : root i r x = root i r y) : x = y :=
  disjoint ((fiber_iff i r _ hx).mpr (Nat.mod_eq_of_lt (root_lt i r x)))
    ((fiber_iff i r _ hy).mpr ((Nat.mod_eq_of_lt (root_lt i r x)).trans h))

def digits : Finset ℕ := (Finset.range 27).filter fun x => ¬ 3 ∣ x
def holes : Finset ℕ := {4,10,13}
def classes (i : Fin 5) (r : ℕ) (s : Finset ℕ) := s.image (root i r)

theorem hole_unit : holes ⊆ digits := by decide +kernel

theorem count (i : Fin 5) (r : ℕ) {s : Finset ℕ} (hs : s ⊆ digits) :
    (classes i r s).card = s.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  exact injective (Finset.mem_range.mp (Finset.mem_filter.mp (hs hx)).1)
    (Finset.mem_range.mp (Finset.mem_filter.mp (hs hy)).1) h

theorem fraction (i : Fin 5) (r : ℕ) :
    (classes i r holes).card = 3 ∧ (classes i r digits).card = 18 ∧
    ((classes i r holes).card : ℚ) / (classes i r digits).card = 1/6 := by
  rw [count i r hole_unit,count i r (show digits ⊆ digits from fun _ h => h),
    show holes.card = 3 by decide +kernel,show digits.card = 18 by decide +kernel]
  norm_num

theorem owners (i : Fin 5) (r z : ℕ) {s : Finset ℕ} (hs : s ⊆ digits) :
    z % modulus i r ∈ classes i r s ↔
      ∃ u, ¬ 3 ∣ u ∧ Y (families i) z = 3^depth i r*u ∧ normalized i r u % 27 ∈ s := by
  rw [classes,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,eq⟩
    obtain ⟨lt,unit⟩ := Finset.mem_filter.mp (hs hx)
    obtain ⟨u,eu,hu⟩ := (fiber_iff i r z (Finset.mem_range.mp lt)).mpr eq.symm
    refine ⟨u,?_,eu,hu.symm ▸ hx⟩
    intro dv
    have dd : 3 ∣ normalized i r u := dvd_mul_of_dvd_right dv _
    apply unit
    rw [← hu,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)]
    exact Nat.mod_eq_zero_of_dvd dd
  · rintro ⟨u,_,eu,h⟩
    exact ⟨_,h,((fiber_iff i r z (Nat.mod_lt _ (by decide : 0 < 27))).mp ⟨u,eu,rfl⟩).symm⟩

theorem shell (i : Fin 5) (r z : ℕ) :
    z % modulus i r ∈ classes i r digits ↔
      ∃ u, ¬ 3 ∣ u ∧ Y (families i) z = 3^depth i r*u := by
  rw [owners i r z (show digits ⊆ digits from fun _ h => h)]
  constructor
  · rintro ⟨u,h,e,_⟩
    exact ⟨u,h,e⟩
  · rintro ⟨u,h,e⟩
    refine ⟨u,h,e,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩⟩
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)]
    exact fun bad => unit_mul h ((families i).base+r) (Nat.dvd_of_mod_eq_zero bad)

#print axioms fraction
#print axioms owners
#print axioms shell
end
end CollatzConjecture.BankDigitOwners
