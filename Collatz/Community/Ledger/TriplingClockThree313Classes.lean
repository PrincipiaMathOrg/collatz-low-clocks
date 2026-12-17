import Collatz.Community.Ledger.TriplingClockTwoNine

/-! Exact proposed M9 successor obtained by charging the entire
clock-three (1,3) row. No interval certificate is asserted here. -/
namespace CollatzConjecture.TriplingClockThree313Classes

def marks : List (Nat × Nat) := TriplingClockTwoNine.marks ++ [(288,118)]

def profiles : List (Nat × Nat × Nat) :=
  TriplingClockTwoNine.profiles.filter (fun row => row != (3,1,3))

theorem profiles_eq : profiles =
  [(2,1,3),(2,1,4),(2,2,4),(2,2,5),(2,3,5),
   (3,0,3),(3,1,4),(3,2,5)] := by decide +kernel

def charged (n : Nat) : Bool := marks.any fun c => n % c.1 == c.2

theorem charged_eq (n : Nat) :
    charged n = (TriplingClockTwoNine.charged n || (n%288 == 118)) := by
  simp [charged,marks,TriplingClockTwoNine.charged]

theorem mem_profiles (g d D : Nat) :
    (g,d,D) ∈ profiles ↔
      (g,d,D) ∈ TriplingClockTwoNine.profiles ∧ (g,d,D) ≠ (3,1,3) := by
  simp [profiles]

/-- Among the actual nine physical rows, 118 mod 288 is exactly (3;1,3). -/
theorem residue_iff_index {g d D u v : Nat}
    (index : (g,d,D) ∈ TriplingClockTwoNine.profiles)
    (oddV : v%2=1) (admit : (2^d*u)%9=1)
    (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%288=118 ↔ (g,d,D)=(3,1,3) := by
  delta TriplingClockTwoNine.profiles at index
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at index
  rcases index with h|h|h|h|h|h|h|h|h
  all_goals rcases h with ⟨rfl,rfl,rfl⟩
  all_goals norm_num at shape admit ⊢
  all_goals omega

/-- Every physical cofactor, including all earlier exclusions and higher clocks.
This is a classification, not a proved interval. -/
theorem free_iff_profile {d D g u v : Nat} (oddU : u%2=1) (oddV : v%2=1)
    (admit : (2^d*u)%9=1) (hg : 2≤g) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) :
    charged (2^d*u)=false ↔ (g,d,D)∈profiles := by
  rw [charged_eq,Bool.or_eq_false_iff]
  have old := TriplingClockTwoNine.free_iff_profile oddU oddV admit hg phase shape
  rw [old,mem_profiles]
  constructor
  · rintro ⟨index,miss⟩
    refine ⟨index,?_⟩
    intro target
    have hit := (residue_iff_index index oddV admit shape).mpr target
    simp [hit] at miss
  · rintro ⟨index,miss⟩
    refine ⟨index,?_⟩
    apply Bool.eq_false_iff.mpr
    intro yes
    have hit : (2^d*u)%288=118 := by simpa using yes
    exact miss ((residue_iff_index index oddV admit shape).mp hit)

#print axioms residue_iff_index
#print axioms free_iff_profile
end CollatzConjecture.TriplingClockThree313Classes
