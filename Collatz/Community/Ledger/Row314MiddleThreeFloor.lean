import Collatz.Community.Ledger.Row314AssignedThreeFloor

/-! # A three-Floor-gate path on the Middle companion-five progression `B = 28835599639124530 + 2^466·3^8 z`

Source: findings n-2b9ccfeae2 (@mali). For every `z`, with
`B  = 28835599639124530 + 2^466·3^8 z`, `C1 = 50456678194 + 2^451·3^2 z`,
`C2 = 3593431470898 + 2^458·3^13 z`, `C3 = 159251309362 + 2^401·3^49 z` and `U x = 9x − 1`:

1. `T^137 B = T^122 (U C1) = 2 + 2^329·3^57 z`;
2. `T^206 C1 = T^213 C2 = 2 + 2^245·3^110 z`;
3. `T^247 (U C2) = T^190 C3 = 2 + 2^211·3^143 z`;
4. `T^401 (U C3) = T^466 (U B) = 2 + 3^268 z`;
5. the gate decompositions `C1 = 31129325362 + 19327352832 (1 + 2^420 z)`,
   `C2 = 810292663090 + 463856467968 (6 + 2^424·3^10 z)`,
   `C3 = 14296163122 + 9663676416 (15 + 2^371·3^47 z)` (DirectSupport gates 0, 4, 5);
6. `0 < Ci < B` and `Ci ≡ 1 (mod 9)`;
7. `three_helpers`: for every shortcut-invariant `P` and every `W` with `W Ci < W B`,
   `TriplingAgreementBelowWith W P B → (P B ↔ P (9B − 1))`.

The joins are proved on affine forms, in the style of `Row314AssignedThreeFloor.three_helpers`.
-/

namespace CollatzConjecture.Row314MiddleThreeFloor
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoints_labels mod_val endpoint_value upper_value from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

def caller : Form := ⟨28835599639124530, 2^466*3^8⟩
def first : Form := ⟨50456678194, 2^451*3^2⟩
def second : Form := ⟨3593431470898, 2^458*3^13⟩
def third : Form := ⟨159251309362, 2^401*3^49⟩

/-- The caller and the three helpers as functions of `z`. -/
def B (z : ℕ) : ℕ := 28835599639124530 + 2^466*3^8*z
def C1 (z : ℕ) : ℕ := 50456678194 + 2^451*3^2*z
def C2 (z : ℕ) : ℕ := 3593431470898 + 2^458*3^13*z
def C3 (z : ℕ) : ℕ := 159251309362 + 2^401*3^49*z

theorem B_eq (z : ℕ) : B z = value caller z := rfl
theorem C1_eq (z : ℕ) : C1 z = value first z := rfl
theorem C2_eq (z : ℕ) : C2 z = value second z := rfl
theorem C3_eq (z : ℕ) : C3 z = value third z := rfl

private theorem e1a : endpoint caller 137 = ⟨2, 2^329*3^57⟩ := by decide +kernel
private theorem e1b : endpoint (upper first) 122 = ⟨2, 2^329*3^57⟩ := by decide +kernel
private theorem e2a : endpoint first 206 = ⟨2, 2^245*3^110⟩ := by decide +kernel
private theorem e2b : endpoint second 213 = ⟨2, 2^245*3^110⟩ := by decide +kernel
private theorem e3a : endpoint (upper second) 247 = ⟨2, 2^211*3^143⟩ := by decide +kernel
private theorem e3b : endpoint third 190 = ⟨2, 2^211*3^143⟩ := by decide +kernel
private theorem e4a : endpoint (upper third) 401 = ⟨2, 3^268⟩ := by decide +kernel
private theorem e4b : endpoint (upper caller) 466 = ⟨2, 3^268⟩ := by decide +kernel

/-- (1) `T^137 B = T^122 (9 C1 − 1) = 2 + 2^329·3^57 z`. -/
theorem join1 (z : ℕ) :
    shortcutStep^[137] (B z) = 2 + 2^329*3^57*z ∧
      shortcutStep^[122] (9 * C1 z - 1) = 2 + 2^329*3^57*z := by
  constructor
  · rw [B_eq, endpoint_value _ _ _ (by decide +kernel), e1a]; rfl
  · rw [C1_eq, ← upper_value first z (by decide), endpoint_value _ _ _ (by decide +kernel), e1b]
    rfl

/-- (2) `T^206 C1 = T^213 C2 = 2 + 2^245·3^110 z`. -/
theorem join2 (z : ℕ) :
    shortcutStep^[206] (C1 z) = 2 + 2^245*3^110*z ∧
      shortcutStep^[213] (C2 z) = 2 + 2^245*3^110*z := by
  constructor
  · rw [C1_eq, endpoint_value _ _ _ (by decide +kernel), e2a]; rfl
  · rw [C2_eq, endpoint_value _ _ _ (by decide +kernel), e2b]; rfl

/-- (3) `T^247 (9 C2 − 1) = T^190 C3 = 2 + 2^211·3^143 z`. -/
theorem join3 (z : ℕ) :
    shortcutStep^[247] (9 * C2 z - 1) = 2 + 2^211*3^143*z ∧
      shortcutStep^[190] (C3 z) = 2 + 2^211*3^143*z := by
  constructor
  · rw [C2_eq, ← upper_value second z (by decide), endpoint_value _ _ _ (by decide +kernel), e3a]
    rfl
  · rw [C3_eq, endpoint_value _ _ _ (by decide +kernel), e3b]; rfl

/-- (4) `T^401 (9 C3 − 1) = T^466 (9 B − 1) = 2 + 3^268 z`. -/
theorem join4 (z : ℕ) :
    shortcutStep^[401] (9 * C3 z - 1) = 2 + 3^268*z ∧
      shortcutStep^[466] (9 * B z - 1) = 2 + 3^268*z := by
  constructor
  · rw [C3_eq, ← upper_value third z (by decide), endpoint_value _ _ _ (by decide +kernel), e4a]
    rfl
  · rw [B_eq, ← upper_value caller z (by decide), endpoint_value _ _ _ (by decide +kernel), e4b]
    rfl

/-- (5) The DirectSupport gate decompositions of the three helpers (gates 0, 4, 5). -/
theorem gates (z : ℕ) :
    C1 z = 31129325362 + 19327352832*(1 + 2^420*z) ∧
    C2 z = 810292663090 + 463856467968*(6 + 2^424*3^10*z) ∧
    C3 z = 14296163122 + 9663676416*(15 + 2^371*3^47*z) := by
  have s1 : (2:ℕ)^451*3^2 = 19327352832*2^420 := by norm_num
  have s2 : (2:ℕ)^458*3^13 = 463856467968*(2^424*3^10) := by norm_num
  have s3 : (2:ℕ)^401*3^49 = 9663676416*(2^371*3^47) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold C1; rw [s1, Nat.mul_assoc]; generalize 2^420*z = X; omega
  · unfold C2; rw [s2, Nat.mul_assoc]; generalize 2^424*3^10*z = X; omega
  · unfold C3; rw [s3, Nat.mul_assoc]; generalize 2^371*3^47*z = X; omega

private theorem smaller {f : Form} (head : f.constant < caller.constant)
    (rate : f.slope ≤ caller.slope) (z : ℕ) : value f z < value caller z :=
  Nat.add_lt_add_of_lt_of_le head (Nat.mul_le_mul_right z rate)

/-- (6) Each helper is positive, smaller than the caller, and `≡ 1 (mod 9)`. -/
theorem helpers_small (z : ℕ) :
    (0 < C1 z ∧ C1 z < B z ∧ C1 z % 9 = 1) ∧
    (0 < C2 z ∧ C2 z < B z ∧ C2 z % 9 = 1) ∧
    (0 < C3 z ∧ C3 z < B z ∧ C3 z % 9 = 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold C1; omega
  · exact smaller (f := first) (by decide) (by decide +kernel) z
  · exact mod_val first z 9 1 (by decide) (by decide +kernel)
  · unfold C2; omega
  · exact smaller (f := second) (by decide) (by decide +kernel) z
  · exact mod_val second z 9 1 (by decide) (by decide +kernel)
  · unfold C3; omega
  · exact smaller (f := third) (by decide) (by decide +kernel) z
  · exact mod_val third z 9 1 (by decide) (by decide +kernel)

/-- (7) Three cheaper helpers pay the caller: for every shortcut-invariant `P` and every rank `W`
with `W Ci < W B`, agreement below `B` gives `P B ↔ P (9B − 1)`. -/
theorem three_helpers {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) (w1 : W (C1 z) < W (B z)) (w2 : W (C2 z) < W (B z)) (w3 : W (C3 z) < W (B z))
    (below : TriplingAgreementBelowWith W P (B z)) : P (B z) ↔ P (9 * B z - 1) := by
  obtain ⟨⟨p1, -, m1⟩, ⟨p2, -, m2⟩, ⟨p3, -, m3⟩⟩ := helpers_small z
  have q1 : P (value first z) ↔ P (9 * value first z - 1) := below _ p1 m1 w1
  have q2 : P (value second z) ↔ P (9 * value second z - 1) := below _ p2 m2 w2
  have q3 : P (value third z) ↔ P (9 * value third z - 1) := below _ p3 m3 w3
  change P (value caller z) ↔ P (9 * value caller z - 1)
  have b0 := (endpoints_labels inv (f:=caller) (j:=137) (k:=z) (by decide) (by decide +kernel)).1
  have a1 := (endpoints_labels inv (f:=first) (j:=122) (k:=z) (by decide) (by decide +kernel)).2
  have b1 := (endpoints_labels inv (f:=first) (j:=206) (k:=z) (by decide) (by decide +kernel)).1
  have a2 := (endpoints_labels inv (f:=second) (j:=213) (k:=z) (by decide) (by decide +kernel)).1
  have b2 := (endpoints_labels inv (f:=second) (j:=247) (k:=z) (by decide) (by decide +kernel)).2
  have a3 := (endpoints_labels inv (f:=third) (j:=190) (k:=z) (by decide) (by decide +kernel)).1
  have b3 := (endpoints_labels inv (f:=third) (j:=401) (k:=z) (by decide) (by decide +kernel)).2
  have a0 := (endpoints_labels inv (f:=caller) (j:=466) (k:=z) (by decide) (by decide +kernel)).2
  have j1 : endpoint caller 137 = endpoint (upper first) 122 := e1a.trans e1b.symm
  have j2 : endpoint first 206 = endpoint second 213 := e2a.trans e2b.symm
  have j3 : endpoint (upper second) 247 = endpoint third 190 := e3a.trans e3b.symm
  have j4 : endpoint (upper third) 401 = endpoint (upper caller) 466 := e4a.trans e4b.symm
  rw [j1] at b0
  rw [j2] at b1
  rw [j3] at b2
  rw [j4] at b3
  calc
    P (value caller z) ↔ P (value (endpoint (upper first) 122) z) := b0
    _ ↔ P (9*value first z-1) := a1.symm
    _ ↔ P (value first z) := q1.symm
    _ ↔ P (value (endpoint second 213) z) := b1
    _ ↔ P (value second z) := a2.symm
    _ ↔ P (9*value second z-1) := q2
    _ ↔ P (value (endpoint third 190) z) := b2
    _ ↔ P (value third z) := a3.symm
    _ ↔ P (9*value third z-1) := q3
    _ ↔ P (value (endpoint (upper caller) 466) z) := b3
    _ ↔ P (9*value caller z-1) := a0.symm

#print axioms join1
#print axioms join2
#print axioms join3
#print axioms join4
#print axioms gates
#print axioms helpers_small
#print axioms three_helpers

end CollatzConjecture.Row314MiddleThreeFloor
