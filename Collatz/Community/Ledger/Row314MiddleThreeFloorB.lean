import Collatz.Community.Ledger.Row314MiddleThreeFloor

/-! # Family B: a three-Floor-gate path on `B = 29212653505692466 + 2^466·3^8 z`

Source: findings n-2b9ccfeae2 (@mali), family B; the companion of `Row314MiddleThreeFloor`
(family A). For every `z`, with
`B  = 29212653505692466 + 2^466·3^8 z`, `C1 = 50456678194 + 2^296·3^115 z`,
`C2 = 3593431470898 + 2^393·3^54 z`, `C3 = 7613520859954 + 2^467·3^3 z` and `U x = 9x − 1`:

1. `T^466 B = T^296 C1 = 2 + 3^268 z`;
2. `T^150 (U C1) = T^247 (U C2) = 2 + 2^146·3^184 z`;
3. `T^163 C2 = T^237 (U C3) = 2 + 2^230·3^126 z`;
4. `T^131 C3 = T^130 (U B) = 2 + 2^336·3^56 z`;
5. the gate decompositions `C1 = 31129325362 + 19327352832 (1 + 2^265·3^113 z)`,
   `C2 = 810292663090 + 463856467968 (6 + 2^359·3^51 z)`,
   `C3 = 655673840434 + 463856467968 (15 + 2^433 z)` (DirectSupport gates 0, 4, 6);
6. `0 < Ci < B` and `Ci ≡ 1 (mod 9)`;
7. `three_helpers`: for every shortcut-invariant `P` and every `W` with `W Ci < W B`,
   `TriplingAgreementBelowWith W P B → (P B ↔ P (9B − 1))`.

Path: `B ~ C1 | U C1 ~ U C2 | C2 ~ U C3 | C3 ~ U B` (gate 1 forwards, gates 2 and 3 backwards).
-/

namespace CollatzConjecture.Row314MiddleThreeFloorB
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoints_labels mod_val endpoint_value upper_value from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

def caller : Form := ⟨29212653505692466, 2^466*3^8⟩
def first : Form := ⟨50456678194, 2^296*3^115⟩
def second : Form := ⟨3593431470898, 2^393*3^54⟩
def third : Form := ⟨7613520859954, 2^467*3^3⟩

/-- The caller and the three helpers as functions of `z`. -/
def B (z : ℕ) : ℕ := 29212653505692466 + 2^466*3^8*z
def C1 (z : ℕ) : ℕ := 50456678194 + 2^296*3^115*z
def C2 (z : ℕ) : ℕ := 3593431470898 + 2^393*3^54*z
def C3 (z : ℕ) : ℕ := 7613520859954 + 2^467*3^3*z

theorem B_eq (z : ℕ) : B z = value caller z := rfl
theorem C1_eq (z : ℕ) : C1 z = value first z := rfl
theorem C2_eq (z : ℕ) : C2 z = value second z := rfl
theorem C3_eq (z : ℕ) : C3 z = value third z := rfl

private theorem e1a : endpoint caller 466 = ⟨2, 3^268⟩ := by decide +kernel
private theorem e1b : endpoint first 296 = ⟨2, 3^268⟩ := by decide +kernel
private theorem e2a : endpoint (upper first) 150 = ⟨2, 2^146*3^184⟩ := by decide +kernel
private theorem e2b : endpoint (upper second) 247 = ⟨2, 2^146*3^184⟩ := by decide +kernel
private theorem e3a : endpoint second 163 = ⟨2, 2^230*3^126⟩ := by decide +kernel
private theorem e3b : endpoint (upper third) 237 = ⟨2, 2^230*3^126⟩ := by decide +kernel
private theorem e4a : endpoint third 131 = ⟨2, 2^336*3^56⟩ := by decide +kernel
private theorem e4b : endpoint (upper caller) 130 = ⟨2, 2^336*3^56⟩ := by decide +kernel

/-- (1) `T^466 B = T^296 C1 = 2 + 3^268 z`. -/
theorem join1 (z : ℕ) :
    shortcutStep^[466] (B z) = 2 + 3^268*z ∧ shortcutStep^[296] (C1 z) = 2 + 3^268*z := by
  constructor
  · rw [B_eq, endpoint_value _ _ _ (by decide +kernel), e1a]; rfl
  · rw [C1_eq, endpoint_value _ _ _ (by decide +kernel), e1b]; rfl

/-- (2) `T^150 (9 C1 − 1) = T^247 (9 C2 − 1) = 2 + 2^146·3^184 z`. -/
theorem join2 (z : ℕ) :
    shortcutStep^[150] (9 * C1 z - 1) = 2 + 2^146*3^184*z ∧
      shortcutStep^[247] (9 * C2 z - 1) = 2 + 2^146*3^184*z := by
  constructor
  · rw [C1_eq, ← upper_value first z (by decide), endpoint_value _ _ _ (by decide +kernel), e2a]
    rfl
  · rw [C2_eq, ← upper_value second z (by decide), endpoint_value _ _ _ (by decide +kernel), e2b]
    rfl

/-- (3) `T^163 C2 = T^237 (9 C3 − 1) = 2 + 2^230·3^126 z`. -/
theorem join3 (z : ℕ) :
    shortcutStep^[163] (C2 z) = 2 + 2^230*3^126*z ∧
      shortcutStep^[237] (9 * C3 z - 1) = 2 + 2^230*3^126*z := by
  constructor
  · rw [C2_eq, endpoint_value _ _ _ (by decide +kernel), e3a]; rfl
  · rw [C3_eq, ← upper_value third z (by decide), endpoint_value _ _ _ (by decide +kernel), e3b]
    rfl

/-- (4) `T^131 C3 = T^130 (9 B − 1) = 2 + 2^336·3^56 z`. -/
theorem join4 (z : ℕ) :
    shortcutStep^[131] (C3 z) = 2 + 2^336*3^56*z ∧
      shortcutStep^[130] (9 * B z - 1) = 2 + 2^336*3^56*z := by
  constructor
  · rw [C3_eq, endpoint_value _ _ _ (by decide +kernel), e4a]; rfl
  · rw [B_eq, ← upper_value caller z (by decide), endpoint_value _ _ _ (by decide +kernel), e4b]
    rfl

/-- (5) The DirectSupport gate decompositions of the three helpers (gates 0, 4, 6). -/
theorem gates (z : ℕ) :
    C1 z = 31129325362 + 19327352832*(1 + 2^265*3^113*z) ∧
    C2 z = 810292663090 + 463856467968*(6 + 2^359*3^51*z) ∧
    C3 z = 655673840434 + 463856467968*(15 + 2^433*z) := by
  have s1 : (2:ℕ)^296*3^115 = 19327352832*(2^265*3^113) := by norm_num
  have s2 : (2:ℕ)^393*3^54 = 463856467968*(2^359*3^51) := by norm_num
  have s3 : (2:ℕ)^467*3^3 = 463856467968*2^433 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold C1; rw [s1, Nat.mul_assoc]; generalize 2^265*3^113*z = X; omega
  · unfold C2; rw [s2, Nat.mul_assoc]; generalize 2^359*3^51*z = X; omega
  · unfold C3; rw [s3, Nat.mul_assoc]; generalize 2^433*z = X; omega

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
  have b0 := (endpoints_labels inv (f:=caller) (j:=466) (k:=z) (by decide) (by decide +kernel)).1
  have a1 := (endpoints_labels inv (f:=first) (j:=296) (k:=z) (by decide) (by decide +kernel)).1
  have b1 := (endpoints_labels inv (f:=first) (j:=150) (k:=z) (by decide) (by decide +kernel)).2
  have a2 := (endpoints_labels inv (f:=second) (j:=247) (k:=z) (by decide) (by decide +kernel)).2
  have b2 := (endpoints_labels inv (f:=second) (j:=163) (k:=z) (by decide) (by decide +kernel)).1
  have a3 := (endpoints_labels inv (f:=third) (j:=237) (k:=z) (by decide) (by decide +kernel)).2
  have b3 := (endpoints_labels inv (f:=third) (j:=131) (k:=z) (by decide) (by decide +kernel)).1
  have a0 := (endpoints_labels inv (f:=caller) (j:=130) (k:=z) (by decide) (by decide +kernel)).2
  have j1 : endpoint caller 466 = endpoint first 296 := e1a.trans e1b.symm
  have j2 : endpoint (upper first) 150 = endpoint (upper second) 247 := e2a.trans e2b.symm
  have j3 : endpoint second 163 = endpoint (upper third) 237 := e3a.trans e3b.symm
  have j4 : endpoint third 131 = endpoint (upper caller) 130 := e4a.trans e4b.symm
  rw [j1] at b0
  rw [j2] at b1
  rw [j3] at b2
  rw [j4] at b3
  calc
    P (value caller z) ↔ P (value (endpoint first 296) z) := b0
    _ ↔ P (value first z) := a1.symm
    _ ↔ P (9*value first z-1) := q1
    _ ↔ P (value (endpoint (upper second) 247) z) := b1
    _ ↔ P (9*value second z-1) := a2.symm
    _ ↔ P (value second z) := q2.symm
    _ ↔ P (value (endpoint (upper third) 237) z) := b2
    _ ↔ P (9*value third z-1) := a3.symm
    _ ↔ P (value third z) := q3.symm
    _ ↔ P (value (endpoint (upper caller) 130) z) := b3
    _ ↔ P (9*value caller z-1) := a0.symm

end CollatzConjecture.Row314MiddleThreeFloorB
