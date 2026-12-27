namespace CollatzConjecture.B27AxisOwnerExclusionCore

/-- Buyer axis from n-2d2050bbde. -/
def buyer (u : Nat) : Nat := 410005040914 + 782757789696 * u

/-- Unique primitive form (node 4244) meeting the buyer axis. -/
def primitive (z : Nat) : Nat := 304148242 + 322486272 * z

/-- Selected owner forced by pick_spec at that primitive. -/
def owner (v : Nat) : Nat := 141848660530 + 587068342272 * v

theorem primitive_meets_buyer (v : Nat) :
    primitive (15834 + 65536 * v) = buyer (6 + 27 * v) := by
  unfold primitive buyer; omega

theorem owner_of_header (v : Nat) :
    8448562 + 8957952 * (15834 + 65536 * v) = owner v := by
  unfold owner; omega

theorem owner_mod (v : Nat) : owner v % 63700992 = 50252338 := by
  unfold owner; omega

theorem modulus_factor : 63700992 = 2 ^ 18 * 3 ^ 5 := by decide

/-- A gate `(a, s)` misses every owner if the residues already differ
modulo `gcd s 63700992`. This is the reflected test used in
n-2d2050bbde over the Foot/JointCheap/Interior/Direct/image gate lists;
those finite catalogue checks remain explicit hypotheses here. -/
theorem gate_misses_owner {a s : Nat}
    (h : (a % Nat.gcd s 63700992) ≠ 50252338 % Nat.gcd s 63700992)
    (v : Nat) (t : Nat) : a + s * t ≠ owner v := by
  intro heq
  apply h
  have hg : Nat.gcd s 63700992 ∣ s := Nat.gcd_dvd_left s 63700992
  have hg2 : Nat.gcd s 63700992 ∣ 63700992 := Nat.gcd_dvd_right s 63700992
  have h1 : (a + s * t) % Nat.gcd s 63700992 = a % Nat.gcd s 63700992 := by
    obtain ⟨k, hk⟩ := hg
    have hst : s * t = Nat.gcd s 63700992 * (k * t) := by
      have hcong := congrArg (· * t) hk
      rwa [Nat.mul_assoc] at hcong
    rw [hst, Nat.add_mul_mod_self_left]
  have h2 : owner v % Nat.gcd s 63700992
      = 50252338 % Nat.gcd s 63700992 := by
    have := owner_mod v
    rw [← Nat.mod_mod_of_dvd (owner v) hg2, this]
  rw [← h1, heq, h2]

/-- The two image gates named in n-2d2050bbde miss every owner. -/
theorem image127_misses (v t : Nat) :
    (82 + 288 * 127) + (288 * 288) * t ≠ owner v :=
  gate_misses_owner (by decide) v t

theorem image1007_misses (v t : Nat) :
    (82 + 288 * 1007) + (288 * 1728) * t ≠ owner v :=
  gate_misses_owner (by decide) v t

/-- Conditional wrapper: if Keep on the owner would require hitting one
of the excluded gate families (the catalogue content of n-2d2050bbde,
kept explicit), and Tight would require Keep, then no Tight owner of
this form exists. Hence the buyer is unmarked at this owner, uniformly
in any Extra parameter the hypotheses are stated over. -/
theorem no_tight_owner {Keep Tight : Nat → Prop} {v : Nat}
    (hkeep : Keep (owner v) → False)
    (htight : Tight (owner v) → Keep (owner v)) :
    ¬ Tight (owner v) :=
  fun ht => hkeep (htight ht)

end CollatzConjecture.B27AxisOwnerExclusionCore
