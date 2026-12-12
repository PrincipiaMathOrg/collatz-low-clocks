import Collatz.Community.Ledger.TriplingProfile214CompensatedReceiver


namespace CollatzConjecture.TriplingProfile214CompensatedReceiver

theorem achain_closed (k x : Nat) : 3 * achain k x + 1 = 4 ^ k * (3 * x + 1) := by
  induction k with
  | zero => simp [achain]
  | succ k ih =>
    simp only [achain, pow_succ]
    nlinarith only [ih]

theorem b14_chain_coordinate (A v : Nat) (height : v + 1 = 3 * A) :
    achain 6 (2 * v + 1) + 2731 = 24576 * A := by
  have hc := achain_closed 6 (2 * v + 1)
  norm_num only [Nat.reducePow] at hc
  nlinarith only [hc, height]

def b14Residue : Nat :=
  1369612292569437831730936072641468738505804661755442664829936

def b14BaseY : Nat := 24576 * b14Residue - 2731

theorem b14_residue_base : b14BaseY + 2731 = 24576 * b14Residue := by decide

theorem b14_residue_base_divisible : (3 ^ 64 * 3 ^ 64) ∣ blockD * b14BaseY + blockE := by
  decide

theorem b14_residue_divisor (A v : Nat) (height : v + 1 = 3 * A)
    (residue : A % 3 ^ 127 = b14Residue) :
    (3 ^ 64 * 3 ^ 64) ∣ blockD * achain 6 (2 * v + 1) + blockE := by
  let t := A / 3 ^ 127
  have hA : A = b14Residue + 3 ^ 127 * t := by
    calc
      A = A % 3 ^ 127 + 3 ^ 127 * (A / 3 ^ 127) := (Nat.mod_add_div A (3 ^ 127)).symm
      _ = b14Residue + 3 ^ 127 * t := by rw [residue]
  have hy := b14_chain_coordinate A v height
  have hybase := b14_residue_base
  have he : achain 6 (2 * v + 1) = b14BaseY + (24576 * 3 ^ 127) * t := by
    nlinarith only [hy, hybase, hA]
  rw [he, Nat.mul_add, Nat.add_assoc, Nat.add_comm _ blockE, ← Nat.add_assoc]
  apply dvd_add b14_residue_base_divisible
  have hfactor : (24576 : Nat) * 3 ^ 127 = (3 ^ 64 * 3 ^ 64) * 8192 := by decide
  rw [hfactor]
  refine ⟨blockD * 8192 * t, ?_⟩
  ring

#print axioms b14_residue_divisor

end CollatzConjecture.TriplingProfile214CompensatedReceiver


namespace CollatzConjecture.TriplingProfile214CompensatedReceiver

theorem invariant_receiver_of_residue {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k q w : Nat) (hw : 0 < w)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V P (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 1)
    (residue : (2 ^ (120 + q) * w) % 3 ^ 127 = b14Residue) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  have height : (1458 * k + 101) + 1 = 3 * (2 ^ (120 + q) * w) := by
    nlinarith only [profile]
  exact invariant_receiver hp k q w hw dominated atParent below profile mark
    (b14_residue_divisor _ _ height residue)

theorem canonical_receiver_of_residue {V : Nat → Nat} (k q w : Nat) (hw : 0 < w)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V ReachesOne (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 1)
    (residue : (2 ^ (120 + q) * w) % 3 ^ 127 = b14Residue) :
    ReachesOne (144 * k + 10) ↔ ReachesOne (1296 * k + 89) :=
  invariant_receiver_of_residue reachesOne_invariant k q w hw dominated atParent below profile mark residue

#print axioms invariant_receiver_of_residue
#print axioms canonical_receiver_of_residue

end CollatzConjecture.TriplingProfile214CompensatedReceiver
