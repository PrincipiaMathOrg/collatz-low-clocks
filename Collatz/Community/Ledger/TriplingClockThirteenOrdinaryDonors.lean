import Collatz.Community.Ledger.TriplingClockTwentyOneShallowDonors

/-!
# Six physical profiles at upper clock 13
Each arm meets an ordinary ancestor whose value times 38 is strictly below
the parent. The physical parametrization follows the clock-21 progression
argument. The clock-13 donor pairs were computed separately.
-/
namespace CollatzConjecture.TriplingClockThirteenOrdinaryDonors
open TriplingClockTwentyOneShallowDonors

private structure Row where
  depth : ℕ
  phase : ℕ
  seed : ℕ
  left : DonorRoute
  right : DonorRoute

private def row (i : Fin 6) : Row := match i.val with
  | 0 => ⟨1, 4, 125105, ⟨⟨5567, 6561⟩, [], (15, 0)⟩, ⟨⟨4948, 5832⟩, [], (12, 0)⟩⟩
  | 1 => ⟨2, 5, 63547, ⟨⟨5655, 13122⟩, [], (16, 1)⟩, ⟨⟨3770, 8748⟩, [], (14, 0)⟩⟩
  | 2 => ⟨3, 5, 30779, ⟨⟨4109, 19683⟩, [], (17, 0)⟩, ⟨⟨3652, 17496⟩, [], (14, 0)⟩⟩
  | 3 => ⟨3, 6, 130409, ⟨⟨17408, 19683⟩, [], (17, 0)⟩, ⟨⟨23210, 26244⟩, [], (15, 0)⟩⟩
  | 4 => ⟨6, 9, 112843, ⟨⟨112843, 147456⟩, [], (6, 0)⟩, ⟨⟨169263, 221184⟩, [], (18, 11)⟩⟩
  | _ => ⟨8, 10, 114073, ⟨⟨456292, 589824⟩, [], (6, 0)⟩, ⟨⟨730891, 944784⟩, [], (20, 2)⟩⟩

private def base (i : Fin 6) : EarlySignedAffine :=
  ⟨2^(row i).depth*(row i).seed, 2^(row i).depth*147456⟩
private def upper (i : Fin 6) : EarlySignedAffine :=
  ⟨9*(base i).seed-1, 9*(base i).stride⟩
private def good (i : Fin 6) : Prop :=
  let r := row i
  0<r.seed ∧ r.seed<147456 ∧ (3^r.phase*r.seed)%16384=8193 ∧
  Nat.gcd 16384 (3^r.phase)=1 ∧ (2^r.depth*r.seed)%9=1 ∧ Nat.gcd 9 (2^r.depth)=1 ∧
  checkDonorRoute (base i) (base i) 0 r.left=true ∧
  checkDonorRoute (base i) (upper i) 0 r.right=true
private instance (i : Fin 6) : Decidable (good i) := by unfold good; infer_instance
private theorem allRows : ∀ i : Fin 6, good i := by decide +kernel

/-- Six admitted profiles with ordinary donors for each arm. -/
theorem triplingClockThirteenSixOrdinaryDonorProfiles {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ}
    (profiles : (d=1 ∧ D=4) ∨ (d=2 ∧ D=5) ∨ (d=3 ∧ D=5) ∨ (d=3 ∧ D=6) ∨ (d=6 ∧ D=9) ∨ (d=8 ∧ D=10))
    (adm : (2^d*u)%9 = 1) (hv : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have select : ∃ i : Fin 6, (row i).depth=d ∧ (row i).phase=D := by
    rcases profiles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨0,rfl,rfl⟩
    · exact ⟨1,rfl,rfl⟩
    · exact ⟨2,rfl,rfl⟩
    · exact ⟨3,rfl,rfl⟩
    · exact ⟨4,rfl,rfl⟩
    · exact ⟨5,rfl,rfl⟩
  obtain ⟨i,hid,hiD⟩ := select
  obtain ⟨positive,small,r₂,g₂,r₉,g₉,left,right⟩ := allRows i
  rw [hiD] at r₂ g₂
  rw [hid] at r₉ g₉
  have h₂ : 3^D*u ≡ 3^D*(row i).seed [MOD 16384] := by
    change (3^D*u)%16384 = (3^D*(row i).seed)%16384
    rw [physical, r₂]
    obtain ⟨v',hv'⟩ := hv
    change (1+8192*v)%16384=8193
    omega
  have hu₂ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<16384) h₂
  rw [g₂, Nat.div_one] at hu₂
  have h₉ : 2^d*u ≡ 2^d*(row i).seed [MOD 9] := adm.trans r₉.symm
  have hu₉ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<9) h₉
  rw [g₉, Nat.div_one] at hu₉
  have congruence := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 9 16384)).mp ⟨hu₉,hu₂⟩
  change u%147456 = (row i).seed%147456 at congruence
  rw [Nat.mod_eq_of_lt small] at congruence
  have raw : (row i).seed + 147456*(u/147456) = u := by
    rw [← congruence, Nat.mod_add_div]
  have start : (base i).value (u/147456) = 2^d*u := by
    simp only [base, EarlySignedAffine.value, hid, Nat.mul_assoc, ← Nat.mul_add, raw]
  have basePositive : 0 < (base i).seed :=
    Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have finish : (upper i).value (u/147456) = 9*(2^d*u)-1 := by
    rw [← start]
    simp only [upper, EarlySignedAffine.value, Nat.mul_add, Nat.mul_assoc]
    omega
  have h := triplingAffineIntervalDonor38PairAtParent hp hw left right _ start.le below
  simpa only [start,finish] using h

#print axioms triplingClockThirteenSixOrdinaryDonorProfiles
end CollatzConjecture.TriplingClockThirteenOrdinaryDonors
