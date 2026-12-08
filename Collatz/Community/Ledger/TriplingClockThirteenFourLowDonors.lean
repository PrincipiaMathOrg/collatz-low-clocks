import Collatz.Community.Ledger.TriplingClockTwentyOneShallowDonors

namespace CollatzConjecture.TriplingClockThirteenFourLowDonors
open TriplingClockTwentyOneShallowDonors

private structure Row where
  d : ℕ
  D : ℕ
  seed : ℕ
  low : DonorRoute
  high : DonorRoute

private def data (i : Fin 4) : Row := match i.val with
  | 0 => ⟨2, 4, 59569, ⟨⟨5302, 13122⟩, [], (15, 0)⟩, ⟨⟨4712, 11664⟩, [], (12, 0)⟩⟩
  | 1 => ⟨5, 7, 65315, ⟨⟨43543, 98304⟩, [], (5, 1)⟩, ⟨⟨34874, 78732⟩, [], (17, 0)⟩⟩
  | 2 => ⟨6, 8, 109153, ⟨⟨109153, 147456⟩, [], (6, 0)⟩, ⟨⟨174842, 236196⟩, [], (18, 0)⟩⟩
  | _ => ⟨7, 9, 129227, ⟨⟨258454, 294912⟩, [], (6, 0)⟩, ⟨⟨310495, 354294⟩, [], (20, 0)⟩⟩

private def base (r : Row) : EarlySignedAffine :=
  ⟨2^r.d*r.seed, 2^r.d*147456⟩

private def upper (r : Row) : EarlySignedAffine :=
  ⟨9*(base r).seed-1, 9*(base r).stride⟩

private def good (r : Row) : Prop :=
  0 < (base r).seed ∧ r.seed < 147456 ∧
  (3^r.D*r.seed)%16384=8193 ∧ Nat.gcd 16384 (3^r.D)=1 ∧
  (2^r.d*r.seed)%9=1 ∧ Nat.gcd 9 (2^r.d)=1 ∧
  checkDonorRoute (base r) (base r) 0 r.low = true ∧
  checkDonorRoute (base r) (upper r) 0 r.high = true

private instance (r : Row) : Decidable (good r) := by unfold good; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem rowsChecked : ∀ i : Fin 4, good (data i) := by decide +kernel

private theorem oneRow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (r : Row) (checked : good r) {u v : ℕ}
    (adm : (2^r.d*u)%9=1) (hv : Odd v) (physical : 3^r.D*u=1+8192*v)
    (below : TriplingAgreementBelowWith W P (2^r.d*u)) :
    P (2^r.d*u) ↔ P (9*(2^r.d*u)-1) := by
  obtain ⟨pos,small,r₂,g₂,r₃,g₃,lo,hi⟩ := checked
  have h₂ : 3^r.D*u ≡ 3^r.D*r.seed [MOD 16384] := by
    change (3^r.D*u)%16384=(3^r.D*r.seed)%16384
    rw [physical,r₂]
    obtain ⟨z,hz⟩ := hv
    omega
  have h₃ : 2^r.d*u ≡ 2^r.d*r.seed [MOD 9] := adm.trans r₃.symm
  have hu₂ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<16384) h₂
  have hu₃ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<9) h₃
  rw [g₂,Nat.div_one] at hu₂
  rw [g₃,Nat.div_one] at hu₃
  have hu := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 16384 9)).mp ⟨hu₂,hu₃⟩
  change u%147456=r.seed%147456 at hu
  rw [Nat.mod_eq_of_lt small] at hu
  let j := u/147456
  have form : r.seed+147456*j = u := by
    dsimp [j]
    rw [←hu,Nat.mod_add_div]
  have hb : (base r).value j = 2^r.d*u := by
    change 2^r.d*r.seed+(2^r.d*147456)*j=2^r.d*u
    rw [Nat.mul_assoc,←Nat.mul_add,form]
  have he : (upper r).value j = 9*(base r).value j-1 := by
    change 9*(base r).seed-1+(9*(base r).stride)*j =
      9*((base r).seed+(base r).stride*j)-1
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  have answer := triplingAffineIntervalDonor38PairAtParent hp hw lo hi j hb.le below
  rw [he,hb] at answer
  exact answer

/-- Four clock-13 profiles under the original induction rank, for every admitted cofactor. -/
theorem fourLowProfiles {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ}
    (row : (d=2 ∧ D=4) ∨ (d=5 ∧ D=7) ∨ (d=6 ∧ D=8) ∨ (d=7 ∧ D=9))
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+8192*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact oneRow hp hw (data 0) (rowsChecked 0) adm hv physical below
  · exact oneRow hp hw (data 1) (rowsChecked 1) adm hv physical below
  · exact oneRow hp hw (data 2) (rowsChecked 2) adm hv physical below
  · exact oneRow hp hw (data 3) (rowsChecked 3) adm hv physical below

#print axioms fourLowProfiles
end CollatzConjecture.TriplingClockThirteenFourLowDonors
