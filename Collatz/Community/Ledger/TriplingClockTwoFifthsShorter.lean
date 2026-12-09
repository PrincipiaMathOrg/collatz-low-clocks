import Collatz.Ledger.TriplingRationalFiveCycle

/-! A shorter comparison on the clock-two family in A. Shakov's
TriplingClockTwoObstructionTail. The helper 622+104976k has ordinary
weight throughout this family. Two ordinary meetings suffice. -/
namespace CollatzConjecture.TriplingClockTwoFifthsShorter
open Function
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem follow {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y t : ℕ} (eqn : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem source_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {seed scale count time out : ℕ} (j : ℕ)
    (endpoint : shortcutStep^[time] seed=out) (grade : shortcutSlope time seed=3^count) :
    P (seed+2^time*scale*j) ↔ P (out+3^count*scale*j) := by
  apply follow hp (t:=time)
  rw [mul_assoc (2^time), shortcutIterate_add_pow, endpoint,grade,mul_assoc]

/-- Two earlier ordinary meetings pay the parent for every k. The two
helpers have ordinary weight throughout this progression. -/
theorem parent_of_two_comparisons {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W) {k : ℕ}
    (left : P (3329+559872*k) ↔ P (622+104976*k))
    (right : P (3*(3329+559872*k)-4) ↔ P (9*(622+104976*k)-1))
    (below : TriplingAgreementBelowWith W P (1972+331776*k)) :
    P (1972+331776*k) ↔ P (9*(1972+331776*k)-1) := by
  let b := 1972+331776*k
  let c := 370+62208*k
  let d := 622+104976*k
  let y := 3329+559872*k
  have pay {a : ℕ} (pos : 0<a) (admitGate : a%9=1) (light : W a≤a) (lt : a<b) :=
    below a pos admitGate (light.trans_lt (lt.trans_le ((extendedTriplingWeight_ge b).trans (hw.1 b))))
  have cheap₁ : W c≤c := by
    dsimp only [c]
    clear * - hw k
    apply hw.2.2
    · unfold extendedTriplingWeight; split_ifs <;> omega
    · exact .inl (by omega)
    · omega
  have cheap₂ : W d≤d := by
    dsimp only [d]
    clear * - hw k
    apply hw.2.2
    · unfold extendedTriplingWeight; split_ifs <;> omega
    · exact .inl (by omega)
    · omega
  have base := pay (a:=c) (by dsimp [c]; omega) (by dsimp [c]; omega) cheap₁ (by dsimp [c,b]; omega)
  have extra := pay (a:=d) (by dsimp [d]; omega) (by dsimp [d]; omega) cheap₂ (by dsimp [d,b]; omega)
  rw [show 9*c-1=y by dsimp [c,y]; omega] at base
  have lower : P b ↔ P c := by
    simpa [b,c] using
      (source_label hp (seed:=1972) (scale:=20736) (time:=4) (count:=1) (out:=370) k (by decide) (by decide))
  have upper : P (9*b-1) ↔ P (3*y-4) := by
    have h := source_label hp (seed:=17747) (scale:=186624) (time:=4) (count:=2) (out:=9983) k
      (by decide) (by decide)
    convert h using 2 <;> dsimp only [b,y] <;> clear * - k <;> omega
  exact lower.trans (base.trans (left.trans (extra.trans (right.symm.trans upper.symm))))

/-- The parent on the entire indicated progression satisfies its original
ranked comparison. Equivalently, k occupies one class modulo 2^18. -/
theorem parent_at_twenty_six {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {k : ℕ} (guard : 2^26 ∣ 14848+2799360*k)
    (below : TriplingAgreementBelowWith W P (1972+331776*k)) :
    P (1972+331776*k) ↔ P (9*(1972+331776*k)-1) := by
  let r := 12394
  have hk : Nat.ModEq (2^18) (10935*k+58) 0 := by
    obtain ⟨j,hj⟩ := guard
    exact Nat.modEq_zero_iff_dvd.mpr ⟨j,by omega⟩
  have hr : Nat.ModEq (2^18) (10935*r+58) 0 := by decide
  have hres := (Nat.ModEq.add_right_cancel' 58 (hk.trans hr.symm)).cancel_left_of_coprime
    (by decide : Nat.Coprime (2^18) 10935)
  let j := k/2^18
  have eqn : k=r+2^18*j := by
    change k % (2^18) = r % (2^18) at hres
    dsimp [r] at hres ⊢; dsimp [j]; omega
  let y := 3329+559872*k
  let d := 622+104976*k
  have left : P (y) ↔ P (308750762+6530347008*j) := by
    have h := source_label hp (seed:=6939056897) (scale:=8957952) (time:=14) (count:=6) (out:=308750762) j
      (by decide) (by decide)
    convert h using 2
    dsimp only [y,d]
    clear * - eqn
    dsimp [r] at eqn
    omega
  have lowgate : P (d) ↔ P (308750762+6530347008*j) := by
    have h := source_label hp (seed:=1301073166) (scale:=26873856) (time:=10) (count:=5) (out:=308750762) j
      (by decide) (by decide)
    convert h using 2
    dsimp only [y,d]
    clear * - eqn
    dsimp [r] at eqn
    omega
  have right : P (3*y-4) ↔ P (4451031182+94143178827*j) := by
    have h := source_label hp (seed:=20817170687) (scale:=6561) (time:=26) (count:=15) (out:=4451031182) j
      (by decide) (by decide)
    convert h using 2
    dsimp only [y,d]
    clear * - eqn
    dsimp [r] at eqn
    omega
  have upgate : P (9*d-1) ↔ P (4451031182+94143178827*j) := by
    have h := source_label hp (seed:=11709658493) (scale:=59049) (time:=22) (count:=13) (out:=4451031182) j
      (by decide) (by decide)
    convert h using 2
    dsimp only [y,d]
    clear * - eqn
    dsimp [r] at eqn
    omega
  exact parent_of_two_comparisons hp hw (left.trans lowgate.symm) (right.trans upgate.symm) below

#print axioms parent_of_two_comparisons
#print axioms parent_at_twenty_six
end CollatzConjecture.TriplingClockTwoFifthsShorter
