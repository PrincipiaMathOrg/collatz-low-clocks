import Collatz.Community.Ledger.TriplingLowClockEighthClassification

namespace CollatzConjecture.TriplingLowClockFifthClassification
open TriplingLowClockRank TriplingLowClockFreeProfiles

private theorem depth_unique {a d u t : ℕ} (ou : Odd u) (ot : Odd t)
    (e : 2^d*u=2^a*t) : d=a := by
  have no_lt {i j x y : ℕ} (o : Odd x) (h : i<j) (eqn : 2^i*x=2^j*y) : False := by
    obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
    rw [ek,pow_add,pow_succ] at eqn
    have e' : 2^i*x = 2^i*(2*(2^k*y)) := by simpa [Nat.mul_assoc] using eqn
    have nx := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i) e'
    obtain ⟨w,hw⟩ := o
    omega
  rcases lt_trichotomy d a with h|h|h
  · exact (no_lt ou h e).elim
  · exact h
  · exact (no_lt ot h e.symm).elim

/-- General clock-two progression, with residues ordered as modulus then representative.
Choose the odd representative below 72 satisfying the two finite congruences. -/
theorem progression_iff {a E r d D g u v : ℕ} (hr : r<72) (orr : Odd r)
    (referencePhase : E=a+2 ∨ E=a+3) (referenceAdmitted : (2^a*r)%9=1)
    (referenceClock : (3^E*r)%8=5) (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%(2^a*72)=2^a*r ↔ g=2 ∧ d=a ∧ D=E := by
  constructor
  · intro mark
    let k := (2^d*u)/(2^a*72)
    have part := Nat.mod_add_div (2^d*u) (2^a*72)
    rw [mark] at part
    have parts : 2^d*u=2^a*(r+72*k) := by
      dsimp [k]
      rw [Nat.mul_add,←Nat.mul_assoc]
      exact part.symm
    have ot : Odd (r+72*k) := by
      obtain ⟨w,e⟩ := orr
      exact ⟨w+36*k,by omega⟩
    have same := depth_unique ou ot parts
    subst d
    rw [Nat.mul_mod_mul_left] at mark
    have ur := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a) mark
    have cong : u ≡ r [MOD 72] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hr] using ur
    have h8 := (cong.of_dvd (by decide : 8∣72)).mul_left (3^E)
    change (3^E*u)%8=(3^E*r)%8 at h8
    rw [referenceClock] at h8
    have hE : (3^E*u)%4=1 := by omega
    have hD : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape,e,pow_add,Nat.mul_assoc];simp
    have conflict : ¬((3^(a+2)*u)%4=1 ∧ (3^(a+3)*u)%4=1) := by
      rintro ⟨lo,hi⟩
      have step : 3^(a+3)*u=3*(3^(a+2)*u) := by ring
      rw [step,Nat.mul_mod,lo] at hi
      norm_num at hi
    have ph : D=E := by
      rcases phase with rfl|rfl <;> rcases referencePhase with rfl|rfl
      · rfl
      · exact (conflict ⟨hD,hE⟩).elim
      · exact (conflict ⟨hE,hD⟩).elim
      · rfl
    subst D
    refine ⟨?_,rfl,rfl⟩
    by_contra h
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 3≤g by omega)
    rw [shape,e,pow_add,Nat.mul_assoc] at h8
    norm_num at h8
  · rintro ⟨clk,dep,ph⟩
    subst g d D
    have h8 : (3^E*u)%8=5 := by
      obtain ⟨w,e⟩ := ov
      norm_num at shape
      omega
    have h9prod : 2^a*u ≡ 2^a*r [MOD 9] := adm.trans referenceAdmitted.symm
    have h8prod : 3^E*u ≡ 3^E*r [MOD 8] := h8.trans referenceClock.symm
    have h9 := Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 9 2).pow_right a) h9prod
    have h8' := Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 8 3).pow_right E) h8prod
    change u%9=r%9 at h9
    change u%8=r%8 at h8'
    rw [Nat.mul_mod_mul_left]
    congr 1
    omega

theorem marked_seventh_iff {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%2304=1504 ↔ g=2 ∧ d=5 ∧ D=7 :=
  progression_iff (a:=5) (E:=7) (r:=47) (by decide) (by decide) (by decide)
    (by decide) (by decide) ou ov hg adm phase shape

theorem marked_eighth_iff {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%2304=928 ↔ g=2 ∧ d=5 ∧ D=8 :=
  progression_iff (a:=5) (E:=8) (r:=29) (by decide) (by decide) (by decide)
    (by decide) (by decide) ou ov hg adm phase shape

theorem of_free {d D g u v : ℕ} (free : Free (2^d*u))
    (offNinth : (2^d*u)%4608≠3520) (offEighth : (2^d*u)%4608≠2368)
    (offSeventh : (2^d*u)%2304≠1504) (offFifth : (2^d*u)%2304≠928)
    (ou : Odd u) (ov : Odd v) (hg : 2≤g) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    Profile g d D ∧ (g=2 → d≤4) := by
  obtain ⟨profile,depth⟩ := TriplingLowClockEighthClassification.of_free
    free offNinth offEighth ou ov hg adm phase shape
  refine ⟨profile,?_⟩
  intro clock
  by_contra! large
  have fifth : d=5 := by have := depth clock; omega
  rcases phase with p|p
  · exact offSeventh ((marked_seventh_iff ou ov hg adm (Or.inl p) shape).2 ⟨clock,fifth,by omega⟩)
  · exact offFifth ((marked_eighth_iff ou ov hg adm (Or.inr p) shape).2 ⟨clock,fifth,by omega⟩)

#print axioms progression_iff
#print axioms marked_seventh_iff
#print axioms marked_eighth_iff
#print axioms of_free
end CollatzConjecture.TriplingLowClockFifthClassification
