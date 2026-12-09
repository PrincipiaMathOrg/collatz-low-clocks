import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.TriplingInitialInterval38

/-!
# One row of any upper clock from two checked covers

B = 2^d u, 3^D u = 1 + 2^g v, v odd, D = d+2 or d+3, B ≡ 1 mod 9, clock g ≥ 2.
The cofactor is u = seed + 9·2^(g+1)·k, and then v = v₀ + 18·3^D·k with
2^g v₀ = 3^D seed − 1. The upper label 9B − 1 has the label of v
(`triplingUpperHalving_upperLabel`). A cover of the progression of v under the
budget F·v ≤ B, and a cover of the progression of u under the budget B, lead
both arms into the initial interval of B. `Row.Valid` is decidable; a table of
valid rows gives whole profiles for every cofactor.
-/
namespace CollatzConjecture.TriplingUpperClockWordRows
open TriplingTowerForkRoute

/-- One profile with its data: clock, depth, exponent, cofactor seed, budget
factor of the upper cover, upper cover, lower cover. -/
structure Row where
  clock : ℕ
  depth : ℕ
  phase : ℕ
  seed : ℕ
  factor : ℕ
  up : Cover
  low : Cover

/-- The odd cofactor of the upper halving run at the seed. -/
def Row.offset (r : Row) : ℕ := (3^r.phase*r.seed-1)/2^r.clock

/-- The checked conditions of a row. -/
def Row.Valid (r : Row) : Prop :=
  2≤r.clock ∧ 0<r.seed ∧ r.seed<9*(2*2^r.clock) ∧
  3^r.phase*r.seed=1+2^r.clock*r.offset ∧ r.offset%2=1 ∧
  Nat.gcd (2*2^r.clock) (3^r.phase)=1 ∧ (2^r.depth*r.seed)%9=1 ∧
  Nat.gcd 9 (2^r.depth)=1 ∧ (r.phase=r.depth+2 ∨ r.phase=r.depth+3) ∧
  r.factor*r.offset ≤ 2^r.depth*r.seed ∧
  r.factor*(18*3^r.phase) ≤ 2^r.depth*(9*(2*2^r.clock)) ∧
  accepts r.factor 38 r.up r.offset (18*3^r.phase)=true ∧
  accepts (2^r.depth) 38 r.low r.seed (9*(2*2^r.clock))=true

instance (r : Row) : Decidable r.Valid := by unfold Row.Valid; infer_instance

private theorem strip {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

private theorem odd_mod (G w : ℕ) (hw : w%2=1) : (1+G*w)%(2*G)=(1+G)%(2*G) := by
  obtain ⟨t,rfl⟩ : ∃ t, w=2*t+1 := ⟨w/2,by omega⟩
  rw [show 1+G*(2*t+1)=(1+G)+(2*G)*t by ring, Nat.add_mul_mod_self_left]

private theorem cofactor_form {T G seed v0 k v : ℕ} (hG : 0<G) (r₂ : T*seed=1+G*v0)
    (physical : T*(seed+9*(2*G)*k)=1+G*v) : v=v0+18*T*k := by
  have e1 : T*(seed+9*(2*G)*k)=T*seed+G*(18*T*k) := by ring
  have e2 : G*(v0+18*T*k)=G*v0+G*(18*T*k) := by ring
  rw [e1, r₂] at physical
  have key : G*v=G*(v0+18*T*k) := by omega
  exact Nat.eq_of_mul_eq_mul_left hG key

private theorem upper_budget {F v0 s E seed m k : ℕ} (fa : F*v0 ≤ E*seed) (fs : F*s ≤ E*m) :
    F*(v0+s*k) ≤ E*(seed+m*k) := by
  have b1 : F*(v0+s*k)=F*v0+F*s*k := by ring
  have b2 : F*s*k ≤ E*m*k := Nat.mul_le_mul_right k fs
  have b3 : E*(seed+m*k)=E*seed+E*m*k := by ring
  omega

private theorem core {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {g d D seed v0 F u v : ℕ} {up low : Cover}
    (clock : 2≤g) (positive : 0<seed) (small : seed<9*(2*2^g))
    (r₂ : 3^D*seed=1+2^g*v0) (vodd : v0%2=1)
    (g₂ : Nat.gcd (2*2^g) (3^D)=1) (r₉ : (2^d*seed)%9=1) (g₉ : Nat.gcd 9 (2^d)=1)
    (actual : D=d+2 ∨ D=d+3)
    (fa : F*v0 ≤ 2^d*seed) (fs : F*(18*3^D) ≤ 2^d*(9*(2*2^g)))
    (passUp : accepts F 38 up v0 (18*3^D)=true)
    (passLow : accepts (2^d) 38 low seed (9*(2*2^g))=true)
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have h₂ : 3^D*u ≡ 3^D*seed [MOD 2*2^g] := by
    change (3^D*u)%(2*2^g) = (3^D*seed)%(2*2^g)
    rw [physical, r₂, odd_mod _ _ (Nat.odd_iff.mp hv), odd_mod _ _ vodd]
  have hu₂ := Nat.ModEq.cancel_left_div_gcd (by positivity : 0<2*2^g) h₂
  rw [g₂, Nat.div_one] at hu₂
  have h₉ : 2^d*u ≡ 2^d*seed [MOD 9] := by
    change (2^d*u)%9 = (2^d*seed)%9
    rw [adm, r₉]
  have hu₉ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<9) h₉
  rw [g₉, Nat.div_one] at hu₉
  have cop : Nat.Coprime 9 (2*2^g) :=
    Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right g (by decide))
  have congruence := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨hu₉,hu₂⟩
  change u%(9*(2*2^g)) = seed%(9*(2*2^g)) at congruence
  rw [Nat.mod_eq_of_lt small] at congruence
  have raw : seed+9*(2*2^g)*(u/(9*(2*2^g))) = u := by
    rw [← congruence, Nat.mod_add_div]
  obtain ⟨k,rfl⟩ : ∃ k, u=seed+9*(2*2^g)*k := ⟨u/(9*(2*2^g)),raw.symm⟩
  have hu : 0<seed+9*(2*2^g)*k := Nat.add_pos_left positive _
  have vform := cofactor_form (Nat.pow_pos (by decide) : 0<2^g) r₂ physical
  subst vform
  have rank := (extendedTriplingWeight_ge (2^d*(seed+9*(2*2^g)*k))).trans (hw.1 _)
  have upBudget : F*(v0+18*3^D*k) ≤ W (2^d*(seed+9*(2*2^g)*k)) :=
    (upper_budget fa fs).trans rank
  obtain ⟨y,yPos,yFee,yLab⟩ := cover_sound hp hw below up v0 (18*3^D) k passUp upBudget
  have yPay := TriplingInitialInterval38.initial_interval hp hw below yPos
    (yFee.trans_le upBudget)
  obtain ⟨z,zPos,zFee,zLab⟩ := cover_sound hp hw below low seed (9*(2*2^g)) k passLow rank
  have zPay := TriplingInitialInterval38.initial_interval hp hw below zPos (zFee.trans_le rank)
  have lowArm : P (2^d*(seed+9*(2*2^g)*k)) ↔ P 1 := (strip hp d _).trans (zLab.trans zPay)
  have upper := triplingUpperHalving_upperLabel hp hu clock actual physical
  exact lowArm.trans (upper.trans (yLab.trans yPay)).symm

/-- A valid row gives the comparison at its profile for every compatible rank and
every odd cofactor. -/
theorem row_sound {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {r : Row} (valid : r.Valid) {u v : ℕ}
    (adm : (2^r.depth*u)%9=1) (hv : Odd v) (physical : 3^r.phase*u=1+2^r.clock*v)
    (below : TriplingAgreementBelowWith W P (2^r.depth*u)) :
    P (2^r.depth*u) ↔ P (9*(2^r.depth*u)-1) := by
  obtain ⟨clock,positive,small,r₂,vodd,g₂,r₉,g₉,actual,fa,fs,passUp,passLow⟩ := valid
  exact core hp hw clock positive small r₂ vodd g₂ r₉ g₉ actual fa fs passUp passLow
    adm hv physical below

#print axioms row_sound
end CollatzConjecture.TriplingUpperClockWordRows
