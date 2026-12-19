import Collatz.Community.Ledger.Row314MersenneOtherUnits
import Collatz.Community.Ledger.Row314SignBudget

namespace CollatzConjecture.Row314MersenneCofactors
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (L)
open Row314PositiveFloor (Pool)
set_option maxRecDepth 95000
set_option maxHeartbeats 78000000
set_option exponentiation.threshold 8192

private theorem shift {P : ℕ → Prop} (inv : Inv P) (k v : ℕ) (vp : 0 < v) :
    P (2^k*(2*v)-1) ↔ P (2^k*(3*v)-1) := by
  have hp : 0 < 2^k*v := by positivity
  have l := inv (2*(2^k*v)-1)
  rw [OneFamilyRetainedSource.step_odd (by omega)] at l
  rw [show 2^k*(2*v) = 2*(2^k*v) by ring,
      show 2^k*(3*v) = 3*(2^k*v) by ring]
  rw [show (3*(2*(2^k*v)-1)+1)/2 = 3*(2^k*v)-1 by omega] at l
  exact l

private theorem phase_cases {x : ℕ} (unit : x % 3 ≠ 0) (other : x % 3 ≠ 2) :
    x % 9 = 1 ∨ x % 9 = 4 ∨ x % 9 = 7 := by omega

/-- Every positive cofactor admits a purchased reduction at one common original cutoff. -/
theorem drop_at_187 {P : ℕ → Prop} {R : ℕ} (inv : Inv P) (pool : Pool P R)
    (u : ℕ) (up : 0 < u) (room : L*(6144*(2^187*u)) ≤ R) :
    ∃ k, (k = 163 ∨ k = 156 ∨ k = 125) ∧ (P (2^187*u-1) ↔ P (2^k*u-1)) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases div : 3 ∣ u
    · obtain ⟨v,rfl⟩ := div
      have vp : 0 < v := by omega
      have cash : L*(6144*(2^187*(2*v))) ≤ R :=
        (Nat.mul_le_mul_left L (Nat.mul_le_mul_left 6144
          (Nat.mul_le_mul_left (2^187) (show 2*v ≤ 3*v by omega)))).trans room
      obtain ⟨k,hk,x⟩ := ih (2*v) (by omega) (by omega) cash
      exact ⟨k,hk,((shift inv 187 v vp).symm.trans x).trans (shift inv k v vp)⟩
    · have bits : 2^187 ∣ 2^187*u := ⟨u,rfl⟩
      by_cases p2 : (2^187*u)%3 = 2
      · refine ⟨163, Or.inl rfl, ?_⟩
        have b : 2^109 ∣ 2^187*u := ⟨2^78*u, by rw [← Nat.mul_assoc]; rfl⟩
        have e := Row314MersenneUnitTwo.reduce inv pool b p2 room
        rw [show (2^187*u)/2^24 = 2^163*u by
            rw [show (2:ℕ)^187 = 2^24*2^163 by decide +kernel, Nat.mul_assoc]
            exact Nat.mul_div_cancel_left _ (by decide +kernel)] at e
        exact e
      · have phases : (2^187*u)%9 = 1 ∨ (2^187*u)%9 = 4 ∨ (2^187*u)%9 = 7 := by
          apply phase_cases _ p2
          rw [Nat.mul_mod]
          norm_num
          omega
        rcases phases with p|p|p
        · refine ⟨156, Or.inr (Or.inl rfl), ?_⟩
          have e := Row314MersenneOtherUnits.phase1 inv pool bits p room
          rw [show (2^187*u)/2^31 = 2^156*u by
            rw [show (2:ℕ)^187 = 2^31*2^156 by decide +kernel, Nat.mul_assoc]
            exact Nat.mul_div_cancel_left _ (by decide +kernel)] at e
          exact e
        · refine ⟨125, Or.inr (Or.inr rfl), ?_⟩
          have e := Row314MersenneOtherUnits.phase4 inv pool bits p room
          rw [show (2^187*u)/2^62 = 2^125*u by
            rw [show (2:ℕ)^187 = 2^62*2^125 by decide +kernel, Nat.mul_assoc]
            exact Nat.mul_div_cancel_left _ (by decide +kernel)] at e
          exact e
        · refine ⟨156, Or.inr (Or.inl rfl), ?_⟩
          have e := Row314MersenneOtherUnits.phase7 inv pool bits p room
          rw [show (2^187*u)/2^31 = 2^156*u by
            rw [show (2:ℕ)^187 = 2^31*2^156 by decide +kernel, Nat.mul_assoc]
            exact Nat.mul_div_cancel_left _ (by decide +kernel)] at e
          exact e

/-- The actual cofactor survives the ternary stripping and the six unit phases. -/
theorem terminal {P : ℕ → Prop} {R n w : ℕ} (inv : Inv P) (pool : Pool P R)
    (hp : 187 ≤ n) (wp : 0 < w) (room : L*(6144*(2^n*w)) ≤ R) :
    P (2^n*w-1) ↔ P (2^36*w-1) := by
  let a := n-187
  have add : n = 187+a := by dsimp [a]; omega
  have ident (k : ℕ) : 2^(k+a)*w = 2^k*(2^a*w) := by rw [pow_add, Nat.mul_assoc]
  have eq0 : 2^n*w = 2^187*(2^a*w) := by rw [add,ident 187]
  rw [eq0] at room ⊢
  obtain ⟨k, hk, e⟩ := drop_at_187 inv pool (2^a*w) (by positivity) room
  have lo : 116 ≤ k+a := by rcases hk with rfl|rfl|rfl <;> omega
  have rate : 36864*2^k ≤ 6144*2^187 := by rcases hk with rfl|rfl|rfl <;> decide +kernel
  have cash : L*(36864*(2^(k+a)*w)) ≤ R := by
    apply le_trans _ room
    apply Nat.mul_le_mul_left
    rw [ident k]
    simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_right (2^a*w) rate)
  have endcash : L*(36864*(2^86*w)) ≤ R := by
    apply le_trans _ room
    apply Nat.mul_le_mul_left
    calc 36864*(2^86*w) ≤ 6144*(2^187*w) := by
           rw [← Nat.mul_assoc, ← Nat.mul_assoc]
           exact Nat.mul_le_mul_right w (by decide +kernel)
         _ ≤ 6144*(2^187*(2^a*w)) := by gcongr; exact Nat.le_mul_of_pos_left _ (by positivity)
  have mid := Row314MinusSpan.long inv pool wp lo cash
  rw [ident k] at mid
  exact (e.trans mid).trans (Row314DyadicAnchor.descend inv pool (h:=5) wp endcash)

/-- At this width the existing all-input comparison pays the surviving original cofactor. -/
theorem anchored {P : ℕ → Prop} {R n w : ℕ} (inv : Inv P) (pool : Pool P R)
    (width : 693 ≤ n) (wp : 0 < w) (room : L*(6144*(2^n*w)) ≤ R) :
    P (2^n*w-1) ↔ P 1 := by
  apply (terminal inv pool (by omega) wp room).trans
  apply Row314SignBudget.all_inputs inv pool
  · norm_num
    omega
  · rw [Row314SignBudget.price.2.2]
    have fixed : 3*(2^669*(3*(2^36*w-1)+1)) ≤ 7*(6144*(2^693*w)) := by
      norm_num
      omega
    have bound : 3*(2^669*(3*(2^36*w-1)+1)) ≤ 7*(6144*(2^n*w)) :=
      fixed.trans (Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left 6144
        (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) width))))
    calc
      3*((L*2^669)*(3*(2^36*w-1)+1)) = L*(3*(2^669*(3*(2^36*w-1)+1))) := by ring
      _ ≤ L*(7*(6144*(2^n*w))) := Nat.mul_le_mul_left L bound
      _ = 7*(L*(6144*(2^n*w))) := by ring
      _ ≤ 7*R := Nat.mul_le_mul_left 7 room

end CollatzConjecture.Row314MersenneCofactors
