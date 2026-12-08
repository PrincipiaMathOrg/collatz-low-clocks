import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture.TriplingClockThirteenSelectivePrice
open Function

private theorem term (a s j : ℕ) (ha : shortcutStep^[14] a = 641)
    (hs : shortcutSlope 14 a * s = 729) :
    shortcutStep^[14] (a + 2^14*(s*j)) = 641 + 729*j := by
  rw [shortcutIterate_add_pow,ha,← Nat.mul_assoc,hs]

private theorem lastFourteen (f j : ℕ) (hf : f=1 ∨ f=81 ∨ f=243) :
    shortcutStep^[14] (f*(14395+16384*j)-1) = 641+729*j := by
  rcases hf with rfl | rfl | rfl
  · rw [show 1*(14395+16384*j)-1 = 14394+2^14*(1*j) by omega]
    exact term _ _ _ (by decide +kernel) (by decide +kernel)
  · rw [show 81*(14395+16384*j)-1 = 1165994+2^14*(81*j) by omega]
    exact term _ _ _ (by decide +kernel) (by decide +kernel)
  · rw [show 243*(14395+16384*j)-1 = 3497984+2^14*(243*j) by omega]
    exact term _ _ _ (by decide +kernel) (by decide +kernel)

/-- The physical upper endpoint merges with the cheaper lower donor after explicit clocks. -/
theorem physicalJoin {k m u v : ℕ} (hm : m=2 ∨ m=3) (hu : 0<u) (hv : Odd v)
    (physical : 3^(k+5)*u=1+8192*v) :
    shortcutStep^[14+(k+m)] (9*(2^(k+m)*u)-1) =
      shortcutStep^[14+k] (2^k*u-1) := by
  let z := 3^k*u
  have hz : 243*z=1+8192*v := by
    simpa only [z,pow_add,show (3:ℕ)^5=243 by decide] using
      (show 243*(3^k*u)=1+8192*v by
        rw [←physical,pow_add]; ring)
  obtain ⟨j,hj⟩ := hv
  have congr : 243*z ≡ 243*14395 [MOD 16384] := by
    change (243*z)%16384 = (243*14395)%16384
    omega
  have zmod := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 243) congr
  change z % 16384 = 14395 at zmod
  have form : z=14395+16384*(z/16384) := by
    calc
      z = z%16384 + 16384*(z/16384) := (Nat.mod_add_div z 16384).symm
      _ = _ := by rw [zmod]
  have oddStart : 9*(2^(k+m)*u) = 2^(k+m)*(9*u) := by ring
  rw [iterate_add_apply shortcutStep 14 (k+m),iterate_add_apply shortcutStep 14 k,oddStart,
    adaptive_odd_shift _ _ (by positivity),adaptive_odd_shift _ _ hu]
  have convert : 3^(k+m)*(9*u)= (9*3^m)*z := by dsimp [z]; rw [pow_add]; ring
  rw [convert,← show z=3^k*u from rfl,form]
  calc
    _ = 641+729*(z/16384) := lastFourteen _ _ (by rcases hm with rfl|rfl <;> decide)
    _ = _ := (lastFourteen 1 (z/16384) (Or.inl rfl)).symm.trans (by simp)

private theorem label {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (t n : ℕ) :
    P n ↔ P (shortcutStep^[t] n) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem agreementOfInterval {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {k m u v : ℕ}
    (hm : m=2 ∨ m=3) (hk : 6 ≤ k+m) (hu : 0<u) (hv : Odd v)
    (physical : 3^(k+5)*u=1+8192*v)
    (interval : ∀ n, 0<n → 38*n<W (2^(k+m)*u) → (P n ↔ P 1))
    (fund : (if m=2 then 10 else 5)*(2^(k+m)*u) ≤ W (2^(k+m)*u)) :
    P (2^(k+m)*u) ↔ P (9*(2^(k+m)*u)-1) := by
  let x := 2^k*u
  have hx : 1<x := by
    have three : 3≤k := by rcases hm with h|h <;> omega
    have a : (2:ℕ)^3≤2^k := Nat.pow_le_pow_right (by decide) three
    have b : (2:ℕ)^k ≤ 2^k*u := Nat.le_mul_of_pos_right _ hu
    dsimp [x]; omega
  have splitBase : 2^(k+m)*u=2^m*x := by dsimp [x]; rw [pow_add]; ring
  have high : 38*(x-1)<W (2^(k+m)*u) := by
    apply lt_of_lt_of_le _ fund
    rw [splitBase]
    rcases hm with rfl | rfl <;> norm_num <;> omega
  have uLeX : u ≤ x := by
    dsimp [x]
    exact Nat.le_mul_of_pos_left u (by positivity)
  have low : 38*u<W (2^(k+m)*u) := by
    apply lt_of_lt_of_le _ fund
    rw [splitBase]
    rcases hm with rfl | rfl <;> norm_num <;> omega
  have lower := (label hp (k+m) (2^(k+m)*u))
  rw [shortcutFork_halvings] at lower
  have joined := physicalJoin hm hu hv physical
  have upper := (label hp (14+(k+m)) (9*(2^(k+m)*u)-1))
  rw [joined] at upper
  exact (lower.trans (interval u hu low)).trans
    ((interval (x-1) (by omega) high).symm.trans
      ((label hp (14+k) (x-1)).trans upper.symm))

theorem physicalAgreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 6≤d) (caseD : D=d+2 ∨ D=d+3)
    (hu : 0<u) (hv : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith W P (2^d*u))
    (fund : (if D=d+2 then 5 else 10)*(2^d*u)≤W (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  rcases caseD with rfl|rfl
  · obtain ⟨k,hr⟩ : ∃ k, d=k+3 := ⟨d-3,by omega⟩
    subst d
    exact agreementOfInterval hp (m:=3) (Or.inr rfl) hd hu hv
      (by simpa only [show (2:ℕ)^13=8192 by decide,show k+3+2=k+5 by omega] using physical)
      (fun _ => TriplingInitialInterval38.initial_interval hp hw below)
      (by simpa using fund)
  · obtain ⟨k,hr⟩ : ∃ k, d=k+2 := ⟨d-2,by omega⟩
    subst d
    exact agreementOfInterval hp (m:=2) (Or.inl rfl) hd hu hv
      (by simpa only [show (2:ℕ)^13=8192 by decide,show k+2+3=k+5 by omega] using physical)
      (fun _ => TriplingInitialInterval38.initial_interval hp hw below)
      (by simpa using fund)

#print axioms physicalJoin
#print axioms agreementOfInterval
#print axioms physicalAgreement
end CollatzConjecture.TriplingClockThirteenSelectivePrice
