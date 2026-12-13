import Collatz.Community.Ledger.Row224TwoAnchorDescent

/-!
An obstruction at the mixed address (-12, 100), following n-1a5bf4e843, §§2–4.

For any finite list of MenuGateCertificates.Leaf, all sufficiently deep binary
shells at −12 contain arbitrarily large height-three callers arbitrarily close
to 100 ternarily on which the list makes no strict purchase. The depth cutoff
depends on the list. The rank is Row224InsertedLevels.weight.

This is an obstruction to a proof method and gives no evidence about the truth
of the conjecture. The target concerns this leaf type. It makes no assertion
about the separate height-six kernel, variable-clock schemes, parametric
towers or the pointwise predicate Row224TwoAnchorDescent.Covered.
-/

namespace CollatzConjecture.Row224MixedObstruction

open Function

set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

/-! Reverse the helper orbit from a point of the long run above the caller.
Before exhausting the known powers of three, a reversed step acts on the
magnitude d of a negative centre by d ↦ 2d or d ↦ (2d+1)/3.
Only the first eight doubling counts can fit the eventual price bound. -/

private def Allowed (e d : ℕ) : Prop :=
  match e with
  | 0 => d = 1
  | 1 => d = 2
  | 2 => d = 3 ∨ d = 4
  | 3 => d = 6 ∨ d = 8
  | 4 => d = 11 ∨ d = 12 ∨ d = 16
  | 5 => d = 15 ∨ d = 22 ∨ d = 24 ∨ d = 32
  | 6 => d = 29 ∨ d = 30 ∨ d = 43 ∨ d = 44 ∨ d = 48 ∨ d = 64
  | 7 => d = 39 ∨ d = 58 ∨ d = 59 ∨ d = 60 ∨ d = 86 ∨ d = 88 ∨ d = 96 ∨ d = 128
  | _ + 8 => True

private theorem allowed_double {e d : ℕ} (h : Allowed e d) : Allowed (e+1) (2*d) := by
  by_cases he : 8 ≤ e
  · obtain ⟨i,rfl⟩ := he.dest
    rw [Nat.add_comm 8]
    trivial
  interval_cases e <;> simp [Allowed] at h ⊢ <;> omega

private theorem allowed_odd {e d a : ℕ} (h : Allowed e d) (eq : 3*a = 2*d+1) :
    Allowed e a := by
  by_cases he : 8 ≤ e
  · obtain ⟨i,rfl⟩ := he.dest
    rw [Nat.add_comm 8]
    trivial
  interval_cases e <;> simp [Allowed] at h ⊢ <;> omega

private def Before (X y : ℕ) : Prop :=
  ∃ e d r u : ℕ, 1 ≤ d ∧ d ≤ 2^e ∧ Allowed e d ∧
    X = 2^r*u ∧ 32 ∣ u ∧ y+d = 2^e*(3^r*u)

/-- A positive integer z shadows y at both primes after the first surplus
odd inverse. The variable h records how many ternary digits are left. -/
private def After (X h y : ℕ) : Prop :=
  ∃ e z w : ℕ, 0 < e ∧ 0 < z ∧ y = z + 2^e*w ∧ 3^h ∣ w ∧
    X*z ≤ 7*y ∧ 3*z ≤ 7*2^e

private theorem reverse_odd {X h y t e z w : ℕ}
    (big : 7 ≤ X) (odd : 3*y+1 = 2*t)
    (zp : 0 < z) (rep : t = z + 2^e*w) (div : 3^(h+1) ∣ w)
    (scale : X*z ≤ 7*t) (small : z ≤ 7*2^e) : After X h y := by
  obtain ⟨v,rfl⟩ := div
  let q := 3^h*v
  have hh : t = z + 3*(2^e*q) := by rw [rep, pow_succ]; unfold q; ring
  have pre : ∃ a : ℕ, 3*a+1 = 2*z ∧ 0 < a := ⟨y-2*(2^e*q), by omega⟩
  obtain ⟨a,ha,ap⟩ := pre
  refine ⟨e+1,a,q,by omega,ap,?_,dvd_mul_right _ _,?_,?_⟩
  · rw [pow_succ, mul_right_comm (2^e) 2 q]
    omega
  · nlinarith [congrArg (fun n => X*n) ha]
  · rw [pow_succ]
    omega

private theorem reverse_before {X h y t : ℕ} (big : 7 ≤ X)
    (addr : 3^(h+1) ∣ X-7) (back : y = 2*t ∨ 3*y+1 = 2*t)
    (hit : Before X t) : Before X y ∨ After X h y := by
  obtain ⟨e,d,r,u,dp,de,ok,hx,prec,ht⟩ := hit
  rcases back with ev | od
  · left
    refine ⟨e+1,2*d,r,u,by omega,by rw [pow_succ]; omega,
      allowed_double ok,hx,prec,?_⟩
    rw [pow_succ]
    nlinarith
  cases r with
  | zero =>
    right
    simp only [pow_zero,one_mul] at hx ht
    rw [← hx] at ht
    have pos := Nat.two_pow_pos e
    have p : 7*2^e ≤ 2^e*X := by rw [mul_comm]; exact Nat.mul_le_mul_left _ big
    have z : ∃ z : ℕ, 0 < z ∧ z+d = 7*2^e := ⟨7*2^e-d, by omega⟩
    obtain ⟨z,zp,hz⟩ := z
    refine reverse_odd big od zp (w:=X-7) (e:=e) ?_ addr ?_ (by omega)
    · rw [Nat.mul_sub, mul_comm (2^e) 7]
      omega
    · nlinarith [congrArg (fun n => X*n) hz, Nat.mul_le_mul_right d big]
  | succ r =>
    left
    rw [pow_succ] at ht hx
    have ht' : t+d = 3 * (2^e*(3^r*u)) := by rw [ht]; ring
    obtain ⟨a,ha⟩ : ∃ a : ℕ, 3*a = 2*d+1 := ⟨2*(2^e*(3^r*u))-y, by omega⟩
    refine ⟨e,a,r,2*u,by omega,by omega,allowed_odd ok ha,?_,dvd_mul_of_dvd_right prec _,?_⟩
    · rw [hx]; ring
    · have : y+a = 2*(2^e*(3^r*u)) := by omega
      rw [this]; ring

private theorem reverse_step {X h y : ℕ} (big : 7 ≤ X) (addr : 3^(h+1) ∣ X-7)
    (hit : Before X (shortcutStep y) ∨ After X (h+1) (shortcutStep y)) :
    Before X y ∨ After X h y := by
  have back : y = 2*shortcutStep y ∨ 3*y+1 = 2*shortcutStep y := by
    unfold shortcutStep
    split <;> rename_i hpar <;> rw [Nat.even_iff] at hpar <;> omega
  rcases hit with hb | ⟨e,z,w,ep,zp,rep,div,scale,small⟩
  · exact reverse_before big addr back hb
  right
  rcases back with ev | od
  · refine ⟨e+1,2*z,w,by omega,by omega,?_,dvd_trans (Nat.pow_dvd_pow 3 (by omega : h ≤ h+1)) div,?_,?_⟩
    · rw [ev, rep, pow_succ]; ring
    · rw [ev]; nlinarith
    · rw [pow_succ]; omega
  · exact reverse_odd big od zp rep div scale (by omega)

private theorem pull {X y : ℕ} (big : 7 ≤ X) (n h : ℕ) (addr : 3^(h+n) ∣ X-7)
    (hit : Before X (shortcutStep^[n] y)) : Before X y ∨ After X h y := by
  induction n generalizing y h with
  | zero => exact Or.inl hit
  | succ n ih =>
    rw [iterate_succ_apply] at hit
    have addr' : 3^(h+1+n) ∣ X-7 := by rw [show h+1+n = h+n.succ by omega]; exact addr
    exact reverse_step big (dvd_trans (Nat.pow_dvd_pow 3 (by omega : h+1 ≤ h+n.succ)) addr)
      (ih (h+1) addr' hit)

private theorem before_bounds {X y : ℕ} (b : Before X y) (big : 256 ≤ X) :
    X ≤ 7*y ∧ ¬ ((y % 288 = 244 ∧ y+12 < 16*X) ∨
                 (y % 2592 = 2195 ∧ y < 144*X)) := by
  obtain ⟨e,d,r,u,dp,de,ok,hx,prec,ht⟩ := b
  have ge : 2^e*X ≤ y+d := by
    rw [ht,hx]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))
  have dv : 32 ∣ y+d := by
    rw [ht]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right prec _) _
  constructor
  · nlinarith [Nat.two_pow_pos e]
  rintro (⟨row,size⟩ | ⟨row,size⟩)
  · have hh : e ≤ 4 := by
      by_contra! h
      have p : 32 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 5 ≤ e by omega)
      nlinarith
    have le : 2^e ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
    have eq : d = 12 := by omega
    have : e = 4 := by
      by_contra! h
      have t : 2^e ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show e ≤ 3 by omega)
      omega
    rw [this] at ge
    omega
  · have hh : e ≤ 7 := by
      by_contra! h
      have p : 256 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ e by omega)
      nlinarith
    have dm : d%32 = 13 := by omega
    clear * - hh dm ok
    interval_cases e <;> simp [Allowed] at ok <;> omega

private theorem after_residue {y z e w : ℕ} (rep : y = z + 2^e*w)
    (div : 3^4 ∣ w) (ep : 0 < e) (small : 3*z ≤ 7*2^e) (zp : 0 < z)
    (rows : (y%288 = 244 ∧ z ≤ 112) ∨ (y%2592 = 2195 ∧ z ≤ 1008)) : False := by
  have d3 : 81 ∣ 2^e*w := dvd_mul_of_dvd_right div _
  by_cases he : 5 ≤ e
  · have d2 : 32 ∣ 2^e*w := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 he) _
    have d : 2592 ∣ 2^e*w := (by decide : Nat.Coprime 32 81).mul_dvd_of_dvd_of_dvd d2 d3
    omega
  · obtain ⟨v,hv⟩ := div
    rw [hv] at rep
    interval_cases e <;> norm_num at rep small <;> omega

private theorem after_bounds {X y : ℕ} (b : After X 4 y) (big : 256 ≤ X) :
    X ≤ 7*y ∧ ¬ ((y % 288 = 244 ∧ y+12 < 16*X) ∨
                 (y % 2592 = 2195 ∧ y < 144*X)) := by
  obtain ⟨e,z,w,ep,zp,rep,div,scale,small⟩ := b
  constructor
  · nlinarith
  intro rows
  apply after_residue rep div ep small zp
  rcases rows with ⟨row,sz⟩ | ⟨row,sz⟩
  · exact Or.inl ⟨row,by nlinarith⟩
  · exact Or.inr ⟨row,by nlinarith⟩

private theorem run {x u : ℕ} (i : ℕ) (eq : x+1 = 2^i*u) :
    shortcutStep^[i] x + 1 = 3^i*u := by
  induction i generalizing x u with
  | zero => simpa using eq
  | succ i ih =>
    rw [pow_succ, mul_right_comm] at eq
    have h : shortcutStep x + 1 = 2^i*(3*u) := by
      rw [show 2^i*(3*u) = 3*(2^i*u) by ring]
      unfold shortcutStep
      split <;> rename_i par <;> rw [Nat.even_iff] at par <;> omega
    rw [iterate_succ_apply, ih h, pow_succ]; ring

private theorem enter {b X u : ℕ} (i : ℕ)
    (hx : b+12 = 16*X) (div : X = 2^(i+1)*u) :
    shortcutStep^[5+i] b + 1 = 3^(i+1)*u := by
  let v := 2^i*u
  have at5 : shortcutStep^[5] b + 1 = 3*v := by
    rw [pow_succ, mul_right_comm] at div
    change X = v*2 at div
    have step (x : ℕ) : (x = 2*shortcutStep x) ∨ (3*x+1 = 2*shortcutStep x) := by
      unfold shortcutStep
      split <;> rename_i par <;> rw [Nat.even_iff] at par <;> omega
    have h1 := step b
    have h2 := step (shortcutStep b)
    have h3 := step (shortcutStep^[2] b)
    have h4 := step (shortcutStep^[3] b)
    have h5 := step (shortcutStep^[4] b)
    simp only [iterate_succ_apply',iterate_zero_apply] at h3 h4 h5 ⊢
    omega
  have e : shortcutStep^[5] b + 1 = 2^i*(3*u) := by rw [at5]; unfold v; ring
  rw [Nat.add_comm 5,iterate_add_apply,run i e,pow_succ]; ring

/-- Only a bounded initial contact is tested. There is no upper bound on the
chosen budget, and the second clock need not equal the first. -/
theorem contact_bounds {D b X y i j : ℕ}
    (hx : b+12 = 16*X) (big : 256 ≤ X)
    (bin : 2^(D+6) ∣ X) (tri : 3^(D+9) ∣ X-7)
    (hi : i ≤ D) (hj : j ≤ D)
    (hit : shortcutStep^[i] b = shortcutStep^[j] y) :
    X ≤ 7*y ∧ ¬ ((y % 288 = 244 ∧ y+12 < 16*X) ∨
                 (y % 2592 = 2195 ∧ y < 144*X)) := by
  have dv := dvd_trans (Nat.pow_dvd_pow 2 (show i+1+5 ≤ D+6 by omega)) bin
  rw [pow_add] at dv
  obtain ⟨q,hq⟩ := dv
  have rep : X = 2^(i+1)*(32*q) := by rw [hq,Nat.mul_assoc]; rfl
  have terminal : Before X (shortcutStep^[5+j] y) := by
    refine ⟨0,1,i+1,32*q,le_rfl,le_rfl,by simp [Allowed],rep,dvd_mul_right _ _,?_⟩
    rw [pow_zero,one_mul,iterate_add_apply,← hit,← iterate_add_apply,enter i hx rep]
  have addr := dvd_trans (Nat.pow_dvd_pow 3 (show 4+(5+j) ≤ D+9 by omega)) tri
  rcases pull (by omega : 7 ≤ X) (5+j) 4 addr terminal with left | right
  · exact before_bounds left big
  · exact after_bounds right big

private theorem address (D K M L : ℕ) (hk : D+10 ≤ K) :
    ∃ b X : ℕ, L < b ∧ b%576 = 244 ∧
      2^K ∣ b + 12 ∧ ¬ 2^(K+1) ∣ b + 12 ∧ b ≡ 100 [MOD 3^M] ∧
      b+12 = 16*X ∧ 256 ≤ X ∧ 2^(D+6) ∣ X ∧ 3^(D+9) ∣ X-7 := by
  let p := K-4
  let a := M+(D+9)
  have hp : D+6 ≤ p := by unfold p; omega
  obtain ⟨x,h2,h3⟩ := Nat.chineseRemainder
    ((by decide : Nat.Coprime 2 3).pow (p+1) a) (2^p) 7
  let m := 2^(p+1)*3^a
  let X := x + m*(L+256)
  have high : L+256 ≤ X := by
    have mp : 0 < m := by unfold m; positivity
    have := Nat.mul_le_mul_right (L+256) mp
    unfold X; omega
  have hxm : X ≡ x [MOD m] := Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have bin : X ≡ 2^p [MOD 2^(p+1)] :=
    (hxm.of_dvd (dvd_mul_right _ _)).trans h2
  have tri : X ≡ 7 [MOD 3^a] := (hxm.of_dvd (dvd_mul_left _ _)).trans h3
  have low : 2^p ∣ X := (bin.dvd_iff (Nat.pow_dvd_pow 2 (by omega : p ≤ p+1))).mpr dvd_rfl
  have exactD : ¬2^(p+1) ∣ X := by
    intro bad
    have bad' := (bin.dvd_iff dvd_rfl).mp bad
    have := Nat.le_of_dvd (Nat.two_pow_pos p) bad'
    rw [pow_succ] at this
    have := Nat.two_pow_pos p
    omega
  let b := 16*X-12
  have hx : b+12 = 16*X := by unfold b; omega
  have tern : b ≡ 100 [MOD 3^a] := by
    have e : b+12 ≡ 100+12 [MOD 3^a] := by
      rw [hx]; exact tri.mul_left 16
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 12) e
  have low' : 2^K ∣ b+12 := by
    rw [hx, show K = 4+p by unfold p; omega, pow_add]
    exact Nat.mul_dvd_mul_left 16 low
  have ndiv : ¬2^(K+1) ∣ b+12 := by
    rw [hx,show K+1 = 4+(p+1) by unfold p; omega,pow_add]
    exact fun h => exactD ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 16)).mp h)
  have row : b%576 = 244 := by
    have d : 64 ∣ b+12 := dvd_trans (Nat.pow_dvd_pow 2 (show 6 ≤ K by omega)) low'
    have t : b ≡ 100 [MOD 9] := tern.of_dvd (Nat.pow_dvd_pow 3 (show 2 ≤ a by unfold a; omega))
    unfold Nat.ModEq at t
    omega
  exact ⟨b,X,by omega,row,low',ndiv,tern.of_dvd (Nat.pow_dvd_pow 3 (by unfold a; omega)),
    hx,by omega,dvd_trans (Nat.pow_dvd_pow 2 hp) low,
    dvd_trans (Nat.pow_dvd_pow 3 (by unfold a; omega)) tri.symm.dvd'⟩

open ThreeHeightSixGateCertificates
open MenuGateCertificates (Cls GateOk Other)
open Row224InsertedLevels (weight Rest)
open ThreeCompanionSevenRank (Cheap7)
open TriplingNineStackedThree (Bottom residueRank_224)
open ThreeLowPairRank (step)
open ThreeFourLevelRank (budget)
open private old_floor from Collatz.Community.Ledger.ThreeLevelFunctionRank
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates


/-! The actual price comparison. The inequality below also covers the
128 multiplier in residueRank_224. Compare MeetBookGates.price224_exact. -/

private theorem floor224 (b : ℕ) (row : b % 288 = 244) (cheap : Cheap7 b) :
    4617*b ≤ ThreeHeightSixRank.W b := by
  rcases cheap with ⟨r, h8⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
  · have nh6 : ¬Height6 b := by
      rintro ⟨bad, _⟩
      omega
    have d13 : ¬2^13 ∣ 56 + 72 * (b / 288) := by omega
    have d21 : ¬2^21 ∣ b - 20 := by omega
    have e6 : ThreeHeightSixRank.W b = ThreeCompanionSevenRank.W b :=
      ite_eq_left ⟨Or.inl ⟨r, h8⟩, nh6⟩
    have e7 : ThreeCompanionSevenRank.W b = ThreeDeepShiftRank.W b :=
      ite_eq_left (Or.inl ⟨r, h8⟩)
    have e8 : ThreeDeepShiftRank.W b = ThreeAllRowsDropRank.W b :=
      ite_eq_left (Or.inl ⟨r, h8⟩)
    have e9 : ThreeAllRowsDropRank.W b = ThreeHeightFourNineRank.W b :=
      ite_eq_left (Or.inl ⟨r, d13⟩)
    have e10 : ThreeHeightFourNineRank.W b = ThreeHeightFourTransferRank.W b :=
      ite_eq_left (Or.inl ⟨r, d21⟩)
    have e11 : ThreeHeightFourTransferRank.W b = 57 * ThreeSharedEndpointRank.W b :=
      ite_eq_right (by rintro ⟨bad, _⟩; omega)
    have e12 : 81 * b ≤ ThreeSharedEndpointRank.W b := by
      obtain ⟨k, rfl⟩ : ∃ k, b = 244 + 288 * k := ⟨b / 288, by omega⟩
      unfold ThreeSharedEndpointRank.W
      split
      · rename_i h
        rcases h with h | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd (Or.inl (by omega)) h
        · omega
        · omega
        · omega
      · split
        · rename_i h
          omega
        · rw [residueRank_224]
          split <;> omega
    rw [e6, e7, e8, e9, e10, e11]
    omega
  · omega
  · omega

private theorem row_at_zero {c : ℕ} (cheap : Cheap7 c) (six : ¬Height6 c)
    (lev : Row224InsertedLevels.level c = 0) : c%288 = 244 := by
  have old : Row314Closed.level c = 0 := by
    unfold Row224InsertedLevels.level at lev
    split at lev <;> omega
  unfold Row314Closed.level at old
  rw [ite_eq_right (by tauto : ¬(¬Cheap7 c ∨ Height6 c))] at old
  split_ifs at old
  unfold Row314Closed.Class314 Row314Closed.Low314 at *
  rcases cheap with h | ⟨row,h7,_⟩ | ⟨row,own,comp,seed⟩
  · exact h.1
  · apply False.elim
    exact six ⟨row, by omega, h7⟩
  · have le := Nat.mod_lt (c/288) (by decide : 0 < 32)
    interval_cases m : (c/288)%32 <;> omega

private theorem cheap_bottom {c : ℕ} (cheap : Cheap7 c) : Bottom c := by
  rcases cheap with h|h|h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)

private theorem forced_row {b c : ℕ} (row : b%576=244) (cheap : Cheap7 c)
    (six : ¬Height6 c) (strict : weight c < weight b) (size : b ≤ 1008*c) :
    c%288 = 244 ∧ c < b := by
  rw [Row224TwoAnchorDescent.level_price row] at strict
  change step budget ^ Row224InsertedLevels.level c * ThreeHeightSixRank.W c < _ at strict
  have lev : Row224InsertedLevels.level c = 0 := by
    by_contra h
    have big : 5000000 ≤ step budget ^ Row224InsertedLevels.level c := by
      apply le_trans (b := step budget ^ 1) (by decide)
      exact Nat.pow_le_pow_right (by decide : 0 < step budget) (by omega)
    have := Nat.mul_le_mul big (old_floor c (cheap_bottom cheap))
    omega
  have h := row_at_zero cheap six lev
  rw [lev,pow_zero,one_mul] at strict
  have := floor224 c h cheap
  exact ⟨h, by omega⟩

/-- The menu and parameter may depend on the caller. We only ask for the
strict cost test at this particular argument, including every listed gate. -/
def Pays (l : MenuGateCertificates.Leaf) (b : ℕ) : Prop :=
  ∃ (menu : List Cls) (k : ℕ), l.Valid menu ∧ value l.source k = b ∧
    ∀ g ∈ l.gates, weight (value g.form k) < weight b

private def budgetOf (l : MenuGateCertificates.Leaf) : ℕ :=
  l.clocks + (l.gates.map Gate.clocks).sum

private theorem first {l : MenuGateCertificates.Leaf} {b : ℕ} (pay : Pays l b) :
    (∃ i ≤ budgetOf l, shortcutStep^[i] b = shortcutStep^[i] (9*b-1)) ∨
    ∃ i ≤ budgetOf l, ∃ j ≤ budgetOf l, ∃ c : ℕ,
      Cheap7 c ∧ ¬Height6 c ∧ weight c < weight b ∧
      (shortcutStep^[i] b = shortcutStep^[j] c ∨
       shortcutStep^[i] b = shortcutStep^[j] (9*c-1)) := by
  obtain ⟨menu,k,⟨pos,prec,checks,path⟩,rfl,strict⟩ := pay
  have low := endpoint_value l.source l.clocks k prec
  have ic : l.clocks ≤ budgetOf l := Nat.le_add_right _ _
  cases hg : l.gates with
  | nil =>
    left
    refine ⟨l.clocks,ic,?_⟩
    rw [hg, connects] at path
    have eq := of_decide_eq_true path
    have upperPrec : 2^l.clocks ∣ (upper l.source).slope := dvd_mul_of_dvd_right prec _
    rw [low,eq,← endpoint_value _ _ _ upperPrec, upper_value _ _ pos]
  | cons g gs =>
    right
    rw [hg,List.all_cons] at checks
    have ok : GateOk menu l.source g := of_decide_eq_true (Bool.and_eq_true_iff.mp checks).1
    obtain ⟨gp,gc,safe,_⟩ := ok.1
    obtain ⟨cheap,six,_⟩ := safe_at safe k
    have bound : g.clocks ≤ budgetOf l := by
      simp only [budgetOf,hg,List.map_cons,List.sum_cons]
      omega
    refine ⟨l.clocks,ic,g.clocks,bound,value g.form k,cheap,six,
      strict g (by rw [hg]; simp),?_⟩
    rw [hg,connects] at path
    have eq : endpoint l.source l.clocks = g.entry :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp path).1
    rw [low,eq]
    cases dir : g.backwards
    · left
      rw [Gate.entry,dir]
      exact (endpoint_value _ _ _ gc).symm
    · right
      have up : 2^g.clocks ∣ (upper g.form).slope := dvd_mul_of_dvd_right gc _
      rw [Gate.entry,dir,← upper_value _ _ gp]
      exact (endpoint_value _ _ _ up).symm

private theorem excluded {D b X : ℕ} (row : b%576 = 244)
    (hx : b+12 = 16*X) (big : 256 ≤ X)
    (bin : 2^(D+6) ∣ X) (tri : 3^(D+9) ∣ X-7)
    (l : MenuGateCertificates.Leaf) (bd : budgetOf l ≤ D) : ¬ Pays l b := by
  intro pay
  rcases first pay with ⟨i,hi,hit⟩ | ⟨i,hi,j,hj,c,cheap,six,strict,hit⟩
  · have eq := contact_bounds hx big bin tri (hi.trans bd) (hi.trans bd) hit
    exact eq.2 (Or.inr ⟨by omega,by omega⟩)
  rcases hit with hit | hit
  · obtain ⟨size,miss⟩ := contact_bounds hx big bin tri (hi.trans bd) (hj.trans bd) hit
    obtain ⟨mode,lt⟩ := forced_row row cheap six strict (by omega)
    exact miss (Or.inl ⟨mode,by omega⟩)
  · obtain ⟨size,miss⟩ := contact_bounds hx big bin tri (hi.trans bd) (hj.trans bd) hit
    obtain ⟨mode,lt⟩ := forced_row row cheap six strict (by omega)
    exact miss (Or.inr ⟨by omega,by omega⟩)

/-- No finite book suffices. At every sufficiently deep exact binary
shell the missed buyers are unbounded and can be restricted to arbitrarily
many prescribed ternary digits of 100. -/
theorem no_finite_cover (book : List MenuGateCertificates.Leaf) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ M L : ℕ, ∃ b : ℕ,
      L < b ∧ Rest b ∧ b % 576 = 244 ∧
      2^K ∣ b + 12 ∧ ¬ 2^(K+1) ∣ b + 12 ∧ b ≡ 100 [MOD 3^M] ∧
      ∀ l ∈ book, ¬ Pays l b := by
  let D := (book.map budgetOf).sum
  refine ⟨D+10,?_⟩
  intro K hk M L
  obtain ⟨b,X,large,row,exactK,next,tern,hx,big,bin,tri⟩ := address D K M L hk
  refine ⟨b,large,Or.inl row,row,exactK,next,tern,?_⟩
  intro l mem
  exact excluded row hx big bin tri l
    (List.le_sum_of_mem (List.mem_map_of_mem mem))

/-! Controls on the payment definition. -/

open Row224InsertedLevels (menu3 menu34 four five seven level)
open private lower3 lower34 from Collatz.Community.Ledger.Row224InsertedLevels

private theorem pays_of_levels {l : MenuGateCertificates.Leaf} {menu : List Cls}
    {b n : ℕ} (row : b%288 = 244) (ok : l.Valid menu) (k : ℕ)
    (addr : l.base + l.step * (l.seed+l.period*k) = b)
    (low : ∀ {c}, Other menu c → level c < n) (up : level b = n) : Pays l b := by
  have form : value l.source k = b := by
    unfold value MenuGateCertificates.Leaf.source
    rw [← addr]
    ring
  refine ⟨menu,k,ok,form,?_⟩
  intro g mem
  have good : GateOk menu l.source g := of_decide_eq_true (List.all_eq_true.mp ok.2.2.1 g mem)
  obtain ⟨⟨pos,_,safe,base,stride⟩,mine⟩ := good
  let c := value g.form k
  have cp : 0 < c := by unfold c value; omega
  obtain ⟨cheap,six,unit⟩ := safe_at safe k
  have smaller : level c < level b := by rw [up]; exact low (MenuGateCertificates.mine_at mine k)
  have size : c ≤ budget*b := by
    rw [← form]
    unfold c value
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add base (Nat.mul_le_mul_right _ stride)
  have fee := ThreeHeightSixCallerWalletRank.tariff c cheap six cp unit
  have gap : ThreeLowPairRank.tariff*budget < step budget := Nat.lt_succ_self _
  have lp : 0 < step budget ^ level c := pow_pos (by decide : 0 < step budget) _
  have upperBound : step budget ^ level c * step budget ≤ step budget ^ level b := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide : 0 < step budget) smaller
  calc
    weight c ≤ step budget ^ level c * (ThreeLowPairRank.tariff*c) := Nat.mul_le_mul le_rfl fee
    _ ≤ step budget ^ level c * (ThreeLowPairRank.tariff*(budget*b)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
    _ = step budget ^ level c * (ThreeLowPairRank.tariff*budget*b) := by rw [Nat.mul_assoc ThreeLowPairRank.tariff]
    _ < step budget ^ level c * (step budget*b) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right gap (by omega : 0 < b)) lp
    _ = (step budget ^ level c*step budget)*b := (Nat.mul_assoc ..).symm
    _ ≤ weight b := Nat.mul_le_mul upperBound (old_floor b (Or.inl row))

/-- All three actual inserted families meet the strict definition. -/
theorem added_pays {b : ℕ} (h : Row224InsertedLevels.Added b) :
    Pays four b ∨ Pays five b ∨ Pays seven b := by
  have r : Row314LevelRemainder.Rest b := by
    unfold Row314LevelRemainder.Rest
    unfold Row224InsertedLevels.Added at h
    omega
  rcases h with h | h | h
  · left
    refine pays_of_levels (by omega) Row224InsertedLevels.valid.1 (b / 62208) ?_ lower3 ?_
    · change 1108+1152*(15+54*(b/62208)) = b
      omega
    · rw [Row224InsertedLevels.bottom r, Row224InsertedLevels.insert, ite_eq_left h]
  · right; left
    refine pays_of_levels (by omega) Row224InsertedLevels.valid.2.1 (b / 20736) ?_ lower34 ?_
    · change 1684+2304*(7+9*(b/20736)) = b
      omega
    · rw [Row224InsertedLevels.bottom r]; unfold Row224InsertedLevels.insert; split_ifs <;> omega
  · right; right
    refine pays_of_levels (by omega) Row224InsertedLevels.valid.2.2 (b / 27648) ?_ lower34 ?_
    · change 532+9216*(2+3*(b/27648)) = b
      omega
    · rw [Row224InsertedLevels.bottom r]; unfold Row224InsertedLevels.insert; split_ifs <;> omega

/-- Allowing equal prices even just for identical buyers would make
one clock-zero leaf cover the entire test class by self-purchase. -/
theorem weak_self_purchase :
    ∃ l : MenuGateCertificates.Leaf, l.Valid menu3 ∧ l.gates ≠ [] ∧
      ∀ b : ℕ, b%576 = 244 → ∃ k : ℕ, value l.source k = b ∧
        ∀ g ∈ l.gates, value g.form k = b ∧ Rest (value g.form k) ∧
          weight (value g.form k) ≤ weight b := by
  refine ⟨⟨244,576,0,1,0,[⟨⟨244,576⟩,0,false⟩]⟩,?_,by decide,?_⟩
  · refine ⟨by decide,by decide,by decide +kernel,?_⟩
    simp [connects, Gate.entry, Gate.exit, MenuGateCertificates.Leaf.source]
  intro b row
  refine ⟨b/576,?_,?_⟩
  · change 244 + 576*(b/576) = b
    omega
  intro g mem
  have eq : g = (⟨⟨244,576⟩,0,false⟩ : Gate) := List.mem_singleton.mp mem
  subst g
  have e : value ⟨244,576⟩ (b/576) = b := by change 244+576*(b/576) = b; omega
  exact ⟨e,by rw [e]; exact Or.inl row,by rw [e]⟩

#print axioms contact_bounds
#print axioms no_finite_cover
#print axioms added_pays
#print axioms weak_self_purchase

end CollatzConjecture.Row224MixedObstruction
