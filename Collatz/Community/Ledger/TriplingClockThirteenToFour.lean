import Mathlib
import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture.TriplingClockThirteenToFour
open Function

private theorem labelAt {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (i n : ℕ) :
    P n ↔ P (shortcutStep^[i] n) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem evenLabel {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2*n) ↔ P n := by
  have e : Even (2*n) := ⟨n,by omega⟩
  simpa [shortcutStep,e] using hp (2*n)

private theorem halve {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (k a : ℕ) :
    P (2^k*a) ↔ P a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2^(k+1)*a=2*(2^k*a) by rw [pow_succ];ring]
    exact (evenLabel hp _).trans ih

private theorem oddLabel {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {y : ℕ} (hy : 0 < y) : P (2*y-1) ↔ P (3*y-1) := by
  have he : ¬Even (2*y-1) := by rintro ⟨t,ht⟩;omega
  simpa only [shortcutStep,ite_eq_right he,show (3*(2*y-1)+1)/2=3*y-1 by omega] using hp (2*y-1)

private theorem oddRun {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (k a : ℕ) (ha : 0 < a) : P (2^k*a-1) ↔ P (3^k*a-1) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have start := oddLabel hp (Nat.mul_pos (by positivity : 0 < 2^k) ha)
    rw [show 2^(k+1)*a=2*(2^k*a) by rw [pow_succ]; ring,
        show 3^(k+1)*a=3^k*(3*a) by rw [pow_succ]; ring]
    exact start.trans (by simpa only [Nat.mul_left_comm] using ih (3*a) (by omega))

private theorem crest {t u v : ℕ} (odd : Odd v) (physical : 3^(t+7)*u=1+8192*v) :
    ∃ j : ℕ, 3^t*u=16163+16384*j := by
  have eq : 2187*(3^t*u)=1+8192*v := by
    simpa only [pow_add,show (3:ℕ)^7=2187 by decide,Nat.mul_right_comm,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using physical
  have residue : 2187*(3^t*u) ≡ 2187*16163 [MOD 16384] := by
    change 2187*(3^t*u)%16384=8193
    rw [eq]
    obtain ⟨a,ha⟩ := odd
    omega
  have x := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 2187) residue
  have xr : (3^t*u)%16384=16163 := x
  exact ⟨(3^t*u)/16384,by rw [←xr,Nat.mod_add_div]⟩

private theorem join (k j : ℕ) (hk : k=4 ∨ k=5) :
    shortcutStep^[14] (9*3^k*(16163+16384*j)-1) =
      shortcutStep^[14] (9*(16163+16384*j)-1) := by
  have rhs : 9*(16163+16384*j)-1=145466+2^14*(9*j) := by omega
  rw [rhs,shortcutIterate_add_pow,
      show shortcutStep^[14] 145466=6473 by decide,show shortcutSlope 14 145466=729 by decide]
  rcases hk with rfl|rfl
  · rw [show 9*3^4*(16163+16384*j)-1=11782826+2^14*(729*j) by omega,shortcutIterate_add_pow,
        show shortcutStep^[14] 11782826=6473 by decide,show shortcutSlope 14 11782826=9 by decide]
    omega
  · rw [show 9*3^5*(16163+16384*j)-1=35348480+2^14*(2187*j) by omega,shortcutIterate_add_pow,
        show shortcutStep^[14] 35348480=6473 by decide,show shortcutSlope 14 35348480=3 by decide]
    omega

/-- In both deep phases, dropping four or five binary factors preserves the entire
comparison by ordinary orbit joins. It uses neither a rank nor an induction hypothesis. -/
theorem comparisonIff {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {t k u v : ℕ} (hk : k=4 ∨ k=5) (odd : Odd v) (physical : 3^(t+7)*u=1+8192*v) :
    (P (2^(t+k)*u) ↔ P (9*(2^(t+k)*u)-1)) ↔
    (P (2^t*u) ↔ P (9*(2^t*u)-1)) := by
  have hu : 0 < u := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at physical;omega
  obtain ⟨j,crestEq⟩ := crest odd physical
  have low : P (2^(t+k)*u) ↔ P (2^t*u) := by
    rw [show 2^(t+k)*u=2^k*(2^t*u) by rw [pow_add];ring]
    exact halve hp _ _
  have left := oddRun hp (t+k) (9*u) (by omega)
  have right := oddRun hp t (9*u) (by omega)
  rw [show 2^(t+k)*(9*u)=9*(2^(t+k)*u) by ring,
      show 3^(t+k)*(9*u)=9*3^k*(3^t*u) by rw [pow_add];ring,crestEq] at left
  rw [show 2^t*(9*u)=9*(2^t*u) by ring,show 3^t*(9*u)=9*(3^t*u) by ring,crestEq] at right
  have h := labelAt hp 14 (9*3^k*(16163+16384*j)-1)
  rw [join k j hk] at h
  exact iff_congr low (left.trans (h.trans ((labelAt hp 14 _).symm.trans right.symm)))

/-- The reduced comparison always has exact upper clock four at phase t+3.
For an admitted original parent, its residue is 4 (four dropped factors)
or 2 (five dropped factors). -/
theorem reducedCoordinates {t k u v : ℕ} (hk : k=4 ∨ k=5) (odd : Odd v)
    (physical : 3^(t+7)*u=1+8192*v) (adm : (2^(t+k)*u)%9=1) :
    (∃ w : ℕ, Odd w ∧ 3^(t+3)*u=1+2^4*w) ∧
      (2^t*u)%9=(if k=4 then 4 else 2) := by
  obtain ⟨j,e⟩ := crest odd physical
  constructor
  · have scale : 3^(t+3)*u=27*(3^t*u) := by rw [pow_add];ring
    rw [scale,e]
    exact ⟨(27*(16163+16384*j)-1)/16, Nat.odd_iff.mpr (by omega),by omega⟩
  · rw [show 2^(t+k)*u=2^k*(2^t*u) by rw [pow_add];ring,Nat.mul_mod] at adm
    have ht := Nat.mod_lt (2^t*u) (by decide : 0 < 9)
    rcases hk with rfl|rfl
    · change (2^t*u)%9=4
      norm_num at adm
      omega
    · change (2^t*u)%9=2
      norm_num at adm
      omega


/-- None of the original tariffs applies to the smaller parent on the nine deep
outstanding rows. Its original induction hypothesis is available even though
its residue modulo nine prevents calling it directly as an admitted helper. -/
theorem originalPrice {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {t k u v : ℕ} (lo : 4 ≤ t) (hi : t < 40) (hk : k=4 ∨ k=5) (ou : Odd u) (odd : Odd v)
    (physical : 3^(t+7)*u=1+8192*v) (adm : (2^(t+k)*u)%9=1) : W (2^t*u)=2^t*u := by
  let c := 2^t*u
  obtain ⟨_,r⟩ := reducedCoordinates hk odd physical adm
  have mod9 : c%9=4 ∨ c%9=2 := by dsimp [c]; rw [r]; split <;> simp
  have small : 16∣c := (pow_dvd_pow 2 lo).trans (dvd_mul_right _ u)
  have mod16 := Nat.mod_eq_zero_of_dvd small
  have not40 : ¬1099511627776∣c := by
    intro div
    have step : 2^(t+1)∣c := (pow_dvd_pow 2 (show t+1 ≤ 40 by omega)).trans div
    obtain ⟨z,eq⟩ := step
    change 2^t*u=2^(t+1)*z at eq
    rw [pow_succ,Nat.mul_assoc] at eq
    have ueq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^t) eq
    obtain ⟨a,ha⟩ := ou
    omega
  have ne0 : c%1099511627776≠0 := fun h => not40 (Nat.dvd_of_mod_eq_zero h)
  have light : extendedTriplingWeight c=c := by
    unfold extendedTriplingWeight
    have low (m r : ℕ) (dm : 16∣m) (off : r%16≠0) : c%m≠r := by
      intro eq
      have h := congrArg (fun z:ℕ => z%16) eq
      rw [Nat.mod_mod_of_dvd _ dm,mod16] at h
      exact off h.symm
    have tern (z : ℕ) (eq : z%9=1) : c%4782969≠z := by
      intro bad
      have hh := congrArg (fun n:ℕ => n%9) bad
      rw [Nat.mod_mod_of_dvd _ (by decide : 9∣4782969),eq] at hh
      omega
    simp only [low 8192 2031 (by decide) (by decide),low 16 1 (by decide) (by decide),
      tern 1 (by decide),tern 4782952 (by decide),low 1099511627776 1099511627759 (by decide) (by decide),
      low 1099511627776 1099511627768 (by decide) (by decide),low 1099511627776 1099511627775 (by decide) (by decide),
      ne0,ite_false,one_mul]
  have small4 : c%4=0 := Nat.mod_eq_zero_of_dvd ((by decide : 4∣16).trans small)
  have off : c%262144≠194543 := by
    intro bad
    have hh := congrArg (fun n:ℕ => n%16) bad
    rw [Nat.mod_mod_of_dvd _ (by decide : 16∣262144),mod16] at hh
    contradiction
  exact Nat.le_antisymm (hw.2.2 c light (Or.inl (by omega)) off)
    ((extendedTriplingWeight_ge c).trans (hw.1 c))

theorem inheritsBelow {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {t k u v : ℕ} (lo : 4 ≤ t) (hi : t < 40) (hk : k=4 ∨ k=5) (ou : Odd u) (odd : Odd v)
    (physical : 3^(t+7)*u=1+8192*v) (adm : (2^(t+k)*u)%9=1)
    (below : TriplingAgreementBelowWith W P (2^(t+k)*u)) : TriplingAgreementBelowWith W P (2^t*u) := by
  have price := originalPrice hw lo hi hk ou odd physical adm
  have small : 2^t*u ≤ 2^(t+k)*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have room := small.trans ((extendedTriplingWeight_ge _).trans (hw.1 _))
  rw [←price] at room
  intro c cp ca fee
  exact below c cp ca (fee.trans_le room)



/-- Both upper arms have the same explicit ordinary landing at (3v+1)/2.
This formula exposes an odd affine stride when the physical cofactor varies. -/
theorem upperCrest {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {t k u v : ℕ} (hk : k=4 ∨ k=5) (odd : Odd v) (physical : 3^(t+7)*u=1+8192*v) :
    P (9*(2^(t+k)*u)-1) ↔ P ((3*v+1)/2) := by
  obtain ⟨j,xeq⟩ := crest odd physical
  have hu : 0 < u := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at physical;omega
  have r := oddRun hp (t+k) (9*u) (by omega)
  rw [show 2^(t+k)*(9*u)=9*(2^(t+k)*u) by ring,
      show 3^(t+k)*(9*u)=9*3^k*(3^t*u) by rw [pow_add];ring,xeq] at r
  have m := labelAt hp 14 (9*3^k*(16163+16384*j)-1)
  rw [join k j hk,show 9*(16163+16384*j)-1=145466+2^14*(9*j) by omega,
      shortcutIterate_add_pow,show shortcutStep^[14] 145466=6473 by decide,
      show shortcutSlope 14 145466=729 by decide] at m
  have z : 2187*(3^t*u)=1+8192*v := by
    simpa only [pow_add,show (3:ℕ)^7=2187 by decide,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using physical
  rw [xeq] at z
  exact r.trans (by convert m using 2;omega)

theorem lowerPaid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {d u : ℕ} (hd : 6 ≤ d) (hu : 0 < u)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P 1 := by
  have space : 38 < 2^d := (by decide : 38 < 2^6).trans_le (Nat.pow_le_pow_right (by decide) hd)
  exact (halve hp d u).trans (TriplingInitialInterval38.initial_interval hp hw below hu
    ((Nat.mul_lt_mul_of_pos_right space hu).trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

#print axioms upperCrest

/-- The nine deep physical holdouts expressed as smaller clock-four depth and binary shift.
In a pair (t,k), the original upper depth is t+k and the original phase is t+7. -/
def nine : List (ℕ×ℕ) :=
  [(17,4),(19,5),(26,4),(28,5),(31,4),(32,4),(33,5),(34,5),(35,4)]

theorem originalCoordinates :
    nine.map (fun p => (p.1+p.2,p.1+7)) =
      [(21,24),(24,26),(30,33),(33,35),(35,38),(36,39),(38,40),(39,41),(39,42)] := rfl

/-- The original comparison at each of the nine deep holdouts is exactly a smaller
clock-four comparison, with its *own* original Below inherited from the true outer
parent. No argument claiming the smaller nonadmitted comparison is assumed here. -/
theorem nineReceivers {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {t k u v : ℕ} (row : (t,k)∈nine) (ou : Odd u) (ov : Odd v)
    (physical : 3^(t+7)*u=1+8192*v) (adm : (2^(t+k)*u)%9=1)
    (below : TriplingAgreementBelowWith W P (2^(t+k)*u)) :
    (∃ w : ℕ,Odd w ∧ 3^(t+3)*u=1+2^4*w) ∧
    (2^t*u)%9=(if k=4 then 4 else 2) ∧ W (2^t*u)=2^t*u ∧
    TriplingAgreementBelowWith W P (2^t*u) ∧
    ((P (2^(t+k)*u) ↔ P (9*(2^(t+k)*u)-1)) ↔ (P (2^t*u) ↔ P (9*(2^t*u)-1))) := by
  have h : (4 ≤ t ∧ t < 40 ∧ (k=4 ∨ k=5)) := by
    have tab : ∀ p∈nine, 4 ≤ p.1 ∧ p.1 < 40 ∧ (p.2=4 ∨ p.2=5) := by decide
    exact tab _ row
  obtain ⟨depth,res⟩ := reducedCoordinates h.2.2 ov physical adm
  exact ⟨depth,res,originalPrice hw h.1 h.2.1 h.2.2 ou ov physical adm,
    inheritsBelow hw h.1 h.2.1 h.2.2 ou ov physical adm below,comparisonIff hp h.2.2 ov physical⟩
#print axioms nineReceivers

#print axioms originalPrice
#print axioms inheritsBelow

#print axioms comparisonIff
#print axioms reducedCoordinates
end CollatzConjecture.TriplingClockThirteenToFour
