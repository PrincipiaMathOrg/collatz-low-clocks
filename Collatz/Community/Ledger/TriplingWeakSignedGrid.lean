import Collatz.Community.Ledger.TriplingBareNegativeOne29
import Collatz.Community.Ledger.TriplingSignedPairsClock35

/-! # Conditional signed grids on every positive cofactor

The three baseline scaling laws fund the negative-one grade 30 and two
signed semigroups. The fourth law supplies two more negative-seventeen
seeds and negative-five grade 96. The final theorem uses the same four laws
at the original physical clock. The fixed return paths and seed joins come
from the construction recorded in n-4b39be8fb8.
-/

namespace CollatzConjecture.TriplingWeakSignedGrid

abbrev Scale := TriplingFiniteHighScalingBasis.Scale
abbrev R (P : ℕ → Prop) (r : ℕ) := P (r / 3^(padicValNat 3 r))

def min17 : ℕ → ℕ
  | 0 => 350 | 1 => 358 | 2 => 317 | 3 => 339
  | 4 => 347 | 5 => 348 | _ => 328

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))

private theorem flip {j : ℕ} (s : Scale P j) : TriplingBareNegativeOne48.Scale P j :=
  fun x hx odd unit => (s x hx odd unit).symm

include hp

private theorem iterate_label (m x : ℕ) : P x ↔ P (shortcutStep^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

private abbrev Clock (m A B c d : ℕ) : Prop :=
  c ≤ A ∧ d ≤ B ∧ 2^m ∣ A ∧
    shortcutStep^[m] (A-c)=B-d ∧ shortcutSlope m (A-c)*(A/2^m)=B

/-- The one-cofactor calculation and exact slope give the whole affine ray. -/
private theorem affine (m A B c d : ℕ) (clock : Clock m A B c d) (r : ℕ) (hr : 0 < r) :
    P (A*r-c) ↔ P (B*r-d) := by
  obtain ⟨cin,cout,divides,meet,slope⟩ := clock
  have muldiv := Nat.mul_div_cancel' divides
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hr
  have run := iterate_label hp m ((A-c)+2^m*((A/2^m)*v))
  rw [shortcutIterate_add_pow,meet] at run
  have lhs : A*(1+v)-c=A-c+2^m*((A/2^m)*v) := by
    rw [← Nat.mul_assoc,muldiv,Nat.mul_add,Nat.mul_one]
    omega
  have rhs : B*(1+v)-d=B-d+shortcutSlope m (A-c)*((A/2^m)*v) := by
    rw [← Nat.mul_assoc,slope,Nat.mul_add,Nat.mul_one]
    omega
  rwa [lhs,rhs]

omit hp in
private theorem scale_fixed {j : ℕ} (s : Scale P j) (A c r : ℕ) (hr : 0 < r)
    (hA : 6 ∣ A) (small : c < A) (odd : Odd c) (unit : ¬3 ∣ c) :
    P (A*r-c) ↔ P ((3^j*A)*r-3^j*c) := by
  have le : A ≤ A*r := by simpa using Nat.mul_le_mul_left A (show 1 ≤ r from hr)
  obtain ⟨k,hk⟩ := hA
  have mod : A*r=6*(k*r) := by rw [hk]; ring
  have pos : 0 < A*r-c := by omega
  have oc := Nat.odd_iff.mp odd
  have so : Odd (A*r-c) := by rw [Nat.odd_iff]; omega
  have su : ¬3 ∣ A*r-c := by omega
  simpa only [Nat.mul_sub,← Nat.mul_assoc] using (s _ pos so su).symm

private theorem minus_run (a t : ℕ) (ht : 0 < t) : P (2^a*t-1) ↔ P (3^a*t-1) := by
  induction a generalizing t with
  | zero => simp
  | succ a ih =>
    have pos : 0 < 2^a*t := Nat.mul_pos (pow_pos (by decide) _) ht
    have step : shortcutStep (2*(2^a*t)-1)=3*(2^a*t)-1 := by
      rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    have run := hp (2*(2^a*t)-1)
    rw [step,show 3*(2^a*t)=2^a*(3*t) by ring] at run
    rw [show 2^(a+1)*t=2*(2^a*t) by rw [pow_succ]; ring,
        show 3^(a+1)*t=3^a*(3*t) by rw [pow_succ]; ring]
    exact run.trans (ih _ (by omega))

private theorem ordinary_grade (H E r : ℕ) (hr : 0 < r) :
    P (2^H*3^E*r-1) ↔ P (3^(H+E)*r-1) := by
  simpa only [pow_add,Nat.mul_assoc] using
    minus_run hp H (3^E*r) (Nat.mul_pos (pow_pos (by decide) _) hr)

private theorem bare48 (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (H E r : ℕ) (hr : 0 < r) (h : 48 ≤ H+E) : P (2^H*3^E*r-1) ↔ R P r :=
  TriplingBareNegativeOne48.grade48 hp (flip s10) (flip s11) (flip s19) r H E hr h

/-- Both grade-48 comparisons use precisely the same natural input. -/
theorem smooth (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (a b r : ℕ) (hr : 0 < r) : R P (2^a*3^b*r) ↔ R P r := by
  have l := bare48 hp s10 s11 s19 48 0 (2^a*3^b*r) (by positivity) (by decide)
  have h := bare48 hp s10 s11 s19 (48+a) b r hr (by omega)
  simp only [pow_zero,Nat.mul_one,pow_add,Nat.mul_assoc] at l h
  simpa only [Nat.mul_assoc] using l.symm.trans h

private theorem extend (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (K : ℕ) (seed : ∀ r, 0 < r → (P (3^K*r-1) ↔ R P r))
    (H E r : ℕ) (hr : 0 < r) (hk : K ≤ H+E) : P (2^H*3^E*r-1) ↔ R P r := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
  have sm := smooth hp s10 s11 s19 0 d r hr
  simp only [pow_zero,Nat.one_mul] at sm
  have paid := (seed (3^d*r) (by positivity)).trans sm
  have run := ordinary_grade hp H E r hr
  rw [hd,pow_add] at run
  exact run.trans (by simpa only [Nat.mul_assoc] using paid)

set_option maxRecDepth 8000 in
/-- The same fifty-step exit pays two colours under the three baseline laws. -/
private theorem coloured29 (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (r : ℕ) (hr : 0<r) (colour : r%3≠2) : P (3^29*r-1) ↔ R P r := by
  let y := 2^50*r-17
  have bound : 17<2^50*r := lt_of_lt_of_le (by decide : 17<(2^50:ℕ))
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^50) hr)
  have add : y+17=2^50*r := Nat.sub_add_cancel bound.le
  have yp : 0<y := Nat.sub_pos_of_lt bound
  have bit := congrArg (·%2) add
  change (y+17)%2=(2^50*r)%2 at bit
  rw [Nat.add_mod,Nat.mul_mod,show (17:ℕ)%2=1 by decide,
      show (2^50:ℕ)%2=0 by decide,Nat.zero_mul] at bit
  have yo : Odd y := Nat.odd_iff.mpr ((Nat.mod_two_eq_zero_or_one y).resolve_left
    (fun zero => by rw [zero] at bit; contradiction))
  have trit := congrArg (·%3) add
  change (y+17)%3=(2^50*r)%3 at trit
  rw [Nat.add_mod,Nat.mul_mod,show (17:ℕ)%3=2 by decide,
      show (2^50:ℕ)%3=1 by decide,Nat.one_mul,Nat.mod_mod] at trit
  have trit_test (n q : ℕ) (a : (n%3+2)%3=q%3) (b : q%3≠2) : ¬3 ∣ n := by
    intro d
    rw [Nat.mod_eq_zero_of_dvd d] at a
    exact b a.symm
  have yu : ¬3 ∣ y := trit_test y r trit colour
  have exit := affine hp 50 (3^10*2^50) (3^29) (3^10*17) 1 (by decide +kernel) r hr
  have scaled : 3^10*y=(3^10*2^50)*r-3^10*17 := by dsimp only [y]; rw [Nat.mul_sub,Nat.mul_assoc]
  rw [←scaled] at exit
  exact exit.symm.trans ((s10 y yp yo yu).trans (TriplingBareNegativeOne29.ray_label hp s10 s11 s19 r hr))

/-- Every negative-one grade at least thirty is funded by the three baseline laws. -/
theorem negativeOne30 (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (H E r : ℕ) (hr : 0<r) (hK : 30≤H+E) : P (2^H*3^E*r-1) ↔ R P r := by
  apply extend hp s10 s11 s19 30 _ H E r hr hK
  intro v hv
  have seed := coloured29 hp s10 s11 s19 (3*v) (by omega) (by omega)
  have sm := smooth hp s10 s11 s19 0 1 v hv
  rw [show 3^30*v=3^29*(3*v) by ring]
  exact seed.trans (by simpa only [pow_zero,pow_one,Nat.one_mul] using sm)

private abbrev Paid (P : ℕ → Prop) (c H E : ℕ) : Prop :=
  ∀ r, 0<r → (P (2^H*3^E*r-c) ↔ R P r)

set_option maxRecDepth 8000 in
private theorem seed317 (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19) :
    Paid P 17 6 25 := by
  intro r hr
  have small := affine hp 6 (2^6*3^25) (3^30) 17 61 (by decide +kernel) r hr
  have large := affine hp 40 (3^10*(2^40*3)) (3^30) (3^10*1) 61 (by decide +kernel) r hr
  have scaled := scale_fixed s10 (2^40*3) 1 r hr (by decide) (by decide) (by decide) (by decide)
  have donor := negativeOne30 hp s10 s11 s19 40 1 r hr (by decide)
  exact small.trans (large.symm.trans (scaled.symm.trans donor))

private theorem add_weights (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (c H E a b : ℕ) (seed : Paid P c H E) : Paid P c (H+a) (E+b) := by
  intro r hr
  have paid := seed (2^a*3^b*r) (by positivity)
  rw [show 2^(H+a)*3^(E+b)*r=2^H*3^E*(2^a*3^b*r) by simp only [pow_add]; ring]
  exact paid.trans (smooth hp s10 s11 s19 a b r hr)

private theorem one_cycle (c m p : ℕ) (clock : Clock m (2^m) (3^p) c c) (H E : ℕ) :
    Paid P c (H+m) E ↔ Paid P c H (E+p) := by
  have edge (r : ℕ) (hr : 0<r) : P (2^(H+m)*3^E*r-c) ↔ P (2^H*3^(E+p)*r-c) := by
    rw [show 2^(H+m)*3^E*r=2^m*(2^H*3^E*r) by rw [pow_add]; ring,
        show 2^H*3^(E+p)*r=3^p*(2^H*3^E*r) by rw [pow_add]; ring]
    exact affine hp m _ _ c c clock _ (by positivity)
  exact ⟨fun s r hr => (edge r hr).symm.trans (s r hr),fun s r hr => (edge r hr).trans (s r hr)⟩

omit hp in
private theorem repeat_cycle (X : ℕ → ℕ → Prop) (m p : ℕ)
    (cycle : ∀ H E, X (H+m) E ↔ X H (E+p)) (H E q : ℕ) :
    X (H+m*q) E ↔ X H (E+p*q) := by
  induction q generalizing H with
  | zero => simp
  | succ q ih =>
    rw [show H+m*(q+1)=(H+m)+m*q by ring,show E+p*(q+1)=(E+p*q)+p by ring]
    exact (ih (H+m)).trans (cycle H (E+p*q))

private theorem normalized (c m p : ℕ) (clock : Clock m (2^m) (3^p) c c) (H E : ℕ) :
    Paid P c H E ↔ Paid P c (H+m*(E/p)) (E%p) := by
  have n := repeat_cycle (Paid P c) m p (one_cycle hp c m p clock) H (E%p) (E/p)
  rw [Nat.mod_add_div] at n
  exact n.symm

private theorem same5 (H E h e : ℕ) (grade : 2*H+3*E=2*h+3*e) :
    Paid P 5 H E ↔ Paid P 5 h e := by
  have u := normalized hp 5 3 2 (by decide +kernel) H E
  have v := normalized hp 5 3 2 (by decide +kernel) h e
  have weight (a b : ℕ) : (2*a+3*b)%2=b%2 := by
    rw [show 2*a+3*b=b+2*(a+b) by ring]
    simp
  have rem : E%2=e%2 := by rw [←weight H E,←weight h e,grade]
  rw [show H+3*(E/2)=h+3*(e/2) by omega,rem] at u
  exact u.trans v.symm

private theorem same17 (H E h e : ℕ) (grade : 7*H+11*E=7*h+11*e) :
    Paid P 17 H E ↔ Paid P 17 h e := by
  have u := normalized hp 17 11 7 (by decide +kernel) H E
  have v := normalized hp 17 11 7 (by decide +kernel) h e
  have weight (a b : ℕ) : (2*(7*a+11*b))%7=b%7 := by
    rw [show 2*(7*a+11*b)=b+7*(2*a+3*b) by ring]
    simp
  have rem : E%7=e%7 := by rw [←weight H E,←weight h e,grade]
  rw [show H+11*(E/7)=h+11*(e/7) by omega,rem] at u
  exact u.trans v.symm

private theorem grow (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (c p m H E h e : ℕ) (seed : Paid P c h e)
    (same : ∀ H E h e, p*H+m*E=p*h+m*e → (Paid P c H E ↔ Paid P c h e))
    (grade : ∃ a b : ℕ, p*H+m*E=p*h+m*e+p*a+m*b) : Paid P c H E := by
  obtain ⟨a,b,eq⟩ := grade
  apply (same H E (h+a) (e+b) (by rw [eq]; ring)).mpr
  exact add_weights hp s10 s11 s19 c h e a b seed

/-- The grade-317 signed ray and its complete three-law semigroup. -/
theorem negativeSeventeenThreeLaws (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (H E r : ℕ) (hr : 0<r) (hK : ∃ a b : ℕ, 7*H+11*E=317+7*a+11*b) :
    P (2^H*3^E*r-17) ↔ R P r :=
  grow hp s10 s11 s19 17 7 11 H E 6 25 (seed317 hp s10 s11 s19) (same17 hp) hK r hr

private theorem seed95 (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19) :
    Paid P 5 34 9 := fun r hr => (TriplingSignedPairsClock35.pair95 hp s10 r hr).trans
      (TriplingBareNegativeOne29.ray_label hp s10 s11 s19 r hr)

/-- This three-law semigroup contains grade 95 and every grade at least 97. -/
theorem negativeFiveThreeLaws (s10 : Scale P 10) (s11 : Scale P 11) (s19 : Scale P 19)
    (H E r : ℕ) (hr : 0<r) (hK : ∃ a b : ℕ, 2*H+3*E=95+2*a+3*b) :
    P (2^H*3^E*r-5) ↔ R P r :=
  grow hp s10 s11 s19 5 2 3 H E 34 9 (seed95 hp s10 s11 s19) (same5 hp) hK r hr
private theorem seed347 (s10 : Scale P 10) (s11 : Scale P 11) (s12 : Scale P 12)
    (s19 : Scale P 19) : Paid P 17 48 1 := by
  intro r hr
  have donor := negativeSeventeenThreeLaws hp s10 s11 s19 10 25 r hr ⟨4,0,by decide⟩
  exact (TriplingSignedPairsClock35.pair347 hp s12 r hr).trans donor

private theorem seed348 (s10 : Scale P 10) (s11 : Scale P 11) (s12 : Scale P 12)
    (s19 : Scale P 19) : Paid P 17 1 31 := by
  intro r hr
  exact (TriplingSignedPairsClock35.pair348 hp s12 r hr).trans
    (TriplingBareNegativeOne29.ray_label hp s10 s11 s19 r hr)

/-- The fourth law adds the even seed 96 to the negative-five grid. -/
theorem negativeFiveFourLaws (s10 : Scale P 10) (s11 : Scale P 11) (s12 : Scale P 12)
    (s19 : Scale P 19) (H E r : ℕ) (hr : 0<r) (hK : 95≤2*H+3*E) :
    P (2^H*3^E*r-5) ↔ R P r := by
  let K := 2*H+3*E
  by_cases odd : K%2=1
  · apply negativeFiveThreeLaws hp s10 s11 s19 H E r hr
    refine ⟨K/2-47,0,?_⟩
    change K=95+2*(K/2-47)+3*0
    change 95≤K at hK
    omega
  have donor := add_weights hp s10 s11 s19 17 48 1 1 0 (seed347 hp s10 s11 s12 s19)
  have seed : Paid P 5 33 10 := fun v hv => (TriplingSignedPairsClock35.pair96 hp s10 v hv).trans (donor v hv)
  apply grow hp s10 s11 s19 5 2 3 H E 33 10 seed (same5 hp) _ r hr
  refine ⟨K/2-48,0,?_⟩
  change K=96+2*(K/2-48)+3*0
  change 95≤K at hK
  omega

omit hp in
private theorem cover17 (K : ℕ) (bound : min17 (K%7)≤K) :
    (∃ a b : ℕ, K=317+7*a+11*b) ∨ (∃ a b : ℕ, K=347+7*a+11*b) ∨
      (∃ a b : ℕ, K=348+7*a+11*b) := by
  generalize eq : K%7=i at bound
  have hi : i<7 := by rw [←eq]; exact Nat.mod_lt _ (by decide)
  have divide := Nat.mod_add_div K 7
  rw [eq] at divide
  interval_cases i <;> norm_num [min17] at bound
  · exact Or.inl ⟨K/7-50,3,by omega⟩
  · exact Or.inr (Or.inl ⟨K/7-51,1,by omega⟩)
  · exact Or.inl ⟨K/7-45,0,by omega⟩
  · exact Or.inl ⟨K/7-48,2,by omega⟩
  · exact Or.inr (Or.inl ⟨K/7-49,0,by omega⟩)
  · exact Or.inr (Or.inr ⟨K/7-49,0,by omega⟩)
  · exact Or.inl ⟨K/7-46,1,by omega⟩

/-- The residue minima preserve the entire union of the three funded semigroups. -/
theorem negativeSeventeenFourLaws (s10 : Scale P 10) (s11 : Scale P 11) (s12 : Scale P 12)
    (s19 : Scale P 19) (H E r : ℕ) (hr : 0<r) (hK : min17 ((7*H+11*E)%7)≤7*H+11*E) :
    P (2^H*3^E*r-17) ↔ R P r := by
  rcases cover17 _ hK with old | mid | high
  · exact negativeSeventeenThreeLaws hp s10 s11 s19 H E r hr old
  · exact grow hp s10 s11 s19 17 7 11 H E 48 1 (seed347 hp s10 s11 s12 s19) (same17 hp) mid r hr
  · exact grow hp s10 s11 s19 17 7 11 H E 1 31 (seed348 hp s10 s11 s12 s19) (same17 hp) high r hr

private theorem halves (a t : ℕ) : P (2^a*t) ↔ P t := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : shortcutStep (2*(2^a*t))=2^a*t := by
      rw [shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
      omega
    rw [show 2^(a+1)*t=2*(2^a*t) by rw [pow_succ]; ring]
    exact ((hp _).trans (by rw [h])).trans ih

omit hp in
private theorem strip_unit (r : ℕ) (unit : ¬3 ∣ r) : R P r ↔ P r := by
  have fact := Nat.divMaxPow_mul_pow_padicValNat 3 r
  cases exp : padicValNat 3 r with
  | zero => simp [R,exp]
  | succ b =>
    rw [exp,pow_succ] at fact
    exact (unit ⟨r.divMaxPow 3*3^b, fact.symm.trans (by ring)⟩).elim

set_option maxRecDepth 8000 in
/-- Every physical clock at least 36, including the phase-guarded boundary. -/
theorem physical_ge36 (s10 : Scale P 10) (s11 : Scale P 11) (s12 : Scale P 12)
    (s19 : Scale P 19) (k A r : ℕ) (hr : 0<r) (odd : Odd r) (hA : 36≤A)
    (clock : 243*(5+144*k)+1=2^A*r) :
    (P (5+144*k) ↔ P r) ∧ (P (10+288*k) ↔ P (9*(10+288*k)-1)) := by
  let w := 5+144*k
  have wp : 0<w := by dsimp [w]; omega
  have wo : Odd w := by rw [Nat.odd_iff]; dsimp [w]; omega
  have wu : ¬3 ∣ w := by dsimp [w]; omega
  have ru : ¬3 ∣ r := by
    intro d
    have bad := dvd_mul_of_dvd_right d (2^A)
    rw [←clock] at bad
    omega
  have split (j : ℕ) (hj : j≤A) : 2^A*r=2^j*(2^(A-j)*r) := by
    rw [←Nat.mul_assoc,←pow_add,show j+(A-j)=A by omega]
  have scaled : 3^12*w=(3^7*2^19)*(2^(A-19)*r)-3^7 := by
    have original : 243*w+1=2^19*(2^(A-19)*r) := clock.trans (split 19 (by omega))
    have coeff : (3^7*2^19)*(2^(A-19)*r)=3^12*w+3^7 := calc
      _=3^7*(2^19*(2^(A-19)*r)) := Nat.mul_assoc _ _ _
      _=3^7*(243*w+1) := congrArg _ original.symm
      _=_ := by ring
    rw [coeff,Nat.add_sub_cancel]
  have path := affine hp 19 (3^7*2^19) (3^12) (3^7) 1 (by decide +kernel) (2^(A-19)*r) (by positivity)
  rw [←scaled,show 3^12*(2^(A-19)*r)=2^(A-19)*3^12*r by ring] at path
  have grade : P (2^(A-19)*3^12*r-1) ↔ R P r := by
    by_cases boundary : A=36
    · subst A
      have residue := congrArg (·%3) clock
      change (243*(5+144*k)+1)%3=(2^36*r)%3 at residue
      rw [show 243*(5+144*k)+1=1+3*(81*(5+144*k)) by ring,
          Nat.add_mul_mod_self_left,Nat.mul_mod,show (2^36:ℕ)%3=1 by decide,
          Nat.one_mul,Nat.mod_mod] at residue
      have colour : r%3≠2 := by intro bad; rw [bad] at residue; contradiction
      have positive : 0<r := by have := Nat.odd_iff.mp odd; omega
      exact (ordinary_grade hp 17 12 r hr).trans (coloured29 hp s10 s11 s19 r positive colour)
    · exact negativeOne30 hp s10 s11 s19 (A-19) 12 r hr (by omega)
  have base : P w ↔ P r := (s12 w wp wo wu).symm.trans (path.trans (grade.trans (strip_unit r ru)))
  have lower : P (10+288*k) ↔ P w := by
    rw [show 10+288*k=2^1*w by dsimp only [w]; ring]
    exact halves hp 1 w
  have upper := affine hp 5 2592 2187 2503 2111 (by decide +kernel) (k+1) (by omega)
  have end_clock : 243*(5+144*k)+1=2^4*(2^(A-4)*r) := clock.trans (split 4 (by omega))
  rw [show 2592*(k+1)-2503=9*(10+288*k)-1 by omega,
      show 2187*(k+1)-2111=2^(A-4)*r by norm_num1 at end_clock; omega] at upper
  exact ⟨base,(lower.trans base).trans (upper.trans (halves hp (A-4) r)).symm⟩

#print axioms smooth
#print axioms negativeOne30
#print axioms negativeSeventeenThreeLaws
#print axioms negativeFiveThreeLaws
#print axioms negativeFiveFourLaws
#print axioms negativeSeventeenFourLaws
#print axioms physical_ge36

end CollatzConjecture.TriplingWeakSignedGrid
