import Collatz.Community.Ledger.TriplingTiedGapOneBridge
import Collatz.Community.Ledger.TriplingTiedOddWidthNineteen
import Collatz.Community.Ledger.TriplingTiedSixExit

namespace CollatzConjecture.TriplingLowerFirstTiedTransport
open Function
set_option maxHeartbeats 2200000
open private shortGatePrice from Collatz.Community.Ledger.TriplingTiedGapOneBridge
open private firstRank nextRank from Collatz.Community.Ledger.TriplingTiedOddWidthNineteen
open private minusEightFundedPair from Collatz.Community.Ledger.TriplingTiedSixExit
private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y h : ℕ} (hit : shortcutStep^[h] x=y) : P x ↔ P y := by
  subst y
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- One pair of shortcuts sends e+4t to e+3t for each of the centers 1 and 2. -/
private theorem lap {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j t : ℕ) (e : ℕ) (he : e=1 ∨ e=2) :
    P (e+4^j*t) ↔ P (e+3^j*t) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have c : shortcutStep^[2] e=e ∧ shortcutSlope 2 e=3 := by
      rcases he with rfl|rfl <;> decide
    have hit := shortcutIterate_add_pow 2 e (4^j*t)
    rw [c.1,c.2] at hit
    rw [show e+4^(j+1)*t=e+2^2*(4^j*t) by rw [pow_succ]; ring,
      show e+3^(j+1)*t=e+3^j*(3*t) by rw [pow_succ]; ring]
    exact (label hp hit).trans (by simpa only [Nat.mul_left_comm] using ih (3*t))

/-- The nineteen bridge compares one terminal label with the smaller pure ternary phase. -/
private theorem evenExit {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B m u : ℕ} (hm : 9 ≤ m) (hu : Odd u)
    (cost : 33+96*(4^m*u) ≤ 27*B)
    (below : TriplingAgreementBelowWith W P B) :
    P (2+3*(3^m*u)) ↔ P (1+3*(3^m*u)) := by
  obtain ⟨r,rfl⟩ : ∃ r,m=r+9 := ⟨m-9,by omega⟩
  let v := 81*(3^r*u)
  have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=r)) hu.pos
  have cap := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 3 ≤ 4) r)
  have size : 33+25165824*(4^r*u) ≤ 27*B := by
    convert cost using 1
    rw [pow_add]; ring
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have fee : 38*(243*v)<B := by dsimp [v]; omega
  have raw : 19+8192*v<B := by dsimp [v]; omega
  have tern : 27∣v := ⟨3*(3^r*u),by dsimp [v]; ring⟩
  have gate := shortGatePrice hw tern raw
  have veq : v=3^(r+4)*u := by dsimp [v]; rw [pow_add]; ring
  rw [veq] at gate
  have link := triplingPositive_nineteenShortBridge hp (m:=r+4) (by omega) hu gate below
  have l : 3^(r+4+4)*u=81*v := by dsimp [v]; simp only [pow_add]; ring
  have h : 3^(r+4+6)*u=3*(243*v) := by dsimp [v]; simp only [pow_add]; ring
  rw [l,h] at link
  have pv : 0<v := by dsimp [v]; omega
  have small := TriplingInitialInterval38.initial_interval hp hw below
    (show 0<81*v by omega) ((show 38*(81*v)<B by omega).trans_le rank)
  have paid := TriplingInitialInterval38.initial_interval hp hw below
    (show 0<243*v by omega) (fee.trans_le rank)
  have zeq : 3^(r+9)*u=243*v := by dsimp [v]; rw [pow_add]; ring
  have zo : Odd (243*v) := zeq ▸ (((by decide : Odd (3:ℕ)).pow).mul hu)
  have step : shortcutStep (1+3*(243*v))=shortcutStep (243*v) := by
    obtain ⟨l,hl⟩:=zo
    clear * - hl
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega),shortcutStep,
      ite_eq_right (by rw [Nat.even_iff]; omega)]
    rw [Nat.add_comm 1]
  rw [zeq]
  exact link.symm.trans (small.trans (paid.symm.trans
    ((hp (243*v)).trans (step ▸ (hp (1+3*(243*v))).symm))))

/-- A light comparison at C or K handles the ordinary branch. The two charged branches
use the deep-zero and minus-eight comparisons at the same original budget. -/
private theorem oddExit {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B m u : ℕ} (hm : 8 ≤ m) (hu : Odd u) (unit : ¬ 3 ∣ u)
    (cost : 33+192*(4^m*u) ≤ 27*B)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B) :
    P (2+6*(3^m*u)) ↔ P (1+6*(3^m*u)) := by
  let z := 3^m*u
  let K := 1+3*z
  have hw := shallowAdaptiveTriplingWeight_compatible
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=m)) hu.pos
  have lo : shortcutStep (2+6*z)=K := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]; dsimp [K]; omega
  have up : shortcutStep (1+6*z)=3*K-1 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; dsimp [K]; omega
  change P (2+6*z) ↔ P (1+6*z)
  by_cases big : 13 ≤ m
  · obtain ⟨r,hr⟩ : ∃ r,m=r+13 := ⟨m-13,by omega⟩
    have cap := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 3 ≤ 4) r)
    have sz : 33+12884901888*(4^r*u) ≤ 27*B := by
      convert cost using 1
      rw [hr,pow_add]; ring
    have zz : z=1594323*(3^r*u) := by dsimp [z]; rw [hr,pow_add]; ring
    have po := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=r)) hu.pos
    have left := TriplingInitialInterval38.initial_interval hp hw below
      (n:=K) (by dsimp [K]; omega) ((show 38*K<B by clear * - sz zz po cap; dsimp [K]; omega).trans_le rank)
    have right := TriplingInitialInterval38.initial_interval hp hw below
      (n:=1+6*z) (by omega) ((show 38*(1+6*z)<B by clear * - sz zz po cap; omega).trans_le rank)
    exact (hp _).trans (lo ▸ left.trans right.symm)
  obtain ⟨r,hr⟩ : ∃ r,m=r+8 := ⟨m-8,by omega⟩
  have cap := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 3 ≤ 4) r)
  have zz : z=6561*(3^r*u) := by dsimp [z]; rw [hr,pow_add]; ring
  have sz : 33+12582912*(4^r*u) ≤ 27*B := by
    convert cost using 1
    rw [hr,pow_add]; ring
  have po := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=r)) hu.pos
  have fee : 10+64*z<B := by clear * - sz zz po cap; omega
  have tern : 81∣z := ⟨81*(3^r*u),by omega⟩
  have div27 : 27∣z := dvd_trans (by decide : 27∣81) tern
  have ktri : K%3=1 := by dsimp [K]; omega
  have conclude (both : (P K ↔ P 1) ∧ (P (2*K-1) ↔ P 1)) :
      P (2+6*z) ↔ P (1+6*z) := by
    have ident : 2*K-1=1+6*z := by dsimp [K]; omega
    rw [ident] at both
    exact (hp _).trans (lo ▸ both.1.trans both.2.symm)
  by_cases deep : 128∣K
  · exact conclude (TriplingTiedDeepBridge.fundedPair hp hw tern deep fee below)
  by_cases neg : K%1099511627776=1099511627768
  · have minus : 16384∣K+8 := by omega
    exact conclude (minusEightFundedPair hp hw ktri minus (by dsimp [K]; omega) below)
  have zo : Odd z := ((by decide : Odd (3:ℕ)).pow).mul hu
  have not13 : ¬1594323∣z := by
    intro hd
    have part := (pow_dvd_pow (3:ℕ) (show m+1 ≤ 13 by omega)).trans hd
    obtain ⟨v,hv⟩:=part
    dsimp [z] at hv; rw [pow_succ] at hv
    exact unit ⟨v, (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) (n:=m))
      (show 3^m*u=3^m*(3*v) by rw [hv]; ring))⟩
  let C := 1+4*z
  have cmp : P C ↔ P (9*C-1) := by
    by_cases free : TriplingFreePhaseBase C
    · obtain ⟨h,v,shape,odd,phase⟩:=free
      have base : 2^h*v=K := by dsimp [C,K] at *; omega
      apply triplingAgreement_of_freePhase hp shape odd phase
      rw [base]
      apply below K (by dsimp [K]; omega) (by dsimp [K]; obtain ⟨l,hl⟩:=div27; omega)
      rw [nextRank zo div27 not13 deep neg]
      exact (show K<B by dsimp [K]; omega).trans_le rank
    · apply below C (by dsimp [C]; omega) (by dsimp [C]; obtain ⟨l,hl⟩:=div27; omega)
      rw [firstRank zo div27 not13 deep free]
      exact (show C<B by dsimp [C]; omega).trans_le rank
  have lc : shortcutStep^[2] C=K := by
    change shortcutStep^[2] (1+2^2*z)=K
    rw [shortcutIterate_add_pow,show shortcutStep^[2] 1=1 by decide,
      show shortcutSlope 2 1=3 by decide]
  have uc : shortcutStep^[2] (9*C-1)=3*K-1 := by
    rw [show 9*C-1=0+2^2*(3*K-1) by dsimp [C,K]; omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 0=0 by decide,show shortcutSlope 2 0=1 by decide]; omega
  exact (hp _).trans (lo ▸ (label hp lc).symm.trans
    (cmp.trans ((label hp uc).trans (up ▸ (hp _).symm))))

/-- Transport the two positive-cycle labels using only comparisons priced at B. -/
theorem positive_run_comparison {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {M B : ℕ}
    (pos : 0<M) (trit : ¬ 3 ∣ M) (run : 131072 ∣ M) (budget : 33+96*M ≤ 27*B)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B) :
    P (2+3*M) ↔ P (1+3*M) := by
  obtain ⟨d,hd⟩ := run
  obtain ⟨a,u,odd,du⟩ := Nat.exists_eq_two_pow_mul_odd (show d≠0 by omega)
  have shape : M=2^(a+17)*u := by rw [hd,du,pow_add]; ring
  have unit : ¬ 3 ∣ u := by
    rintro ⟨v,hv⟩
    exact trit ⟨2^(a+17)*v,by rw [shape,hv]; ring⟩
  obtain ⟨m,em|om⟩ : ∃ m : ℕ, a+17=2*m ∨ a+17=2*m+1 :=
    ⟨(a+17)/2, by omega⟩
  · have eq : M=4^m*u := by
      rw [shape,em,pow_mul]; rfl
    have cost : 33+96*(4^m*u) ≤ 27*B := by omega
    have exit := evenExit hp shallowAdaptiveTriplingWeight_compatible (by omega : 9 ≤ m)
      odd cost below
    have left := lap hp m (3*u) 2 (Or.inr rfl)
    have right := lap hp m (3*u) 1 (Or.inl rfl)
    rw [show 2+3*M=2+4^m*(3*u) by rw [Nat.mul_left_comm,←eq],
      show 1+3*M=1+4^m*(3*u) by rw [Nat.mul_left_comm,←eq]]
    simpa only [Nat.mul_left_comm (3^m) 3] using left.trans
      ((by simpa only [Nat.mul_left_comm (3^m) 3] using exit :
        P (2+3^m*(3*u)) ↔ P (1+3^m*(3*u))).trans right.symm)
  · have eq : M=2*(4^m*u) := by
      rw [shape,om,pow_succ,pow_mul]; ring
    have cost : 33+192*(4^m*u) ≤ 27*B := by omega
    have exit := oddExit hp (by omega : 8 ≤ m) odd unit cost below
    have left := lap hp m (6*u) 2 (Or.inr rfl)
    have right := lap hp m (6*u) 1 (Or.inl rfl)
    rw [show 2+3*M=2+4^m*(6*u) by rw [Nat.mul_left_comm]; omega,
      show 1+3*M=1+4^m*(6*u) by rw [Nat.mul_left_comm]; omega]
    exact left.trans ((by simpa only [Nat.mul_left_comm (3^m) 6] using exit :
      P (2+3^m*(6*u)) ↔ P (1+3^m*(6*u))).trans right.symm)

/-- Every cofactor in the original lower-first progression with a positive run
of at least seventeen binary places satisfies the row comparison. -/
theorem agreement_of_positive_run {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (run : 131072 ∣ 5+81*k)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (19+288*k)) :
    P (17+243*k) ↔ P (16+243*k) := by
  have eq := positive_run_comparison hp (by omega : 0<5+81*k)
    (by omega : ¬3∣5+81*k) run (by omega) below
  convert eq using 2 <;> omega

#print axioms positive_run_comparison
#print axioms agreement_of_positive_run

end CollatzConjecture.TriplingLowerFirstTiedTransport
