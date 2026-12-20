import Collatz.Community.Ledger.TriplingSparseFirstContact
import Collatz.Community.Ledger.TriplingOneFamilyOriginalBelowInterval
import Mathlib.Tactic.Primality.Lucas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ClearExcept

namespace CollatzConjecture.TriplingSparseExponentialTerminals
open Mathlib.Tactic.Primality
private abbrev modBase : ℕ := 3^56
abbrev residue : ℕ := 1092770268247538770848565

private theorem eqpow (e v : ℕ) (h : powMod 2 e modBase=v) :
    (2:ZMod modBase)^e=(v:ZMod modBase) := by
  change ((2:ℕ):ZMod modBase)^e=(v:ZMod modBase)
  rw [←Nat.cast_pow,←ZMod.natCast_mod,←powMod_def,h]

theorem exponent_iff (t : ℕ) :
    Nat.ModEq modBase (2^(42+162*t)) 199 ↔ t%3^51=residue := by
  let A : ZMod modBase := 2^162
  have large : A^(3^51)=1 := by
    change ((2:ZMod modBase)^162)^(3^51)=1
    rw [←pow_mul]; exact (eqpow _ 1 (by decide +kernel)).trans (by norm_num)
  have short : A^(3^50)≠1 := by
    change ((2:ZMod modBase)^162)^(3^50)≠1
    rw [←pow_mul]
    have h := eqpow (162*3^50) (powMod 2 (162*3^50) modBase) rfl
    rw [h]; decide +kernel
  have ord : orderOf A=3^51 := orderOf_eq_prime_pow (p:=3) (n:=50) short large
  have finite : IsOfFinOrder A := isOfFinOrder_iff_pow_eq_one.mpr ⟨3^51,by decide,large⟩
  have value : (2:ZMod modBase)^42 * A^residue=199 := by
    change (2:ZMod modBase)^42*((2:ZMod modBase)^162)^residue=199
    rw [←pow_mul,←pow_add]; exact (eqpow _ 199 (by decide +kernel)).trans (by norm_num)
  have unit := (ZMod.unitOfCoprime 2 (show Nat.Coprime 2 modBase from (by decide : Nat.Coprime 2 3).pow_right _)).isUnit.pow 42
  change IsUnit ((2:ZMod modBase)^42) at unit
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_mul]
  change ((2:ZMod modBase)^42 * A^t = (199:ZMod modBase)) ↔ _
  rw [←value,unit.mul_right_inj,finite.pow_eq_pow_iff_modEq,ord]
  change t%3^51=residue%3^51 ↔ _
  rw [show residue%3^51=residue by decide]

theorem chart (t : ℕ) :
    ∃ k : ℕ, 2^(37+162*t)=27*(10+144*k)+2 := by
  have h : Nat.ModEq 3888 (2^(37+162*t)) 272 := by
    induction t with
    | zero => decide +kernel
    | succ t ih =>
      rw [show 37+162*(t+1)=(37+162*t)+162 by omega,pow_add]
      exact (ih.mul_right (2^162)).trans (by decide +kernel)
  change 2^(37+162*t)%3888=272%3888 at h
  have d := Nat.mod_add_div (2^(37+162*t)) 3888
  refine ⟨2^(37+162*t)/3888,?_⟩
  omega

private theorem remove_factor (n x d : ℕ) (hn : n=27*x+199) :
    Nat.ModEq (27*d) n 199 ↔ d ∣ x := by
  have eq : n=27*x+199 := hn
  rw [eq,show 199=27*0+199 by rfl]
  constructor
  · intro h
    have r := Nat.ModEq.add_right_cancel' 199 h
    have rd : 27*d ∣ 27*x := Nat.modEq_zero_iff_dvd.mp r
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 27) rd
  · intro h
    have hd := Nat.mul_dvd_mul_left 27 h
    exact hd.modEq_zero_nat.add_right 199

theorem upper_tail_iff (t B : ℕ) (shape : 27*B+2=2^(37+162*t)) (bp : 0 < B) :
    3^53 ∣ 32*B-5 ↔ t%3^51=residue := by
  have ee : 2^(42+162*t)=27*(32*B-5)+199 := by
    rw [show 42+162*t=5+(37+162*t) by omega,pow_add,←shape]; omega
  exact (remove_factor _ _ (3^53) ee).symm.trans (exponent_iff t)

end CollatzConjecture.TriplingSparseExponentialTerminals

namespace CollatzConjecture.TriplingSparseExponentialTerminals
open Function TriplingSparseWitness TriplingSparseObstruction

theorem member (L k : ℕ) (cap : 199 ≤ L) (shape : 2^L=27*(10+144*k)+2) :
    oorWitness (10+144*k) := by
  let t := 17+243*k
  let H := (L-104)/4
  let a := 4*H+100
  have coord : t=2^(L-4) := by
    have e : L=4+(L-4) := by omega
    have e2 : (2:ℕ)^L=2^4*2^(L-4) := by conv_lhs => rw [e,pow_add]
    dsimp [t]; omega
  have lo : a ≤ L-4 := by dsimp [a,H]; omega
  have hi : L-4 ≤ a+3 := by dsimp [a,H]; omega
  have div : 2^a ∣ t := coord.symm ▸ pow_dvd_pow 2 lo
  have ub : t < 2*2^a*3^(H+5) := by
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    rw [pow_add] at u
    have c := Nat.pow_le_pow_right (by decide : 0 < 3) (show 5 ≤ H+5 by omega)
    have h := Nat.mul_le_mul_left (2*2^a) c
    have p : 0 < 2^a := by positivity
    clear * - u h coord p
    omega
  have surv := survives H k t rfl div ub
  have pk : 1 ≤ k := by
    have c := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ L by omega)
    clear * - c shape; omega
  refine ⟨k-1,by omega,?_,?_⟩
  · have e := shortcutIterate_add_pow 2 39 (144*k)
    rw [show 615+576*(k-1)=39+2^2*(144*k) by omega,e,
      show shortcutStep^[2] 39=89 by decide,show shortcutSlope 2 39=9 by decide]; omega
  · rwa [show 615+576*(k-1)=39+576*k by omega]

end CollatzConjecture.TriplingSparseExponentialTerminals

namespace CollatzConjecture.TriplingSparseExponentialTerminals
open Function TriplingSparseWitness
set_option maxHeartbeats 2000000

private theorem plus_laps (n m : ℕ) :
    shortcutStep^[2*n] (1+4^n*m)=1+3^n*m := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have lap (a : ℕ) : shortcutStep^[2] (1+4*a)=1+3*a := by
      have e := shortcutIterate_add_pow 2 1 a
      rw [show 4=2^2 by decide,e,show shortcutStep^[2] 1=1 by decide,show shortcutSlope 2 1=3 by decide]
    rw [show 2*(n+1)=2*n+2 by omega,iterate_add_apply,pow_succ,
      show 4^n*4*m=4*(4^n*m) by ring,lap,show 3*(4^n*m)=4^n*(3*m) by ring,ih,pow_succ]
    ring

private theorem split_pow (a L : ℕ) (h : a ≤ L) :
    (2:ℕ)^L=2^a*2^(L-a) := by rw [←pow_add]; congr 1; omega

theorem lower_trace (L B : ℕ) (cap : 127 ≤ L) (shape : 27*B+2=2^L) :
    shortcutStep^[7] B=1+2^(L-7) ∧
    shortcutStep^[127] B=1+3^60*2^(L-127) ∧
    67240278*(1+3^60*2^(L-127)) < B := by
  have pow7 := split_pow 7 L (by omega)
  have rem : Nat.ModEq 128 (27*B) (27*90) := by
    apply Nat.ModEq.add_right_cancel' 2
    have d : 128 ∣ 27*B+2 := ⟨2^(L-7),by rw [shape,pow7]; rfl⟩
    exact d.modEq_zero_nat.trans (by decide : Nat.ModEq 128 0 (27*90+2))
  have rr := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 128 27=1) rem
  change B%128=90%128 at rr
  have form : B=90+2^7*(B/128) := by have := Nat.mod_add_div B 128; omega
  have seven : shortcutStep^[7] B=1+2^(L-7) := by
    conv_lhs => rw [form,shortcutIterate_add_pow]
    rw [show shortcutStep^[7] 90=20 by decide,show shortcutSlope 7 90=27 by decide]
    omega
  have pl : 2^(L-7)=4^60*2^(L-127) := by
    have e : L-7=120+(L-127) := by omega
    rw [e,pow_add]; rfl
  refine ⟨seven,?_,?_⟩
  · rw [show 127=2*60+7 by decide,iterate_add_apply,seven,pl,plus_laps]
  · have pow127 := split_pow 127 L cap
    have po : 0 < (2:ℕ)^(L-127) := by positivity
    let z := (2:ℕ)^(L-127)
    have zp : 1 ≤ z := po
    have slack : (27*67240278+2)+(27*67240278*3^60) < 2^127 := by decide
    have small : 27*(67240278*(1+3^60*z))+2 < 27*B+2 := calc
      _ = (27*67240278+2) + (27*67240278*3^60)*z := by ring
      _ ≤ (27*67240278+2)*z + (27*67240278*3^60)*z :=
        Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left (27*67240278+2) zp) _
      _ = ((27*67240278+2)+(27*67240278*3^60))*z := (Nat.add_mul _ _ _).symm
      _ < 2^127*z := Nat.mul_lt_mul_of_pos_right slack po
      _ = 27*B+2 := pow127.symm.trans shape.symm
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right small)

theorem upper_trace (k : ℕ) :
    let B := 10+144*k
    shortcutStep^[7] (32*B-6)=shortcutStep^[2] (9*B-1) ∧
    shortcutStep^[2] (9*B-1)=67+972*k := by
  dsimp only
  rw [show 32*(10+144*k)-6=314+2^7*(36*k) by omega,
      show 9*(10+144*k)-1=89+2^2*(324*k) by omega,shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[7] 314=67 by decide,show shortcutSlope 7 314=27 by decide,
      show shortcutStep^[2] 89=67 by decide,show shortcutSlope 2 89=3 by decide]
  constructor <;> omega

theorem upper_funded (B : ℕ) (bp : 0 < B) (tail : 3^53 ∣ 32*B-5) :
    ∃ Y : ℕ, 0 < Y ∧ 67240278*Y < B ∧ shortcutStep^[53] Y=32*B-6 := by
  obtain ⟨q,hq⟩ := tail
  have qp : 0 < q := by
    cases q with
    | zero => rw [mul_zero] at hq; omega
    | succ q => exact Nat.zero_lt_succ _
  refine ⟨2^53*q-1,by omega,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := 32)
    calc
      32*(67240278*(2^53*q-1)) ≤ 32*(67240278*(2^53*q)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = (67240278*32*2^53)*q := by ac_rfl
      _ ≤ 3^53*q := Nat.mul_le_mul_right q (by decide)
      _ = 32*B-5 := hq.symm
      _ < 32*B := by omega
  · rw [tower _ _ qp,←hq]; omega

end CollatzConjecture.TriplingSparseExponentialTerminals

namespace CollatzConjecture.TriplingSparseExponentialTerminals
open Function TriplingSparseObstruction

theorem explicit_terminals (t : ℕ) (pos : 1 ≤ t) (progression : t%3^51=residue) :
    let L := 37+162*t
    let B := (2^L-2)/27
    let x := 1+3^60*2^(L-127)
    let N := 2^(L-2)-1
    oorWitness B ∧ 0 < x ∧ 67240278*x < B ∧ shortcutStep^[127] B=x ∧
      shortcutStep^[2] (9*B-1)=N ∧
      ∃ Y : ℕ, 0 < Y ∧ 67240278*Y < B ∧ shortcutStep^[60] Y=N := by
  let L := 37+162*t
  obtain ⟨k,shape⟩ := chart t
  change 2^L=27*(10+144*k)+2 at shape
  have Bform : (2^L-2)/27=10+144*k := by rw [shape]; omega
  have lg : 199 ≤ L := by dsimp [L]; omega
  dsimp only
  change oorWitness ((2^L-2)/27) ∧ _
  rw [Bform]
  have low := lower_trace L (10+144*k) (by omega) shape.symm
  have upper := upper_trace k
  dsimp only at upper
  have eqN : 67+972*k=2^(L-2)-1 := by
    have e : L=2+(L-2) := by omega
    have e2 : (2:ℕ)^L=2^2*2^(L-2) := by conv_lhs => rw [e,pow_add]
    omega
  obtain ⟨Y,yp,paid,iter⟩ := upper_funded (10+144*k) (by omega)
    ((upper_tail_iff t _ shape.symm (by omega)).mpr progression)
  refine ⟨member L k lg shape,by positivity,low.2.2,low.2.1,upper.2.trans eqN,Y,yp,paid,?_⟩
  rw [show 60=7+53 by decide,iterate_add_apply,iter,upper.1,upper.2,eqN]

private theorem labels {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (d x : ℕ) :
    P x ↔ P (shortcutStep^[d] x) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem compare_labels {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (t : ℕ) (pos : 1 ≤ t) (progression : t%3^51=residue) :
    let B := (2^(37+162*t)-2)/27
    (∀ x, 0 < x → 67240278*x < B → (P x ↔ P 1)) → (P B ↔ P (9*B-1)) := by
  dsimp only
  intro low
  obtain ⟨_,xp,paid,lower,upper,Y,yp,price,meet⟩ := explicit_terminals t pos progression
  have lb := labels hp 127 ((2^(37+162*t)-2)/27)
  rw [lower] at lb
  have ub := labels hp 2 (9*((2^(37+162*t)-2)/27)-1)
  rw [upper,←meet] at ub
  exact (lb.trans (low _ xp paid)).trans
    (ub.trans ((labels hp 60 Y).symm.trans (low _ yp price))).symm

end CollatzConjecture.TriplingSparseExponentialTerminals

namespace CollatzConjecture.TriplingSparseExponentialTerminals

theorem original_return {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) (pos : 1 ≤ t)
    (progression : t % 3^51 = residue) :
    let B := (2^(37+162*t)-2)/27
    (∀ c, V c ≤ 1769481*c) → B ≤ V B → TriplingAgreementBelowWith V P B →
      (P B ↔ P (9*B-1)) := by
  dsimp only
  intro cap floor below
  exact compare_labels hp t pos progression (fun x hx cost =>
    TriplingOneFamilyOriginalBelowInterval.one_family_interval hp cap floor below hx cost)

end CollatzConjecture.TriplingSparseExponentialTerminals
