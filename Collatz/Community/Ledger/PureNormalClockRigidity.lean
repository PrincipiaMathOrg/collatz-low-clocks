import Collatz.Community.Ledger.PureParityWordOrbit

namespace CollatzConjecture.PureNormalClockRigidity
open Function PureParitySuffixBounds PureParityWordOrbit

private theorem parts (R r e c w : ℕ) (hr : r ≤ R) (hc : 0 < c)
    (fit : c ≤ w*3^e) :
    let x := w*3^e-c
    let word := orbitWord r x
    let o := oddCount word
    2^(R-r)*w*3^(e+o) + 2^(R-r)*intercept word =
      2^R*(shortcutStep^[r] x+1) + 2^(R-r)*3^o*(c-1) := by
  let x := w*3^e-c
  let word := orbitWord r x
  let o := oddCount word
  have expand : x+1+(c-1)=w*3^e := by unfold x; omega
  have sum : 3^o*(w*3^e) + intercept word =
      3^o*(x+1) + intercept word + 3^o*(c-1) := by
    conv_lhs => rw [← expand]
    ring
  change 2^(R-r)*w*3^(e+o) + 2^(R-r)*intercept word =
      2^R*(shortcutStep^[r] x+1) + 2^(R-r)*3^o*(c-1)
  calc
    _ = 2^(R-r)*(3^o*(w*3^e)+intercept word) := by rw [pow_add]; ring
    _ = 2^(R-r)*((2:ℕ)^r*(shortcutStep^[r] x+1)+3^o*(c-1)) := by
      rw [sum, scaledOrbit r x]
    _ = _ := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_add, show R-r+r=R by omega]
      ring

private theorem bounds (R r c x : ℕ) (hr : r ≤ R) (hc : c ≤ 17) :
    let word := orbitWord r x
    2^(R-r)*intercept word ≤ 3^R ∧
    2^(R-r)*3^oddCount word*(c-1) ≤ 16*3^R := by
  let word := orbitWord r x
  have length : word.length = r := wordLength r x
  have maxOdds : oddCount word ≤ r := length ▸ oddCount_le word
  have maxJ : intercept word ≤ (3:ℕ)^r := length ▸ (interceptLt word).le
  have twothree : (2:ℕ)^(R-r) ≤ 3^(R-r) := Nat.pow_le_pow_left (by decide) _
  have powBound (n : ℕ) (hn : n≤(3:ℕ)^r) : 2^(R-r)*n ≤ 3^R := by
    calc
      _ ≤ (3:ℕ)^(R-r)*3^r := Nat.mul_le_mul twothree hn
      _ = _ := by rw [← pow_add, show R-r+r=R by omega]
  refine ⟨powBound _ maxJ,?_⟩
  calc
    _ ≤ (3:ℕ)^R*16 := Nat.mul_le_mul
      (powBound _ (Nat.pow_le_pow_right (by decide) maxOdds)) (by omega)
    _ = _ := Nat.mul_comm ..

private theorem powers (P Q E F w : ℕ) (hw : ¬ 3 ∣ w)
    (same : 2^P*3^E=2^Q*w*3^F) : E=F := by
  have notThree (k : ℕ) : ¬ 3 ∣ (2:ℕ)^k := by
    intro h
    exact (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow h)
  rcases lt_trichotomy E F with less | eq | more
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le less.le
    have hpos : 1 ≤ k := by omega
    have equal : 3^E*2^P = 3^E*(2^Q*w*3^k) := by
      calc
        _ = 2^P*3^E := by ring
        _ = 2^Q*w*3^F := same
        _ = _ := by rw [hk,pow_add]; ring
    have cancel := Nat.eq_of_mul_eq_mul_left (by positivity) equal
    have bad : 3 ∣ (2:ℕ)^P := by
      rw [cancel]
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 hpos) _
    exact False.elim (notThree P bad)
  · exact eq
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le more.le
    have hpos : 1 ≤ k := by omega
    have equal : 3^F*(2^P*3^k) = 3^F*(2^Q*w) := by
      calc
        _ = 2^P*3^E := by rw [hk,pow_add]; ring
        _ = 2^Q*w*3^F := same
        _ = _ := by ring
    have cancel := Nat.eq_of_mul_eq_mul_left (by positivity) equal
    have bad : 3 ∣ (2:ℕ)^Q*w := by
      rw [← cancel]
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 hpos) _
    exact False.elim ((Nat.prime_three.dvd_mul.mp bad).elim (notThree Q) hw)

/-- A bounded contact between a pure exit and a normal donor exit determines
the cofactor and the exact clock slip. The terminal ternary exponents agree. -/
theorem contact (R r s e f c d w : ℕ)
    (hr : r≤R) (hs : s≤R) (he : R+4≤e) (hf : R+4≤f)
    (hc : 0<c) (hcmax : c≤17) (hd : 0<d) (hdmax : d≤17)
    (hw : 0<w) (notThree : ¬3∣w)
    (meet : shortcutStep^[r] (3^e-c) = shortcutStep^[s] (w*3^f-d)) :
    (e + oddCount (orbitWord r (3^e-c)) =
      f + oddCount (orbitWord s (w*3^f-d))) ∧ (r ≤ s) ∧ (w = 2^(s-r)) := by
  let p := orbitWord r (3^e-c)
  let q := orbitWord s (w*3^f-d)
  let E := e+oddCount p
  let F := f+oddCount q
  let L := (2:ℕ)^(R-r)*3^E
  let U := (2:ℕ)^(R-s)*w*3^F
  let Pb := (2:ℕ)^(R-r)*intercept p
  let Qb := (2:ℕ)^(R-s)*intercept q
  let Pa := (2:ℕ)^(R-r)*3^oddCount p*(c-1)
  let Qa := (2:ℕ)^(R-s)*3^oddCount q*(d-1)
  have cfit : c ≤ (3:ℕ)^e := hcmax.trans <|
    (show (17:ℕ)≤3^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have dfit : d ≤ w*(3:ℕ)^f := by
    calc
      _ ≤ (3:ℕ)^f := hdmax.trans <|
        (show (17:ℕ)≤3^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 1*3^f := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hw
  have pParts : L+Pb = 2^R*(shortcutStep^[r] (3^e-c)+1)+Pa := by
    simpa only [one_mul,mul_one] using parts R r e c 1 hr hc (by simpa using cfit)
  have qParts : U+Qb = 2^R*(shortcutStep^[s] (w*3^f-d)+1)+Qa :=
    parts R s f d w hs hd dfit
  rw [meet] at pParts
  have cross : L+(Pb+Qa)=U+(Qb+Pa) := by omega
  have pb : Pb≤(3:ℕ)^R := (bounds R r c (3^e-c) hr hcmax).1
  have pa : Pa≤16*(3:ℕ)^R := (bounds R r c (3^e-c) hr hcmax).2
  have qb : Qb≤(3:ℕ)^R := (bounds R s d (w*3^f-d) hs hdmax).1
  have qa : Qa≤16*(3:ℕ)^R := (bounds R s d (w*3^f-d) hs hdmax).2
  let D := (3:ℕ)^(R+4)
  have divisorWide : D=81*(3:ℕ)^R := by unfold D; rw [pow_add]; ring
  have powerPos : 0<(3:ℕ)^R := by positivity
  have leftSmall : Pb+Qa<D := by omega
  have rightSmall : Qb+Pa<D := by omega
  have leftDiv : D ∣ L := by
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show R+4≤E by unfold E; omega)) _
  have rightDiv : D ∣ U := by
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show R+4≤F by unfold F; omega)) _
  have rem := congrArg (fun n : ℕ => n%D) cross
  rw [Nat.add_mod L (Pb+Qa) D, Nat.add_mod U (Qb+Pa) D,
    Nat.mod_eq_zero_of_dvd leftDiv, Nat.mod_eq_zero_of_dvd rightDiv,
    Nat.mod_eq_of_lt leftSmall, Nat.mod_eq_of_lt rightSmall, zero_add, zero_add,
    Nat.mod_eq_of_lt leftSmall, Nat.mod_eq_of_lt rightSmall] at rem
  have equal : L=U := by omega
  have ef : E=F := powers (R-r) (R-s) E F w notThree equal
  have dyadic : (2:ℕ)^(R-r)=2^(R-s)*w := by
    change (2:ℕ)^(R-r)*3^E=2^(R-s)*w*3^F at equal
    rw [ef, Nat.mul_comm _ (3^F), Nat.mul_comm (2^(R-s)*w) (3^F)] at equal
    exact Nat.eq_of_mul_eq_mul_left (by positivity) equal
  have order : r ≤ s := by
    by_contra! bad
    have step : (2:ℕ)^(R-r+1) ≤ 2^(R-s) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at step
    have powerPos := Nat.two_pow_pos (R-r)
    have enough : (2:ℕ)^(R-s) ≤ 2^(R-s)*w := by
      calc
        _ = (2:ℕ)^(R-s)*1 := by rw [Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ (show 1 ≤ w from hw)
    omega
  rw [show R-r=(R-s)+(s-r) by omega,pow_add] at dyadic
  exact ⟨ef,order,(Nat.eq_of_mul_eq_mul_left (by positivity) dyadic).symm⟩

#print axioms contact
end CollatzConjecture.PureNormalClockRigidity
