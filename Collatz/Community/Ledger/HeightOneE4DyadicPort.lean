import Collatz.Community.Ledger.HeightOneJacobiChargeSeries
import Collatz.Community.Ledger.HeightOneTernaryRefinement
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace CollatzConjecture.HeightOneE4DyadicPort
open HeightOneE4Factors
open private geom tail sigma_factor from Collatz.Community.Ledger.HeightOneE4Factors

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem twoFactor (d : ℕ) (p : 0<d) : ∃ e g, d=2^e*g ∧ g%2≠0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases m : d%2=0
    · have div : 0<d/2 := by omega
      obtain ⟨e,g,eqn,hg⟩ := ih (d/2) (by omega) div
      refine ⟨e+1,g,?_,hg⟩
      have : d=2*(d/2) := by omega
      calc
        d = 2*(d/2) := this
        _ = 2*(2^e*g) := by rw [eqn]
        _ = 2^(e+1)*g := by rw [pow_succ];ring
    · exact ⟨0,d,by simp,m⟩

def localSum : ℕ → ℕ
  | 0 => 1
  | k+1 => 1+8*localSum k

private theorem local_unit (k : ℕ) : localSum k%2=1 := by cases k <;> simp [localSum,Nat.add_mod,Nat.mul_mod]
private theorem local_pos (k : ℕ) : 0<localSum k := by cases k <;> simp [localSum]
private theorem local_last (k : ℕ) : localSum (k+1)=localSum k+8^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 1+8*localSum (k+1) = (1+8*localSum k)+8^(k+1+1)
    rw [ih,pow_succ 8 (k+1)];ring

private theorem local_geom (k : ℕ) : geom 2 k=(localSum k:ℤ) := by
  induction k with
  | zero => simp [geom,localSum]
  | succ k ih => rw [tail,ih];simp [localSum]

noncomputable def coeff (n : ℕ) : ℚ := (baseCoeff n : ℚ)
noncomputable def delta (n : ℕ) : ℚ := coeff (2*n)-coeff n
noncomputable def charge (n H : ℕ) : ℚ := (2:ℚ)^(3*(H+1))*coeff n / delta n

private theorem value {u : ℕ} (pu : 0<u) (cop : Nat.Coprime 2 u) (k : ℕ) :
    coeff (2^k*u)=(localSum k:ℚ)*(240*(ArithmeticFunction.sigma 3 u:ℚ)) := by
  have z := sigma_factor (by decide : Nat.Prime 2) cop k
  rw [local_geom] at z
  have pick : (ArithmeticFunction.sigma 3 (2^k*u):ℚ)=(localSum k:ℚ)*(ArithmeticFunction.sigma 3 u:ℚ) := by exact_mod_cast z
  rw [coeff,baseCoeff,ite_eq_right (by positivity : 2^k*u≠0)]
  push_cast
  rw [pick];ring

private theorem difference {u : ℕ} (pu : 0<u) (cop : Nat.Coprime 2 u) (k : ℕ) :
    delta (2^k*u)=(8:ℚ)^(k+1)*(240*(ArithmeticFunction.sigma 3 u:ℚ)) := by
  rw [delta,show 2*(2^k*u)=2^(k+1)*u by rw [pow_succ];ring,
    value pu cop (k+1),value pu cop k,local_last]
  push_cast;ring

theorem positive {n : ℕ} (pn : 0<n) : 0<coeff n ∧ 0<delta n := by
  obtain ⟨k,u,rfl,unit⟩ := twoFactor n pn
  have pu : 0<u := by
    by_cases z : u=0
    · simp [z] at pn
    · omega
  have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr
    (by intro h;exact unit (Nat.mod_eq_zero_of_dvd h))
  have pos := ArithmeticFunction.sigma_pos 3 u (by omega)
  rw [value pu cop,difference pu cop]
  have g := local_pos k
  constructor <;> positivity

theorem raw_oldform {n : ℕ} (pn : 0<n) :
    delta n=8*(coeff n-if 2∣n then coeff (n/2) else 0) := by
  obtain ⟨k,u,rfl,h⟩ := twoFactor n pn
  have pu : 0<u := by
    by_cases z : u=0
    · simp [z] at pn
    · omega
  have nd : ¬2∣u := by intro z;exact h (Nat.mod_eq_zero_of_dvd z)
  have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr nd
  rw [difference pu cop,value pu cop]
  cases k with
  | zero => simp [nd,localSum]
  | succ k =>
    have eqn : 2^(k+1)*u=2*(2^k*u) := by rw [pow_succ];ring
    rw [eqn,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide),
      value pu cop,local_last,pow_succ (8:ℚ) (k+1)]
    push_cast; ring

theorem fourier_degree (n : ℕ) : PowerSeries.coeff n HeightOneJacobiChargeSeries.E4=(coeff n:ℂ) := by
  rw [HeightOneJacobiChargeSeries.normalized_E4,coeff];norm_cast

theorem charge_pos (n H : ℕ) (pn : 0<n) : 0<charge n H :=
  div_pos (mul_pos (by positivity) (positive pn).1) (positive pn).2

theorem charge_value (n H : ℕ) (pn : 0<n) :
    padicValRat 2 (charge n H)=3*((H:ℤ)-(multiplicity 2 n:ℤ)) := by
  obtain ⟨k,u,rfl,unit⟩ := twoFactor n pn
  have pu : 0<u := by
    by_cases z : u=0
    · simp [z] at pn
    · omega
  have nd : ¬2∣u := by intro z;exact unit (Nat.mod_eq_zero_of_dvd z)
  have cop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr nd
  have sp := ArithmeticFunction.sigma_pos 3 u (by omega)
  have clean : charge (2^k*u) H=(2:ℚ)^(3*(H+1))*(localSum k:ℚ)/(2:ℚ)^(3*(k+1)) := by
    rw [charge,value pu cop,difference pu cop,show (8:ℚ)=2^3 by decide,←pow_mul]
    have z : (ArithmeticFunction.sigma 3 u:ℚ)≠0 := by positivity
    field_simp <;> ring
  have gpos := local_pos k
  have gm : multiplicity 2 (localSum k)=0 := multiplicity_eq_zero_of_not_dvd (by
    intro div;have n := Nat.mod_eq_zero_of_dvd div; rw [local_unit] at n;omega)
  have um : multiplicity 2 u=0 := multiplicity_eq_zero_of_not_dvd nd
  have mult : multiplicity 2 (2^k*u)=k := by
    rw [Nat.multiplicity_mul (by positivity) (by omega),Nat.multiplicity_prime_pow,um,Nat.add_zero]
  rw [clean,padicValRat.div, padicValRat.mul] <;> try positivity
  rw [padicValRat.pow,padicValRat.pow,show padicValRat 2 (2:ℚ)=1 from by
    exact padicValRat.self (by decide : 1<2),padicValRat.of_nat,gm,mult]
  push_cast;ring

theorem charge_selects (n H : ℕ) (pn : 0<n) :
    padicValRat 2 (charge n H)≤0 ↔ 2^H∣n := by
  rw [charge_value n H pn,multiplicity_dvd_iff_le (by omega)]
  omega

#print axioms raw_oldform
#print axioms charge_selects
end CollatzConjecture.HeightOneE4DyadicPort
