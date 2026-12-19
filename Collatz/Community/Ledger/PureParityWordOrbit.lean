import Collatz.Community.Ledger.PureParitySuffixBounds
import Collatz.Community.Ledger.ThreeLow224FirstLower

namespace CollatzConjecture.PureParityWordOrbit
open Function PureParitySuffixBounds Row224LowerOrbit

def parity (x : ℕ) : Bool := decide (x % 2 = 1)

def oddsFactor (x : ℕ) : ℕ := if parity x then 3 else 1

def orbitWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, x => parity x :: orbitWord n (shortcutStep x)

theorem wordLength (n x : ℕ) : (orbitWord n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [orbitWord,List.length_cons,ih]

theorem parityAddDouble (x q : ℕ) : parity (x + 2*q) = parity x := by
  unfold parity
  rw [show (x + 2*q)%2 = x%2 by omega]

theorem stepAddDouble (x q : ℕ) :
    shortcutStep (x+2*q) = shortcutStep x + oddsFactor x*q := by
  by_cases even : x%2 = 0
  · have even' : (x+2*q)%2 = 0 := by omega
    have bit : parity x = false := by simp [parity,even]
    rw [step_even' _ even',step_even' _ even,oddsFactor,bit]
    simp only [Bool.false_eq_true,if_false,one_mul]
    omega
  · have odd : x%2 = 1 := by omega
    have odd' : (x+2*q)%2 = 1 := by omega
    have bit : parity x = true := by simp [parity,odd]
    rw [step_odd' _ odd',step_odd' _ odd,oddsFactor,bit]
    simp only [if_true]
    omega

theorem scaledStep (x : ℕ) :
    2*(shortcutStep x+1) = oddsFactor x*(x+1) + (if parity x then 0 else 1) := by
  by_cases even : x%2 = 0
  · have bit : parity x = false := by simp [parity,even]
    rw [step_even' _ even,oddsFactor,bit]
    simp only [Bool.false_eq_true,if_false,one_mul]
    omega
  · have odd : x%2 = 1 := by omega
    have bit : parity x = true := by simp [parity,odd]
    rw [step_odd' _ odd,oddsFactor,bit]
    simp only [if_true,add_zero]
    omega

theorem scaledOrbit (n x : ℕ) :
    2^n*(shortcutStep^[n] x+1) = 3^oddCount (orbitWord n x)*(x+1) + intercept (orbitWord n x) := by
  induction n generalizing x with
  | zero => simp [orbitWord,oddCount,intercept]
  | succ n ih =>
    let w := orbitWord n (shortcutStep x)
    calc
      _ = 2*(2^n*(shortcutStep^[n] (shortcutStep x)+1)) := by
        rw [iterate_succ_apply,pow_succ]; ring
      _ = 2*(3^oddCount w*(shortcutStep x+1)+intercept w) := by rw [ih]
      _ = 3^oddCount w*(2*(shortcutStep x+1))+2*intercept w := by ring
      _ = _ := by
        rw [scaledStep,orbitWord]
        change 3^oddCount w*(oddsFactor x*(x+1)+(if parity x then 0 else 1))+2*intercept w =
          3^oddCount (parity x :: w)*(x+1)+intercept (parity x :: w)
        cases bit : parity x <;> simp [bit,oddsFactor,oddCount,intercept,pow_succ] <;> ring

theorem wordAddPow (n x q : ℕ) : orbitWord n (x+2^n*q) = orbitWord n x := by
  induction n generalizing x q with
  | zero => rfl
  | succ n ih =>
    rw [show x+2^(n+1)*q=x+2*(2^n*q) by rw [pow_succ]; ring,
      orbitWord,orbitWord,parityAddDouble,stepAddDouble,
      show oddsFactor x*(2^n*q)=2^n*(oddsFactor x*q) by ring,ih]

theorem wordModPow (n x : ℕ) : orbitWord n (x % 2^n) = orbitWord n x := by
  conv_rhs => rw [←Nat.mod_add_div x (2^n)]
  exact (wordAddPow n (x%2^n) (x/2^n)).symm

theorem interceptLt (word : List Bool) : intercept word < 3^word.length := by
  have upper := (interceptBounds word).2
  have neg := oddCount_le word
  have p : (2:ℕ)^(word.length-oddCount word) ≤ 3^(word.length-oddCount word) :=
    Nat.pow_le_pow_left (by decide) _
  have rhs := (Nat.mul_le_mul_left ((3:ℕ)^oddCount word) p)
  rw [←pow_add,show oddCount word + (word.length-oddCount word) = word.length by omega] at rhs
  have pos : (0:ℕ) < 3^oddCount word := by positivity
  omega

private theorem powerUnique (n a b u v : ℕ) (ha : n ≤ a) (hb : n ≤ b)
    (hu : u < 3^n) (hv : v < 3^n) (equal : 3^a+u = 3^b+v) : a = b ∧ u = v := by
  have strict (a b u : ℕ) (hn : n ≤ a) (hu : u < 3^n) (hab : a < b) : 3^a+u < 3^b := by
    have low : (3:ℕ)^n ≤ 3^a := Nat.pow_le_pow_right (by decide) hn
    have high : (3:ℕ)^(a+1) ≤ 3^b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at high
    omega
  have same : a = b := by
    rcases lt_trichotomy a b with less | same | more
    · have h := strict a b u ha hu less; omega
    · exact same
    · have h := strict b a v hb hv more; omega
  rw [same] at equal
  exact ⟨same, by omega⟩

/-- A same-clock contact of sufficiently large powers forces equality of both
the leading exponents and the affine intercepts of their parity words. -/
theorem powerContact (n ep ed : ℕ) (hp : n ≤ ep) (hd : n ≤ ed)
    (hit : shortcutStep^[n] (3^ep-1) = shortcutStep^[n] (3^ed-1)) :
    let p := orbitWord n (3^ep-1)
    let d := orbitWord n (3^ed-1)
    ep+oddCount p = ed+oddCount d ∧ intercept p = intercept d := by
  let p := orbitWord n (3^ep-1)
  let d := orbitWord n (3^ed-1)
  have sp := scaledOrbit n (3^ep-1)
  have sd := scaledOrbit n (3^ed-1)
  change _ = 3^oddCount p*((3:ℕ)^ep-1+1)+intercept p at sp
  change _ = 3^oddCount d*((3:ℕ)^ed-1+1)+intercept d at sd
  have lp : (1:ℕ) ≤ 3^ep := Nat.succ_le_of_lt (by positivity)
  have ld : (1:ℕ) ≤ 3^ed := Nat.succ_le_of_lt (by positivity)
  rw [Nat.sub_add_cancel lp,←pow_add,add_comm (oddCount p) ep,hit] at sp
  rw [Nat.sub_add_cancel ld,←pow_add,add_comm (oddCount d) ed] at sd
  have bp := interceptLt p
  have bd := interceptLt d
  rw [show p.length = n from wordLength n _] at bp
  rw [show d.length = n from wordLength n _] at bd
  change ep+oddCount p = ed+oddCount d ∧ intercept p = intercept d
  exact powerUnique n _ _ _ _ (by omega) (by omega) bp bd (sp.symm.trans sd)

#print axioms wordLength
#print axioms stepAddDouble
#print axioms scaledOrbit
#print axioms wordModPow
#print axioms powerContact
end CollatzConjecture.PureParityWordOrbit
