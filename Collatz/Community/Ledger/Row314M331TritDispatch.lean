import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic.Ring

namespace CollatzConjecture.Row314M331TritDispatch

/-- Each odd-modulus class has a representative on the binary-stride line, including
    the least nonnegative representative. The quotient is a natural number. -/
theorem select (e c m b : ℕ) (hm : m % 2 = 1) (hb : b < m) :
    ∃ r < m, ∃ q, c + 2^e*r = b + m*q := by
  induction e with
  | zero =>
    have h := Nat.mod_add_div c m
    have mod_lt := Nat.mod_lt c (by omega : 0 < m)
    by_cases le : c%m ≤ b
    · exact ⟨b-c%m, by omega, c/m, by simpa only [pow_zero, one_mul] using
        (show c+(b-c%m)=b+m*(c/m) by omega)⟩
    · refine ⟨m-c%m+b, by omega, c/m+1, ?_⟩
      simp only [pow_zero, one_mul, Nat.mul_add, Nat.mul_one]
      omega
  | succ e ih =>
    obtain ⟨r,lt,q,eq⟩ := ih
    by_cases even : r%2=0
    · refine ⟨r/2, by omega, q, ?_⟩
      rw [pow_succ, Nat.mul_assoc, show 2*(r/2)=r by omega,eq]
    · refine ⟨(r+m)/2, by omega, q+2^e, ?_⟩
      rw [pow_succ, Nat.mul_assoc, show 2*((r+m)/2)=r+m by omega, Nat.mul_add,
        ← Nat.add_assoc, eq, Nat.mul_add, Nat.mul_comm (2^e) m, Nat.add_assoc]

/-- The first word is nearest the donor and the last word nearest the connector. -/
def Realizes : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | [], d, c => d = c
  | (a,b)::ws, d,c => ∃ q, d=a+2^30*q ∧ Realizes ws (b+3^19*q) c

abbrev entry (v:ℕ) := 194237919602738+2^48*v

/-- Every prescribed return itinerary is realized on a full pure ternary class
    of the connector parameter. The donor stride is a pure power of two. -/
theorem all_words (ws : List (ℕ×ℕ)) (bound : ∀ w ∈ ws, w.2 < 3^19) :
    ∃ r < (3^19)^ws.length, ∃ c, ∀ n, Realizes ws
      (c+2^(48+30*ws.length)*n) (entry (r+(3^19)^ws.length*n)) := by
  induction ws with
  | nil => exact ⟨0,by decide,194237919602738,by intro n; simp [Realizes, entry]⟩
  | cons w tail ih =>
    obtain ⟨a,b⟩ := w
    have hb : b<3^19 := bound (a,b) (by simp)
    obtain ⟨r,hr,c,prev⟩ := ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))
    let e := 48+30*tail.length
    let m := (3^19)^tail.length
    obtain ⟨i,hi,q,phase⟩ := select e c (3^19) b (by decide) hb
    change ∃ r' < (3^19)^(tail.length+1), ∃ c', ∀ n, _
    refine ⟨r+m*i, ?_, a+2^30*q, ?_⟩
    · rw [pow_succ]
      change r+m*i < m*(3^19)
      calc r+m*i < m*(i+1) := by rw [Nat.mul_succ]; omega
           _ ≤ _ := Nat.mul_le_mul_left _ hi
    · intro n
      refine ⟨q+2^e*n, ?_, ?_⟩
      · have hp : 48+30*((a,b)::tail).length=30+e := by dsimp [e]; omega
        rw [hp,pow_add]
        ring
      · have hp : b+3^19*(q+2^e*n)=c+2^e*(i+3^19*n) := by
          rw [Nat.mul_add,←Nat.add_assoc,←phase]
          ring
        rw [hp]
        have h := prev (i+3^19*n)
        change Realizes tail (c+2^e*(i+3^19*n)) (entry _)
        convert h using 2
        simp only [List.length_cons, pow_succ]
        dsimp [m]
        ring

abbrev terminal : ℕ × ℕ := (733823122,794319767)
abbrev finalDonor (d : ℕ) := 12314864898621586+15407021574586368*d

/-- The final word imposes the genuine Carry congruence at the same time as
    its ternary output condition. Every cofactor starts at an admissible donor. -/
theorem carry_class (ws : List (ℕ×ℕ)) (bound : ∀ w ∈ ws, w.2 < 3^19) :
    ∃ r < (3^19)^ws.length*3^34, ∀ n, ∃ d, Realizes (terminal::ws)
      (finalDonor d) (entry (r+((3^19)^ws.length*3^34)*n)) := by
  obtain ⟨r,hr,c,prev⟩ := all_words ws bound
  let e := 48+30*ws.length
  let m := (3^19)^ws.length
  obtain ⟨i,hi,q,phase⟩ := select e c (3^34)
    (794319767+3^19*11469111) (by decide) (by decide)
  refine ⟨r+m*i, ?_, ?_⟩
  · change r+m*i < m*(3^34)
    calc r+m*i < m*(i+1) := by rw [Nat.mul_succ]; omega
         _ ≤ _ := Nat.mul_le_mul_left _ hi
  · intro n
    let d := q+2^e*n
    refine ⟨d, 11469111+3^15*d, ?_, ?_⟩
    · dsimp [finalDonor]; omega
    · have h : 794319767+3^19*(11469111+3^15*d)=c+2^e*(i+3^34*n) := by
        calc 794319767+3^19*(11469111+3^15*d)
                = (794319767+3^19*11469111)+3^34*q+3^34*(2^e*n) := by dsimp [d]; ring
             _ = _ := by rw [←phase]; ring
      rw [h]
      have eq : (r+m*i)+(m*3^34)*n = r+m*(i+3^34*n) := by ring
      rw [show r+m*i+((3^19)^ws.length*3^34)*n = r+m*(i+3^34*n) from eq]
      exact prev _

end CollatzConjecture.Row314M331TritDispatch
