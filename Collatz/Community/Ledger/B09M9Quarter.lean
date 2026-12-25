import Collatz.Community.Ledger.B09M9Block

/-! The k = 271 mod 288 branch of the quarter bridge. The phase test is
exact even when the valuation of s is arbitrarily large. -/
namespace CollatzConjecture.B09M9Quarter
open B09BottomDescent AdjacentSmoothTransport B09ShiftRank
open B09NestedFork (nf scale Proof Knows)
open B09M9Descent (verify sound)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

def J (t : ℕ) := 391+512*t
def K (t : ℕ) := 1446031+1889568*t
def S (t : ℕ) := 1220089+1594323*t
def W (t : ℕ) := 48341+59049*J t

def steps : ℕ → Proof
  | 0 => .path [.row 61697323 15 9, .row 30848662 14 9]
  | 1 => .path [.row 240163147 11 12, .row 26684794 11 10]
  | 2 => .fork 14879481 16
      (.path [.bit 14879481 16 0, .row 234867322 23 4, .row 44037622 19 5])
      (.path [.bit 14879481 16 1, .row 167205358 13 10, .row 44037622 19 5])
  | 3 => .path [.row 72036694 5 14, .row 319801978 23 4, .row 59962870 19 5, .row 67458232 16 7, .row 3557368 7 10]
  | 4 => .path [.row 288137710 13 10, .row 75888118 19 5]
  | 5 => .path [.row 784358731 11 12, .row 87150970 11 10]
  | 6 => .path [.row 920407627 11 12, .row 102267514 11 10]
  | _ => .path [.row 176076082 10 11, .row 417365524 16 8]

def good (i : ℕ) : Bool := verify (J i) 4096
    (nf 3 (9*S i-1) (9*3^13)) (nf 12 (W i) 59049) [] (steps i)

theorem rows (i : ℕ) (lt : i<8) : good i = true := by
  interval_cases i <;> decide +kernel

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem low {t : ℕ} (paid : Below P (b9 (J t))) : P (9*S t-1) ↔ P (W t) := by
  let i := t%8
  let v := t/8
  have e : t=i+8*v := by unfold i v;omega
  have z : J t=J i+4096*v := by unfold J;omega
  rw [z] at paid
  have f := rows i (Nat.mod_lt t (by decide))
  unfold good at f
  have a := sound inv (t:=v) paid (Γ:=[]) (by simp [Knows]) f
  rw [←scale inv 3,←scale inv 12] at a
  rw [show 9*S t-1=9*S i-1+2^3*(9*3^13)*v by unfold S;omega,
      show W t=W i+2^12*59049*v by unfold W J;omega]
  exact a

theorem compare {t : ℕ} :
    Q P (b9 (J t)) ↔ (P (27*S t-1) ↔ P (W t)) := by
  rw [nine inv]
  delta Near
  have z := scale inv 9 (48340+59049*391) 59049 t
  rw [show nf 9 (48340+59049*391) 59049=(32942402,43046721) by decide +kernel,
    show 48340+59049*391+2^9*59049*t=1+(48339+59049*J t) by unfold J;omega,
    show value (32942402,43046721) t=27*S t-1 by simp only [value,S];omega] at z
  rw [z,show 2+(48339+59049*J t)=W t by unfold W;omega]

theorem side {t : ℕ} (paid : Below P (b9 (J t))) :
    P (81*S t-1) ↔ P (243*S t-10) := by
  have pp : Below P (b9 (391+512*t)) := paid
  have f := B09M9Descent.prior inv (a:=391) (d:=512) (t:=t) (c:=58564270)
    (k:=4) (l:=14) pp (by decide +kernel)
  rw [show nf 4 58564270 (3^14)=(98827208,129140163) by decide +kernel,
      show nf 4 (9*58564270-1) (9*3^14)=(296481617,387420489) by decide +kernel] at f
  rw [show 81*S t-1=value (98827208,129140163) t by simp only [value,S];omega,
      show 243*S t-10=value (296481617,387420489) t by simp only [value,S];omega]
  exact f

private theorem meet {z : ℕ} (hz : z%4=3) : P (3*z-1) ↔ P (z-1) := by
  have e : shortcutStep (shortcutStep (3*z-1)) = shortcutStep (shortcutStep (z-1)) := by
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  exact ((inv _).trans (inv _)).trans
    ((iff_of_eq (congrArg P e)).trans ((inv _).trans (inv _)).symm)

theorem phase {c a p : ℕ} (split : c=2^p*a) (ok : 3^p*a%4=3) :
    P (3*c-1) ↔ P (c-1) := by
  rw [split,mul_left_comm 3,shortcutLabel_two_pow_mul_sub_one inv,
    shortcutLabel_two_pow_mul_sub_one inv, mul_left_comm (3^p) 3]
  exact meet inv ok

theorem favorable {t p a : ℕ} (paid : Below P (b9 (J t)))
    (split : S t=2^p*a) (ok : 3^p*a%4=3) : Q P (b9 (J t)) := by
  apply (compare inv).mpr
  have f := phase inv (c:=9*S t) (p:=p) (a:=9*a)
    (by rw [split,mul_left_comm]) (by rw [mul_left_comm];omega)
  rw [show 3*(9*S t)=27*S t by ring] at f
  exact f.trans (low inv paid)

theorem opposite {t p a : ℕ} (paid : Below P (b9 (J t)))
    (split : S t=2^p*a) (ok : 3^p*a%4=1) :
    P (27*S t-1) ↔ P (243*S t-10) := by
  have f := phase inv (c:=27*S t) (p:=p) (a:=27*a)
    (by rw [split,mul_left_comm]) (by rw [mul_left_comm];omega)
  rw [show 3*(27*S t)=81*S t by ring] at f
  exact f.symm.trans (side inv paid)

theorem criterion {t p a : ℕ} (paid : Below P (b9 (J t)))
    (split : S t=2^p*a) (odd : a%2=1) :
    Q P (b9 (J t)) ↔ 3^p*a%4=3 ∨ (P (243*S t-10) ↔ P (W t)) := by
  have o : 3^p*a%2=1 :=
    Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow.mul (Nat.odd_iff.mpr odd))
  by_cases q : 3^p*a%4=3
  · exact iff_of_true (favorable inv paid split q) (Or.inl q)
  rw [compare inv,opposite inv paid split (by omega),or_iff_right q]

theorem strict {t p a : ℕ} (f : ¬Q P (b9 (J t))) (split : S t=2^p*a)
    (ok : 3^p*a%4=3) : B09M9Descent.Lower P (J t) :=
  B09M9Descent.descent f (fun paid => favorable inv paid split ok)

end CollatzConjecture.B09M9Quarter
