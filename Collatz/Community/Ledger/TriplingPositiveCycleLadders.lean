import Collatz.Community.Ledger.TriplingPairedCycleMerger

namespace CollatzConjecture.PositiveCycleHalf
open TriplingAffineRoute TriplingTowerForkRoute
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger
set_option maxHeartbeats 4000000

def Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9*b-1)
def L (P : ℕ → Prop) (f : ℕ) : Prop := P (1+f/8)
private theorem words :
    follow (fun _ => false) (1,281474976710656) (digits "OHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOH") = some (1,282429536481) ∧
    follow (fun _ => false) (1,140737488355328) (digits "OHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOHOH") = some (1,251048476872) ∧
    follow (fun _ => false) (4042,1266637395197952) (digits "HOHHHOOHOOHOHOHOOOOHHHHHOOHOHOHHHOOOHOHHOHHH") = some (1,251048476872) ∧
    follow (fun _ => false) (36377,11399736556781568) (digits "OHOOHHOOHHOHOOHOHHHHOOHOHOHOHOHHHOHHOOOHHHHOHHH") = some (1,282429536481) := by
  decide +kernel

theorem lower_half {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : Q P (4042+1266637395197952*t)) :
    P (1+281474976710656*t) ↔ P (1+140737488355328*t) := by
  have a := plain hp _ _ _ words.1 t
  have b := plain hp _ _ _ words.2.1 t
  have c := plain hp _ _ _ words.2.2.1 t
  have d := plain hp _ _ _ words.2.2.2 t
  simp only [value] at a b c d
  have e : 9*(4042+1266637395197952*t)-1=36377+11399736556781568*t := by omega
  unfold Q at paid
  rw [e] at paid
  exact a.trans (d.symm.trans (paid.symm.trans (c.trans b.symm)))

theorem lower_at_divisibility {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (f : ℕ)
    (div : 2^51 ∣ f) (paid : Q P (4042+9*(f/16))) :
    L P f ↔ L P (f/2) := by
  obtain ⟨t,rfl⟩ := div
  have e1 : 4042+9*((2^51*t)/16)=4042+1266637395197952*t := by norm_num; omega
  have e2 : 1+(2^51*t)/8=1+281474976710656*t := by norm_num; omega
  have e3 : 1+((2^51*t)/2)/8=1+140737488355328*t := by norm_num; omega
  rw [e1] at paid
  unfold L
  rw [e2,e3]
  exact lower_half hp t paid


#print axioms lower_half
#print axioms lower_at_divisibility
end CollatzConjecture.PositiveCycleHalf

namespace CollatzConjecture.PositiveCycleQuarter
open TriplingAffineRoute TriplingTowerForkRoute
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger
set_option maxHeartbeats 1000000

def Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9*b-1)
def L (P : ℕ → Prop) (f : ℕ) : Prop := P (1+f/8)
private theorem words :
    follow (fun _ => false) (1,67108864) (digits "OHOHOHOHOHOHOHOHOHOHOHOHOH") = some (1,1594323) ∧
    follow (fun _ => false) (1,4194304) (digits "OHOHOH") = some (1,1769472) ∧
    follow (fun _ => false) (10,18874368) (digits "HOHHH") = some (1,1769472) ∧
    follow (fun _ => false) (89,169869312) (digits "OHOOHHHOOHHOOHOHHOHHH") = some (1,1594323) := by
  decide +kernel

theorem lower_sixteenth {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : Q P (10+18874368*t)) :
    P (1+67108864*t) ↔ P (1+4194304*t) := by
  have a := plain hp _ _ _ words.1 t
  have b := plain hp _ _ _ words.2.1 t
  have c := plain hp _ _ _ words.2.2.1 t
  have d := plain hp _ _ _ words.2.2.2 t
  simp only [value] at a b c d
  have e : 9*(10+18874368*t)-1=89+169869312*t := by omega
  unfold Q at paid
  rw [e] at paid
  exact a.trans (d.symm.trans (paid.symm.trans (c.trans b.symm)))

theorem lower_at_divisibility {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (f : ℕ)
    (div : 2^29 ∣ f) (paid : Q P (10+9*(f/256))) :
    L P f ↔ L P (f/16) := by
  obtain ⟨t,rfl⟩ := div
  have e1 : 10+9*((2^29*t)/256)=10+18874368*t := by norm_num; omega
  have e2 : 1+(2^29*t)/8=1+67108864*t := by norm_num; omega
  have e3 : 1+((2^29*t)/16)/8=1+4194304*t := by norm_num; omega
  rw [e1] at paid
  unfold L
  rw [e2,e3]
  exact lower_sixteenth hp t paid

theorem physical_prices (t B : ℕ) (tp : 0<t)
    (shape : 27*B+2=16*(2^29*t)) :
    (10+18874368*t)%144=10 ∧ 10+18874368*t<B ∧
    27*(10+18874368*t)+2=16*(17+31850496*t) ∧
    (17+31850496*t)%2=1 := by
  norm_num at shape ⊢
  omega

#print axioms lower_sixteenth
#print axioms lower_at_divisibility
#print axioms physical_prices
end CollatzConjecture.PositiveCycleQuarter
