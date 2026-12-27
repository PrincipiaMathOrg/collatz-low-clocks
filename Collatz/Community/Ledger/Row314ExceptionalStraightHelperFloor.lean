import Collatz.Community.Ledger.Row314ExceptionalBatchTernary

/-! # Floor membership of the exceptional straight helper on five ternary w classes

For the exceptional Batch ray `buyer (u w)` (`Row314ExceptionalBatchFloor`), the straight helper
`s w = 30928103698566878002+31128880624384868352w` is in `Floor LowDonors` on each of five
classes `w ≡ a mod 3^e`, through the parent disjunct of `Row314StratifiedPrice.Floor`:
`s w = 82+288(127+288t)` with `Foot (82+288(226+512t)) = Foot (65170+147456t)` on one of the five
companion gates already used by `Row314ExceptionalBatchFloor.cells`. The five classes are
disjoint from the Floor, Refined and Ternary `Covered` masks (3-adic gcd separation).
-/

namespace CollatzConjecture.Row314ExceptionalStraightHelperFloor
open Row314CrossedFamilyPurchases (index)
open Row314ExceptionalBatchFloor (u cells)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open private selectedBook selected_book selected_gate from Collatz.Community.Ledger.Row314ExceptionalBatchFloor
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The exceptional straight helper on the ray. -/
def s (w : ℕ) : ℕ := 30928103698566878002+31128880624384868352*w

private theorem index_inj {x y : ℕ} (e : index (u x)=index (u y)) : x=y := by
  unfold index u at e
  omega

private theorem sep {a p b q k v : ℕ} (ne : a%Nat.gcd p q≠b%Nat.gcd p q) (e : a+p*k=b+q*v) : False := by
  obtain ⟨p',hp⟩ := Nat.gcd_dvd_left p q
  obtain ⟨q',hq⟩ := Nat.gcd_dvd_right p q
  generalize Nat.gcd p q=g at ne hp hq
  subst hp
  subst hq
  apply ne
  have := congrArg (·%g) e
  simpa only [Nat.mul_assoc,Nat.add_mul_mod_self_left] using this

/-- Residue separation of a class `a+pk` from every listed mask. -/
def Apart (a p : ℕ) : Prop :=
  (∀ j : Fin 3, ∀ i : Fin 5, a%Nat.gcd p (cells j i).stride≠(cells j i).seed%Nat.gcd p (cells j i).stride) ∧
  (∀ j : Fin 3, ∀ i : Fin 5, a%Nat.gcd p (Row314ExceptionalBatchRefined.book j i).period≠
    (Row314ExceptionalBatchRefined.book j i).seed%Nat.gcd p (Row314ExceptionalBatchRefined.book j i).period) ∧
  (∀ j : Fin 21, ∀ i : Fin 5, a%Nat.gcd p (Row314ExceptionalBatchTernary.book j i).period≠
    (Row314ExceptionalBatchTernary.book j i).seed%Nat.gcd p (Row314ExceptionalBatchTernary.book j i).period)

instance (a p : ℕ) : Decidable (Apart a p) := by unfold Apart; infer_instance

/-- The ray point is outside the three earlier exceptional masks. -/
def Outside (w : ℕ) : Prop :=
  ¬Row314ExceptionalBatchFloor.Covered (index (u w)) ∧
  ¬Row314ExceptionalBatchRefined.Covered (index (u w)) ∧
  ¬Row314ExceptionalBatchTernary.Covered (index (u w))

theorem outside {a p : ℕ} (ap : Apart a p) (k : ℕ) : Outside (a+p*k) := by
  obtain ⟨f,r,t⟩ := ap
  refine ⟨?_,?_,?_⟩
  · rintro ⟨j,i,v,e⟩
    exact sep (f j i) (index_inj e)
  · rintro ⟨j,i,v,e⟩
    exact sep (r j i) (index_inj e)
  · rintro ⟨j,i,v,e⟩
    exact sep (t j i) (index_inj e)

/-- Class 1: `w = 316458+531441k`; `s w = 36658+82944t` with `t = 118767050452537678865+199449790797450313728k`, and the paired
buyer `65170+147456t` is on b729_54 gate 16 `⟨14031830674,13060694016⟩`. -/
theorem floor1 (k : ℕ) : Floor LowDonors (s (316458+531441*k)) := by
  refine Or.inr (Or.inl ⟨118767050452537678865+199449790797450313728*k,?_,?_⟩)
  · change s (316458+531441*k)=82+288*(127+288*(118767050452537678865+199449790797450313728*k))
    unfold s
    omega
  refine ⟨selectedBook 4,selected_book 4,(cells 0 4).gate,selected_gate 0 4,?_⟩
  change (82+288*(226+512*(118767050452537678865+199449790797450313728*k)))%(cells 0 4).gate.form.slope=
    (cells 0 4).gate.form.constant%(cells 0 4).gate.form.slope
  rw [show (cells 0 4).gate.form.slope=13060694016 from rfl,
    show (cells 0 4).gate.form.constant=14031830674 from rfl]
  omega

theorem outside1 (k : ℕ) : Outside (316458+531441*k) := outside (by decide +kernel) k

/-- Class 2: `w = 18469992+43046721k`; `s w = 36658+82944t` with `t = 6931787796940673489937+16155433054593475411968k`, and the paired
buyer `65170+147456t` is on b2187_674 gate 6 `⟨21625767442,16529940864⟩`. -/
theorem floor2 (k : ℕ) : Floor LowDonors (s (18469992+43046721*k)) := by
  refine Or.inr (Or.inl ⟨6931787796940673489937+16155433054593475411968*k,?_,?_⟩)
  · change s (18469992+43046721*k)=82+288*(127+288*(6931787796940673489937+16155433054593475411968*k))
    unfold s
    omega
  refine ⟨selectedBook 1,selected_book 1,(cells 0 1).gate,selected_gate 0 1,?_⟩
  change (82+288*(226+512*(6931787796940673489937+16155433054593475411968*k)))%(cells 0 1).gate.form.slope=
    (cells 0 1).gate.form.constant%(cells 0 1).gate.form.slope
  rw [show (cells 0 1).gate.form.slope=16529940864 from rfl,
    show (cells 0 1).gate.form.constant=21625767442 from rfl]
  omega

theorem outside2 (k : ℕ) : Outside (18469992+43046721*k) := outside (by decide +kernel) k

/-- Class 3: `w = 25037604+43046721k`; `s w = 36658+82944t` with `t = 9396612376600173321233+16155433054593475411968k`, and the paired
buyer `65170+147456t` is on b243_203 gate 4 `⟨15176431954,8264970432⟩`. -/
theorem floor3 (k : ℕ) : Floor LowDonors (s (25037604+43046721*k)) := by
  refine Or.inr (Or.inl ⟨9396612376600173321233+16155433054593475411968*k,?_,?_⟩)
  · change s (25037604+43046721*k)=82+288*(127+288*(9396612376600173321233+16155433054593475411968*k))
    unfold s
    omega
  refine ⟨selectedBook 2,selected_book 2,(cells 0 2).gate,selected_gate 0 2,?_⟩
  change (82+288*(226+512*(9396612376600173321233+16155433054593475411968*k)))%(cells 0 2).gate.form.slope=
    (cells 0 2).gate.form.constant%(cells 0 2).gate.form.slope
  rw [show (cells 0 2).gate.form.slope=8264970432 from rfl,
    show (cells 0 2).gate.form.constant=15176431954 from rfl]
  omega

theorem outside3 (k : ℕ) : Outside (25037604+43046721*k) := outside (by decide +kernel) k

/-- Class 4: `w = 11715267+14348907k`; `s w = 36658+82944t` with `t = 4396739714191492357137+5385144351531158470656k`, and the paired
buyer `65170+147456t` is on b6561_858 gate 12 `⟨6230707858,5509980288⟩`. -/
theorem floor4 (k : ℕ) : Floor LowDonors (s (11715267+14348907*k)) := by
  refine Or.inr (Or.inl ⟨4396739714191492357137+5385144351531158470656*k,?_,?_⟩)
  · change s (11715267+14348907*k)=82+288*(127+288*(4396739714191492357137+5385144351531158470656*k))
    unfold s
    omega
  refine ⟨selectedBook 3,selected_book 3,(cells 0 3).gate,selected_gate 0 3,?_⟩
  change (82+288*(226+512*(4396739714191492357137+5385144351531158470656*k)))%(cells 0 3).gate.form.slope=
    (cells 0 3).gate.form.constant%(cells 0 3).gate.form.slope
  rw [show (cells 0 3).gate.form.slope=5509980288 from rfl,
    show (cells 0 3).gate.form.constant=6230707858 from rfl]
  omega

theorem outside4 (k : ℕ) : Outside (11715267+14348907*k) := outside (by decide +kernel) k

/-- Class 5: `w = 17683416+387420489k`; `s w = 36658+82944t` with `t = 6636585848565792218129+145398897491341278707712k`, and the paired
buyer `65170+147456t` is on b19683_12894 gate 7 `⟨492454744210,297538935552⟩`. -/
theorem floor5 (k : ℕ) : Floor LowDonors (s (17683416+387420489*k)) := by
  refine Or.inr (Or.inl ⟨6636585848565792218129+145398897491341278707712*k,?_,?_⟩)
  · change s (17683416+387420489*k)=82+288*(127+288*(6636585848565792218129+145398897491341278707712*k))
    unfold s
    omega
  refine ⟨selectedBook 0,selected_book 0,(cells 0 0).gate,selected_gate 0 0,?_⟩
  change (82+288*(226+512*(6636585848565792218129+145398897491341278707712*k)))%(cells 0 0).gate.form.slope=
    (cells 0 0).gate.form.constant%(cells 0 0).gate.form.slope
  rw [show (cells 0 0).gate.form.slope=297538935552 from rfl,
    show (cells 0 0).gate.form.constant=492454744210 from rfl]
  omega

theorem outside5 (k : ℕ) : Outside (17683416+387420489*k) := outside (by decide +kernel) k

/-- The five classes together. -/
def Classes (w : ℕ) : Prop :=
  (∃ k, w=316458+531441*k) ∨
  (∃ k, w=18469992+43046721*k) ∨
  (∃ k, w=25037604+43046721*k) ∨
  (∃ k, w=11715267+14348907*k) ∨
  (∃ k, w=17683416+387420489*k)

theorem floor_of_classes {w : ℕ} (hit : Classes w) : Floor LowDonors (s w) ∧ Outside w := by
  rcases hit with ⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact ⟨floor1 k,outside1 k⟩
  · exact ⟨floor2 k,outside2 k⟩
  · exact ⟨floor3 k,outside3 k⟩
  · exact ⟨floor4 k,outside4 k⟩
  · exact ⟨floor5 k,outside5 k⟩

#print axioms floor_of_classes
end CollatzConjecture.Row314ExceptionalStraightHelperFloor
