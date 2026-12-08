import Collatz.Community.Ledger.TriplingClockEightOnePriceBank

/-! A capped fourfold charge on the depth-two, fourth-exponent clock-seven
progression. Existing charges give a pointwise lower bound for the new rank. -/
namespace CollatzConjecture.TriplingClockSevenFourthPriceBank
open TriplingAffineRoute TriplingAffinePriceBank
open TriplingClockEightThirdPriceBank (Cap)
open private contains from Collatz.Community.Ledger.TriplingClockNineZeroPriceBank
open private avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute

def caps : List Cap := [
  ⟨1, (2696644,5038848), 839, 2187⟩,
  ⟨1, (7993540,42467328), 867, 4608⟩,
  ⟨1, (13301956,42467328), 1443, 4608⟩,
  ⟨1, (17946820,84934656), 1947, 9216⟩,
  ⟨1, (3567556,5038848), 2027, 2187⟩,
  ⟨1, (29227204,42467328), 3171, 4608⟩,
  ⟨1, (35162308,45349632), 3815, 19683⟩,
  ⟨1, (49797316,84934656), 5403, 9216⟩,
  ⟨1, (189028,5668704), 5556, 19683⟩,
  ⟨1, (60414148,84934656), 6555, 9216⟩,
  ⟨1, (100227268,339738624), 10875, 36864⟩,
  ⟨1, (185161924,339738624), 20091, 36864⟩,
  ⟨1, (270096580,339738624), 29307, 36864⟩,
  ⟨1, (2813428,25509168), 174684, 177147⟩,
  ⟨1, (40814740,76527504), 228630, 531441⟩,
  ⟨1, (1075444660,2066242608), 6170138, 14348907⟩,
  ⟨2, (21700,248832), 2, 27⟩,
  ⟨2, (108100,279936), 224, 243⟩,
  ⟨2, (4076740,5308416), 442, 576⟩,
  ⟨2, (1785124,2834352), 4499, 19683⟩,
  ⟨2, (5564260,8503056), 50426, 59049⟩,
  ⟨2, (360154612,2066242608), 3402104, 14348907⟩,
  ⟨3, (53956,186624), 46, 81⟩,
  ⟨3, (491716,14155776), 53, 1536⟩,
  ⟨3, (235252,314928), 2178, 2187⟩,
  ⟨3, (381988,944784), 5987, 6561⟩,
  ⟨3, (2203876,12754584), 27918, 177147⟩,
  ⟨3, (208641988,1224440064), 155499, 531441⟩,
  ⟨3, (70683220,76527504), 265086, 531441⟩,
  ⟨3, (349905844,688747536), 1308443, 4782969⟩]

def charge (cs : List Cap) (x : Form) : ℕ :=
  min 4 (TriplingClockEightOnePriceBank.charge cs x)

theorem charge_le (cs : List Cap) (x : Form) : charge cs x ≤ 4 := min_le_left ..

theorem charge_at (cs : List Cap) (x : Form) (k : ℕ) : charge cs (value x k,0) ≤ charge cs x :=
  min_le_min le_rfl (TriplingClockEightOnePriceBank.charge_at cs x k)

theorem attained (cs : List Cap) (x : Form) :
    charge cs x=4 ∨ ∃ c∈cs, contains c.gate x=true ∧ charge cs x=c.fee := by
  unfold charge
  rcases TriplingClockEightOnePriceBank.attained cs x with h|⟨c,mem,hit,h⟩
  · exact Or.inl (by rw [h];decide)
  · by_cases four : 4≤c.fee
    · exact Or.inl (by rw [h,min_eq_left four])
    · exact Or.inr ⟨c,mem,hit,by rw [h,min_eq_right (by omega)]⟩

def raiseRule (prior : Rule) : Rule := ⟨prior.permit,fun x =>
  if avoids x 9216 3268 then prior.fee x else max (prior.fee x) (charge caps x)⟩

def rule := raiseRule TriplingClockEightOnePriceBank.rule

def rank (base : ℕ→ℕ) (n : ℕ) : ℕ :=
  if n%9216=3268 then max (TriplingClockEightOnePriceBank.rank base n) (charge caps (n,0)*n)
  else TriplingClockEightOnePriceBank.rank base n

theorem off (base : ℕ→ℕ) {n : ℕ} (h : n%9216≠3268) :
    rank base n=TriplingClockEightOnePriceBank.rank base n := ite_eq_right h

theorem extends_rank (base : ℕ→ℕ) (n : ℕ) :
    TriplingClockEightOnePriceBank.rank base n≤rank base n := by
  unfold rank
  split
  · exact le_max_left ..
  · exact le_rfl

theorem upper (base : ℕ→ℕ) (n : ℕ) :
    rank base n ≤ max (TriplingClockEightOnePriceBank.rank base n) (4*n) := by
  unfold rank
  split
  · exact max_le_max le_rfl (Nat.mul_le_mul_right n (charge_le caps _))
  · exact le_max_left ..

theorem budget (base : ℕ→ℕ) {n : ℕ} (h : n%9216=3268) :
    charge caps (n,0)*n≤rank base n := by
  rw [rank,ite_eq_left h];exact le_max_right ..

theorem prices_raise {prior : Rule} {W : ℕ→ℕ} {base : ℕ→ℕ}
    (oracle : Prices prior W) (old : ∀ n,TriplingClockEightOnePriceBank.rank base n ≤ W n) :
    Prices (raiseRule prior) (rank base) := by
  intro x k ok
  have px:= (old (value x k)).trans (oracle x k ok)
  change rank base (value x k) ≤ (if avoids x 9216 3268=true then _ else _)*_
  by_cases h : avoids x 9216 3268=true
  · rw [ite_eq_left h,off base (avoids_sound h k)];exact px
  rw [ite_eq_right h]
  have before := px.trans (Nat.mul_le_mul_right (value x k) (le_max_left (prior.fee x) (charge caps x)))
  unfold rank
  split
  · exact max_le before (Nat.mul_le_mul_right _ ((charge_at caps x k).trans (le_max_right ..)))
  · exact before

theorem prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) : Prices rule (rank base) :=
  prices_raise (TriplingClockEightOnePriceBank.prices hb) (fun _ => le_rfl)

end CollatzConjecture.TriplingClockSevenFourthPriceBank
#print axioms CollatzConjecture.TriplingClockSevenFourthPriceBank.prices
