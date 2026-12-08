import Collatz.Community.Ledger.TriplingClockEightWeakPriceFacts

/-! An affine gate can keep its previous budget through a local cap on the
added charge. A parent meeting several caps receives their minimum. -/
namespace CollatzConjecture.TriplingClockEightThirdPriceBank
open TriplingAffineRoute TriplingAffinePriceBank
open private contains contains_point from Collatz.Community.Ledger.TriplingClockNineZeroPriceBank
open private avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute

structure Cap where
  fee : ℕ
  gate : Form
  seed : ℕ
  stride : ℕ

def caps : List Cap := [
  ⟨1, (467731,497664), 101, 108⟩,
  ⟨1, (1315603,1492992), 285, 324⟩,
  ⟨1, (3932947,4478976), 853, 972⟩,
  ⟨1, (5739283,30233088), 1245, 6561⟩,
  ⟨1, (82536211,113246208), 17911, 24576⟩,
  ⟨1, (86075155,113246208), 18679, 24576⟩,
  ⟨1, (107308819,113246208), 23287, 24576⟩,
  ⟨1, (110847763,113246208), 24055, 24576⟩,
  ⟨1, (178751251,452984832), 38791, 98304⟩,
  ⟨1, (405243667,452984832), 87943, 98304⟩,
  ⟨1, (80987923,905969664), 17575, 196608⟩,
  ⟨1, (208389907,905969664), 45223, 196608⟩,
  ⟨2, (228115,442368), 49, 96⟩,
  ⟨2, (241939,3538944), 52, 768⟩,
  ⟨2, (1126675,3538944), 244, 768⟩,
  ⟨2, (2011411,7077888), 436, 1536⟩,
  ⟨2, (25544467,30233088), 5543, 6561⟩,
  ⟨2, (25885459,84934656), 5617, 18432⟩,
  ⟨2, (73246483,113246208), 15895, 24576⟩,
  ⟨2, (80324371,113246208), 17431, 24576⟩,
  ⟨2, (82508563,254803968), 17905, 55296⟩,
  ⟨2, (252377875,254803968), 54769, 55296⟩,
  ⟨5, (17227,26244), 288, 729⟩,
  ⟨5, (27163,52488), 723, 729⟩,
  ⟨5, (46531,157464), 488, 2187⟩,
  ⟨5, (228115,331776), 49, 72⟩,
  ⟨5, (394003,442368), 85, 96⟩,
  ⟨5, (172891,472392), 3215, 6561⟩,
  ⟨5, (804691,944784), 5915, 6561⟩,
  ⟨5, (886339,944784), 1217, 6561⟩,
  ⟨5, (86995,1259712), 1932, 2187⟩,
  ⟨5, (62227,1769472), 13, 384⟩,
  ⟨5, (2182555,4251528), 29075, 59049⟩,
  ⟨5, (2654947,4251528), 35636, 59049⟩,
  ⟨5, (786835,7558272), 5091, 6561⟩,
  ⟨5, (4705939,7558272), 2661, 6561⟩,
  ⟨5, (5825683,7558272), 2904, 6561⟩,
  ⟨5, (5489299,8503056), 15953, 59049⟩,
  ⟨5, (366931,11337408), 12381, 19683⟩,
  ⟨5, (10071955,12754584), 46472, 177147⟩,
  ⟨5, (27683731,34012224), 50294, 59049⟩,
  ⟨5, (6174307,38263752), 51162, 531441⟩,
  ⟨5, (17771491,38263752), 186539, 531441⟩,
  ⟨6, (73747,186624), 56, 81⟩,
  ⟨6, (1540243,3779136), 1974, 6561⟩,
  ⟨6, (2380051,3779136), 516, 6561⟩,
  ⟨6, (536635,4251528), 10265, 59049⟩,
  ⟨6, (960787,7077888), 208, 1536⟩,
  ⟨6, (492211243,3099363912), 35754882, 43046721⟩,
  ⟨7, (7870123,38263752), 441807, 531441⟩,
  ⟨8, (119827,139968), 147, 243⟩,
  ⟨8, (3807019,4251528), 12820, 59049⟩,
  ⟨8, (21051667,34012224), 4568, 59049⟩,
  ⟨9, (28819,31104), 26, 27⟩,
  ⟨9, (320851,3779136), 5810, 6561⟩,
  ⟨9, (586421155,1033121304), 13130958, 14348907⟩,
  ⟨10, (476947,663552), 103, 144⟩,
  ⟨10, (97333435,114791256), 843195, 1594323⟩]

def charge : List Cap → Form → ℕ
  | [], _ => 11
  | c :: cs, x => if contains c.gate x then min c.fee (charge cs x) else charge cs x

theorem charge_le (cs : List Cap) (x : Form) : charge cs x≤11 := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih => simp only [charge]; split
                    · exact (min_le_right ..).trans ih
                    · exact ih

theorem charge_at (cs : List Cap) (x : Form) (k : ℕ) :
    charge cs (value x k,0) ≤ charge cs x := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [charge]
    by_cases h : contains c.gate x=true
    · rw [ite_eq_left h,ite_eq_left (contains_point h k)]
      exact min_le_min le_rfl ih
    · rw [ite_eq_right h]
      split
      · exact (min_le_right ..).trans ih
      · exact ih

theorem attained (cs : List Cap) (x : Form) :
    charge cs x=11 ∨ ∃ c∈cs,contains c.gate x=true ∧ charge cs x=c.fee := by
  induction cs with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
    by_cases h : contains c.gate x=true
    · simp only [charge,ite_eq_left h]
      by_cases lower : c.fee≤charge cs x
      · exact Or.inr ⟨c,List.mem_cons_self,h,min_eq_left lower⟩
      rw [min_eq_right (Nat.le_of_not_ge lower)]
      rcases ih with hd|⟨e,he,ad,pr⟩
      · exact Or.inl hd
      · exact Or.inr ⟨e,List.mem_cons_of_mem c he,ad,pr⟩
    · simp only [charge,ite_eq_right h]
      rcases ih with hd|⟨e,he,ad,pr⟩
      · exact Or.inl hd
      · exact Or.inr ⟨e,List.mem_cons_of_mem c he,ad,pr⟩

def raiseRule (prior : Rule) : Rule := ⟨prior.permit,fun x =>
  if avoids x 4608 2323 then prior.fee x else max (prior.fee x) (charge caps x)⟩

def rule := raiseRule TriplingClockEightWeakPriceBank.rule

def rank (base : ℕ→ℕ) (n : ℕ) : ℕ :=
  if n%4608=2323 then max (TriplingClockEightWeakPriceBank.rank base n) (charge caps (n,0)*n)
  else TriplingClockEightWeakPriceBank.rank base n

theorem off (base : ℕ→ℕ) {n : ℕ} (h : n%4608≠2323) :
    rank base n=TriplingClockEightWeakPriceBank.rank base n := ite_eq_right h

theorem extends_rank (base : ℕ→ℕ) (n : ℕ) :
    TriplingClockEightWeakPriceBank.rank base n≤rank base n := by
  unfold rank
  split
  · exact le_max_left ..
  · exact le_rfl

theorem budget (base : ℕ→ℕ) {n : ℕ} (h : n%4608=2323) :
    charge caps (n,0)*n≤rank base n := by
  rw [rank,ite_eq_left h];exact le_max_right ..

theorem prices_raise {prior : Rule} {W : ℕ→ℕ} {base : ℕ→ℕ}
    (oracle : Prices prior W) (old : ∀ n,TriplingClockEightWeakPriceBank.rank base n ≤ W n) :
    Prices (raiseRule prior) (rank base) := by
  intro x k ok
  have px:= (old (value x k)).trans (oracle x k ok)
  change rank base (value x k) ≤ (if avoids x 4608 2323=true then _ else _)*_
  by_cases h : avoids x 4608 2323=true
  · rw [ite_eq_left h,off base (avoids_sound h k)];exact px
  rw [ite_eq_right h]
  have before := px.trans (Nat.mul_le_mul_right (value x k) (le_max_left (prior.fee x) (charge caps x)))
  unfold rank
  split
  · exact max_le before (Nat.mul_le_mul_right _ ((charge_at caps x k).trans (le_max_right ..)))
  · exact before

theorem prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) : Prices rule (rank base) :=
  prices_raise (TriplingClockEightWeakPriceBank.prices hb) (fun _ => le_rfl)

end CollatzConjecture.TriplingClockEightThirdPriceBank
#print axioms CollatzConjecture.TriplingClockEightThirdPriceBank.prices
