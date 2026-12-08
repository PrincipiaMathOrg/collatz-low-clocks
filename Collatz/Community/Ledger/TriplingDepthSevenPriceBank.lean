import Collatz.Community.Ledger.TriplingClockSevenFourthPriceBank

/-! A capped surcharge on integers congruent to `384` modulo `512`. -/
namespace CollatzConjecture.TriplingDepthSevenPriceBank
open TriplingAffineRoute TriplingAffinePriceBank
open TriplingClockEightThirdPriceBank (Cap)
open private contains contains_point from Collatz.Community.Ledger.TriplingClockNineZeroPriceBank
open private avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute

def caps : List Cap := [
  ⟨16, (39808,373248), 77, 729⟩,
  ⟨16, (81280,373248), 158, 729⟩,
  ⟨16, (122752,373248), 239, 729⟩,
  ⟨16, (233344,373248), 455, 729⟩,
  ⟨16, (260992,373248), 509, 729⟩,
  ⟨16, (578944,1119744), 1130, 2187⟩,
  ⟨16, (2873728,3359232), 5612, 6561⟩,
  ⟨25, (7552,373248), 14, 729⟩,
  ⟨75, (21376,41472), 41, 81⟩,
  ⟨134, (7085440,17915904), 13838, 34992⟩,
  ⟨134, (13803904,35831808), 26960, 69984⟩,
  ⟨134, (18282880,35831808), 35708, 69984⟩,
  ⟨134, (31719808,71663616), 61952, 139968⟩,
  ⟨134, (36198784,71663616), 70700, 139968⟩,
  ⟨134, (40677760,71663616), 79448, 139968⟩,
  ⟨134, (58593664,573308928), 114440, 1119744⟩,
  ⟨134, (130257280,143327232), 254408, 279936⟩,
  ⟨134, (918557056,1146617856), 1794056, 2239488⟩]

def charge : List Cap → Form → ℕ
  | [], _ => 152
  | c :: cs, x => if contains c.gate x then min c.fee (charge cs x) else charge cs x

theorem charge_le (cs : List Cap) (x : Form) : charge cs x≤152 := by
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
    charge cs x=152 ∨ ∃ c∈cs,contains c.gate x=true ∧ charge cs x=c.fee := by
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
  if avoids x 512 384 then prior.fee x else max (prior.fee x) (charge caps x)⟩

def rule := raiseRule TriplingClockSevenFourthPriceBank.rule

def rank (base : ℕ→ℕ) (n : ℕ) : ℕ :=
  if n%512=384 then max (TriplingClockSevenFourthPriceBank.rank base n) (charge caps (n,0)*n)
  else TriplingClockSevenFourthPriceBank.rank base n

theorem off (base : ℕ→ℕ) {n : ℕ} (h : n%512≠384) :
    rank base n=TriplingClockSevenFourthPriceBank.rank base n := ite_eq_right h

theorem extends_rank (base : ℕ→ℕ) (n : ℕ) :
    TriplingClockSevenFourthPriceBank.rank base n≤rank base n := by
  unfold rank
  split
  · exact le_max_left ..
  · exact le_rfl

theorem upper (base : ℕ→ℕ) (n : ℕ) :
    rank base n ≤ max (TriplingClockSevenFourthPriceBank.rank base n) (152*n) := by
  unfold rank
  split
  · exact max_le_max le_rfl (Nat.mul_le_mul_right n (charge_le caps _))
  · exact le_max_left ..

theorem budget (base : ℕ→ℕ) {n : ℕ} (h : n%512=384) :
    charge caps (n,0)*n≤rank base n := by
  rw [rank,ite_eq_left h];exact le_max_right ..

theorem prices_raise {prior : Rule} {W : ℕ→ℕ} {base : ℕ→ℕ}
    (oracle : Prices prior W) (old : ∀ n,TriplingClockSevenFourthPriceBank.rank base n ≤ W n) :
    Prices (raiseRule prior) (rank base) := by
  intro x k ok
  have px:= (old (value x k)).trans (oracle x k ok)
  change rank base (value x k) ≤ (if avoids x 512 384=true then _ else _)*_
  by_cases h : avoids x 512 384=true
  · rw [ite_eq_left h,off base (avoids_sound h k)];exact px
  rw [ite_eq_right h]
  have before := px.trans (Nat.mul_le_mul_right (value x k) (le_max_left (prior.fee x) (charge caps x)))
  unfold rank
  split
  · exact max_le before (Nat.mul_le_mul_right _ ((charge_at caps x k).trans (le_max_right ..)))
  · exact before

theorem prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) : Prices rule (rank base) :=
  prices_raise (TriplingClockSevenFourthPriceBank.prices hb) (fun _ => le_rfl)

end CollatzConjecture.TriplingDepthSevenPriceBank
#print axioms CollatzConjecture.TriplingDepthSevenPriceBank.prices
