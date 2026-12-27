import Collatz.Ledger.TriplingFiniteUpperComplement
import Collatz.Community.Ledger.TriplingClockElevenPriceBank

/-!
ClockSevenSquare for the Principia server. Adapted by Fabian Franz with Astra (ChatGPT).
Rank namespaces below are prefixed to avoid conflicts with separate upstream imports.
Collatz from the low clocks
Copyright 2026 The Collatz low-clocks authors (see AUTHORS.md)

This product includes the low-clock reduction of the Collatz conjecture developed in the Collatz project on Principia
(https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5) by Anton Shakov, Alexander Kolpakov, Christian
Kudeba, Sven Ullrich, Eric Hou and the other contributors listed in README.md and AUTHORS.md.

Licensed under the Apache License, Version 2.0 (see LICENSE). Under section 4(d) of the License, any redistribution or
derivative work must keep this NOTICE file. If you use this reduction, its theorems or its method in your own work,
including to complete or extend the proof, please cite it as given in CITATION.cff.

Challenge.lean is adapted from FormalConjectures/Wikipedia/CollatzConjecture.lean in google-deepmind/formal-conjectures
(https://github.com/google-deepmind/formal-conjectures), licensed under the Apache License 2.0; its header lists the two
edits (imports and metadata), which do not change the statement. Copyright 2025 The Formal Conjectures Authors.

The files under Erdos1135/ and FormalConjectures/ are ports of upstream Lean sources for Lean 4.36.0. Their upstream
license notices, the list of ported files and the source archive digests are in mazur-upstream-notices/.

All other files are the work of the authors listed in AUTHORS.md, contributed through Principia
(https://principia-math.com).


R6 prices and factor-38 interval for the clock-seven comparisons.
Extracted from PrincipiaMathOrg/collatz-low-clocks 2d8cad26beeb2b62f22a27d91456a613001bb32a
(Apache-2.0, see upstream NOTICE, AUTHORS.md and CITATION.cff).
This file combines the relevant rank, prices and interval proofs, omitting
intermediate lower-rank interval checks and unused transport theorems.
-/

namespace CollatzConjecture.SquareTriplingClockTenPolePriceBank
open TriplingAffineRoute TriplingDescentWords TriplingAffinePriceBank
open TriplingClockTwelvePriceBank (raiseRule raiseRank)
open private le_raise raise_le from Collatz.Community.Ledger.TriplingClockTwelvePriceBank

def rule : Rule := raiseRule TriplingClockElevenPriceBank.rule 9795520512 5385623059 2

def rank (base : ℕ → ℕ) : ℕ → ℕ :=
  raiseRank (TriplingClockElevenPriceBank.rank base) 9795520512 5385623059 2

theorem extends_rank (base : ℕ → ℕ) (n : ℕ) :
    TriplingClockElevenPriceBank.rank base n ≤ rank base n :=
  le_raise _ 9795520512 5385623059 2 n

theorem bounds {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n ≤ rank base n ∧ rank base n ≤ 2^20*n :=
  ⟨(TriplingClockElevenPriceBank.bounds hb n).1.trans (extends_rank base n),
   raise_le (TriplingClockElevenPriceBank.bounds hb n).2 (by decide) 9795520512 5385623059⟩

theorem prices {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) : Prices rule (rank base) :=
  TriplingClockTwelvePriceBank.prices_raise (TriplingClockElevenPriceBank.prices hb) 9795520512 5385623059 2
end CollatzConjecture.SquareTriplingClockTenPolePriceBank

namespace CollatzConjecture.SquareTriplingClockNineWeakPriceBank
open TriplingAffineRoute TriplingDescentWords TriplingAffinePriceBank
open TriplingClockTwelvePriceBank (raiseRule raiseRank)
open private le_raise raise_le from Collatz.Community.Ledger.TriplingClockTwelvePriceBank

def rule : Rule := raiseRule SquareTriplingClockTenPolePriceBank.rule 20266198323167232 5912132844161260 2

def rank (base : ℕ → ℕ) : ℕ → ℕ :=
  raiseRank (SquareTriplingClockTenPolePriceBank.rank base) 20266198323167232 5912132844161260 2

theorem extends_rank (base : ℕ → ℕ) (n : ℕ) :
    SquareTriplingClockTenPolePriceBank.rank base n ≤ rank base n :=
  le_raise _ 20266198323167232 5912132844161260 2 n

theorem bounds {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n ≤ rank base n ∧ rank base n ≤ 2^20*n :=
  ⟨(SquareTriplingClockTenPolePriceBank.bounds hb n).1.trans (extends_rank base n),
   raise_le (SquareTriplingClockTenPolePriceBank.bounds hb n).2 (by decide) 20266198323167232 5912132844161260⟩

theorem prices {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base) : Prices rule (rank base) :=
  TriplingClockTwelvePriceBank.prices_raise (SquareTriplingClockTenPolePriceBank.prices hb) 20266198323167232 5912132844161260 2
end CollatzConjecture.SquareTriplingClockNineWeakPriceBank

namespace CollatzConjecture.SquareTriplingClockNineZeroPriceBank
open TriplingAffineRoute TriplingDescentWords TriplingAffinePriceBank
open private avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute

def contains (r x : Form) : Bool := decide (x.1%r.2=r.1%r.2 ∧ x.2%r.2=0)
theorem contains_point {r x : Form} (h : contains r x=true) (k : ℕ) :
    contains r (value x k,0)=true := by
  have hh := of_decide_eq_true h
  change x.1%r.2=r.1%r.2 ∧ x.2%r.2=0 at hh
  apply decide_eq_true
  simp only [value, Nat.zero_mod, and_true]
  rw [Nat.add_mod,Nat.mul_mod,hh.2,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,hh.1]

private def low : Form := (4349971,17915904)
private def middle : List Form := [(27163, 52488), (17227, 26244), (46531, 157464), (366931, 11337408), (86995, 1259712), (886339, 944784), (4705939, 7558272), (2654947, 4251528), (172891, 472392), (786835, 7558272), (804691, 944784), (5825683, 7558272), (27683731, 34012224), (5489299, 8503056), (2182555, 4251528), (10071955, 12754584), (17771491, 38263752), (6174307, 38263752)]

def band (x : Form) : ℕ :=
  if contains low x then 2 else if middle.any (fun r => contains r x) then 5 else 6

private theorem band_sound (x : Form) (k : ℕ) : band (value x k,0) ≤ band x := by
  unfold band
  by_cases lowHit : contains low x=true
  · simp only [lowHit,contains_point lowHit k,ite_true,le_refl]
  simp only [ite_eq_right lowHit]
  by_cases midHit : middle.any (fun r => contains r x)=true
  · obtain ⟨r,mem,h⟩ := List.any_eq_true.mp midHit
    have atPoint : middle.any (fun r => contains r (value x k,0))=true :=
      List.any_eq_true.mpr ⟨r,mem,contains_point h k⟩
    simp only [midHit,atPoint,ite_true]
    split <;> decide
  · simp only [ite_eq_right midHit]
    split <;> first | decide | split <;> decide

def rank (base : ℕ→ℕ) (n : ℕ) : ℕ :=
  if n%9216=19 then max (SquareTriplingClockNineWeakPriceBank.rank base n) (band (n,0)*n)
  else SquareTriplingClockNineWeakPriceBank.rank base n

def rule : Rule := ⟨SquareTriplingClockNineWeakPriceBank.rule.permit, fun x =>
  if avoids x 9216 19 then SquareTriplingClockNineWeakPriceBank.rule.fee x
  else max (SquareTriplingClockNineWeakPriceBank.rule.fee x) (band x)⟩

theorem rank_eq_of_off (base : ℕ→ℕ) {n : ℕ} (off : n%9216≠19) :
    rank base n=SquareTriplingClockNineWeakPriceBank.rank base n := ite_eq_right off

theorem extends_rank (base : ℕ→ℕ) (n : ℕ) : SquareTriplingClockNineWeakPriceBank.rank base n≤rank base n := by
  unfold rank
  split
  · exact le_max_left ..
  · exact le_rfl

theorem marked_budget (base : ℕ→ℕ) {n : ℕ} (h : n%9216=19) : band (n,0)*n≤rank base n := by
  rw [rank,ite_eq_left h]
  exact le_max_right ..

theorem bounds {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n≤rank base n ∧ rank base n≤2^20*n := by
  refine ⟨(SquareTriplingClockNineWeakPriceBank.bounds hb n).1.trans (extends_rank base n),?_⟩
  have upper := (SquareTriplingClockNineWeakPriceBank.bounds hb n).2
  unfold rank
  split
  · apply max_le upper (Nat.mul_le_mul_right n _)
    unfold band
    split <;> first | decide | split <;> decide
  · exact upper

theorem prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) : Prices rule (rank base) := by
  intro x k ok
  have old := SquareTriplingClockNineWeakPriceBank.prices hb x k ok
  change rank base (value x k)≤(if avoids x 9216 19=true then _ else _)*_
  by_cases off : avoids x 9216 19=true
  · rw [ite_eq_left off,rank_eq_of_off base (avoids_sound off k)]
    exact old
  rw [ite_eq_right off]
  have h := old.trans (Nat.mul_le_mul_right (value x k) (le_max_left (SquareTriplingClockNineWeakPriceBank.rule.fee x) (band x)))
  unfold rank
  split
  · exact max_le h (Nat.mul_le_mul_right _ ((band_sound x k).trans (le_max_right ..)))
  · exact h
end CollatzConjecture.SquareTriplingClockNineZeroPriceBank

namespace CollatzConjecture.SquareTriplingClockEightWeakPriceBank
open TriplingAffineRoute TriplingDescentWords TriplingAffinePriceBank

def rule : Rule := TriplingClockTwelvePriceBank.raiseRule
  SquareTriplingClockNineZeroPriceBank.rule 2359296 226540 2

def rank (base : ℕ→ℕ) : ℕ→ℕ := TriplingClockTwelvePriceBank.raiseRank
  (SquareTriplingClockNineZeroPriceBank.rank base) 2359296 226540 2

theorem prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) : Prices rule (rank base) :=
  TriplingClockTwelvePriceBank.prices_raise (SquareTriplingClockNineZeroPriceBank.prices hb) 2359296 226540 2

theorem extends_rank_old (base : ℕ→ℕ) (n : ℕ) : SquareTriplingClockNineZeroPriceBank.rank base n≤rank base n := by
  unfold rank TriplingClockTwelvePriceBank.raiseRank
  split
  · exact le_max_left ..
  · exact le_rfl
theorem bounds {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n≤rank base n ∧ rank base n≤2^20*n := by
  refine ⟨(SquareTriplingClockNineZeroPriceBank.bounds hb n).1.trans (extends_rank_old base n),?_⟩
  have old:=(SquareTriplingClockNineZeroPriceBank.bounds hb n).2
  unfold rank TriplingClockTwelvePriceBank.raiseRank
  split
  · exact max_le old (Nat.mul_le_mul_right n (by decide))
  · exact old
end CollatzConjecture.SquareTriplingClockEightWeakPriceBank

namespace CollatzConjecture.SquareTriplingClockEightThirdPriceBank
open TriplingAffineRoute TriplingAffinePriceBank
open SquareTriplingClockNineZeroPriceBank (contains contains_point)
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

def rule := raiseRule SquareTriplingClockEightWeakPriceBank.rule

def rank (base : ℕ→ℕ) (n : ℕ) : ℕ :=
  if n%4608=2323 then max (SquareTriplingClockEightWeakPriceBank.rank base n) (charge caps (n,0)*n)
  else SquareTriplingClockEightWeakPriceBank.rank base n

theorem off (base : ℕ→ℕ) {n : ℕ} (h : n%4608≠2323) :
    rank base n=SquareTriplingClockEightWeakPriceBank.rank base n := ite_eq_right h

theorem extends_rank (base : ℕ→ℕ) (n : ℕ) :
    SquareTriplingClockEightWeakPriceBank.rank base n≤rank base n := by
  unfold rank
  split
  · exact le_max_left ..
  · exact le_rfl

theorem budget (base : ℕ→ℕ) {n : ℕ} (h : n%4608=2323) :
    charge caps (n,0)*n≤rank base n := by
  rw [rank,ite_eq_left h];exact le_max_right ..

theorem prices_raise {prior : Rule} {W : ℕ→ℕ} {base : ℕ→ℕ}
    (oracle : Prices prior W) (old : ∀ n,SquareTriplingClockEightWeakPriceBank.rank base n ≤ W n) :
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
  prices_raise (SquareTriplingClockEightWeakPriceBank.prices hb) (fun _ => le_rfl)

theorem bounds {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n ≤ rank base n ∧ rank base n ≤ 2^20*n := by
  obtain ⟨lo,hi⟩:=SquareTriplingClockEightWeakPriceBank.bounds hb n
  refine ⟨lo.trans (extends_rank base n),?_⟩
  unfold rank
  split
  · exact max_le hi (Nat.mul_le_mul_right n ((charge_le caps (n,0)).trans (by decide)))
  · exact hi
end CollatzConjecture.SquareTriplingClockEightThirdPriceBank

namespace CollatzConjecture.SquareTriplingClockEightOnePriceBank
open TriplingAffineRoute TriplingAffinePriceBank
open SquareTriplingClockEightThirdPriceBank (Cap)
open SquareTriplingClockNineZeroPriceBank (contains)
open private avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute

def caps : List Cap := [
  ⟨1, (153766,279936), 47, 243⟩,
  ⟨1, (143398,1119744), 137, 243⟩,
  ⟨1, (1834534,3538944), 199, 384⟩,
  ⟨1, (184870,3359232), 20, 729⟩,
  ⟨1, (1742374,6718464), 189, 729⟩,
  ⟨1, (2424358,3359232), 263, 729⟩,
  ⟨1, (10635814,13436928), 1154, 1458⟩,
  ⟨1, (4663846,10077696), 506, 2187⟩,
  ⟨1, (253702,314928), 1326, 2187⟩,
  ⟨1, (5626918,10077696), 1704, 2187⟩,
  ⟨1, (1131814,2519424), 1763, 2187⟩,
  ⟨1, (8023078,10077696), 1964, 2187⟩,
  ⟨1, (575398,629856), 1976, 2187⟩,
  ⟨1, (33030694,40310784), 3584, 4374⟩,
  ⟨1, (3934630,7558272), 1247, 6561⟩,
  ⟨1, (148726,944784), 2784, 6561⟩,
  ⟨1, (20501542,30233088), 5505, 6561⟩,
  ⟨1, (3023398,90699264), 328, 19683⟩,
  ⟨1, (288694,2834352), 1569, 19683⟩,
  ⟨1, (50370598,90699264), 15307, 19683⟩,
  ⟨1, (3895750,5668704), 15800, 19683⟩,
  ⟨1, (11197414,34012224), 34430, 59049⟩,
  ⟨1, (5327542,8503056), 36561, 59049⟩,
  ⟨1, (23348134,34012224), 39439, 59049⟩,
  ⟨1, (3639142,17006112), 40991, 59049⟩,
  ⟨1, (31150,4251528), 58591, 59049⟩,
  ⟨1, (43853734,51018336), 159762, 177147⟩,
  ⟨1, (19400734,38263752), 39472, 531441⟩,
  ⟨1, (4124386,19131876), 52346, 531441⟩,
  ⟨1, (33298390,38263752), 111562, 531441⟩,
  ⟨1, (149437702,153055008), 298543, 531441⟩,
  ⟨1, (28107334,38263752), 385023, 531441⟩,
  ⟨1, (12116926,38263752), 487085, 531441⟩,
  ⟨1, (105948190,114791256), 48863, 1594323⟩,
  ⟨1, (99139222,114791256), 1081943, 1594323⟩,
  ⟨1, (58807558,114791256), 1351591, 1594323⟩,
  ⟨1, (1174708630,3099363912), 800069, 43046721⟩,
  ⟨1, (4297132270,9298091736), 37795847, 129140163⟩,
  ⟨2, (148006,373248), 16, 81⟩,
  ⟨2, (230950,373248), 25, 81⟩,
  ⟨2, (452134,746496), 49, 81⟩,
  ⟨2, (106534,373248), 52, 81⟩,
  ⟨2, (931366,1119744), 101, 243⟩,
  ⟨2, (262,17496), 205, 243⟩,
  ⟨2, (1023526,8957952), 111, 972⟩,
  ⟨2, (37414,10077696), 4, 2187⟩,
  ⟨2, (1530406,10077696), 166, 2187⟩,
  ⟨2, (3023398,10077696), 328, 2187⟩,
  ⟨2, (7502374,10077696), 814, 2187⟩,
  ⟨2, (8995366,10077696), 976, 2187⟩,
  ⟨2, (9741862,10077696), 1057, 2187⟩,
  ⟨2, (1157158,10077696), 1219, 2187⟩,
  ⟨2, (1903654,10077696), 1300, 2187⟩,
  ⟨2, (4143142,10077696), 1543, 2187⟩,
  ⟨2, (6382630,10077696), 1786, 2187⟩,
  ⟨2, (4516390,30233088), 490, 6561⟩,
  ⟨2, (5262886,30233088), 571, 6561⟩,
  ⟨2, (7502374,30233088), 814, 6561⟩,
  ⟨2, (15713830,30233088), 1705, 6561⟩,
  ⟨2, (716518,1889568), 2128, 6561⟩,
  ⟨2, (12354598,30233088), 4621, 6561⟩,
  ⟨2, (15340582,30233088), 4945, 6561⟩,
  ⟨2, (25791526,30233088), 6079, 6561⟩,
  ⟨2, (463726,472392), 6560, 6561⟩,
  ⟨2, (36550,1417176), 619, 19683⟩,
  ⟨2, (1039366,5668704), 1958, 19683⟩,
  ⟨2, (351478,1417176), 2806, 19683⟩,
  ⟨2, (666406,1417176), 4993, 19683⟩,
  ⟨2, (1296262,1417176), 9367, 19683⟩,
  ⟨2, (2669086,4251528), 8132, 59049⟩,
  ⟨2, (1708750,4251528), 12641, 59049⟩,
  ⟨2, (3613870,4251528), 14693, 59049⟩,
  ⟨2, (307126,4251528), 21254, 59049⟩,
  ⟨2, (2354158,4251528), 25628, 59049⟩,
  ⟨2, (1251910,4251528), 27815, 59049⟩,
  ⟨2, (149662,4251528), 30002, 59049⟩,
  ⟨2, (2196694,4251528), 34376, 59049⟩,
  ⟨2, (1094446,4251528), 36563, 59049⟩,
  ⟨2, (3141478,4251528), 40937, 59049⟩,
  ⟨2, (2039230,4251528), 43124, 59049⟩,
  ⟨2, (645022,4251528), 44818, 59049⟩,
  ⟨2, (1589806,4251528), 51379, 59049⟩,
  ⟨2, (5818366,12754584), 10319, 177147⟩,
  ⟨2, (12360934,25509168), 78843, 177147⟩,
  ⟨2, (6762646,12754584), 97611, 177147⟩,
  ⟨2, (3141478,12754584), 99986, 177147⟩,
  ⟨2, (7235542,12754584), 108734, 177147⟩,
  ⟨2, (622054,12754584), 121856, 177147⟩,
  ⟨2, (10069894,12754584), 128417, 177147⟩,
  ⟨2, (11117062,12754584), 150674, 177147⟩,
  ⟨2, (1196830,12754584), 170357, 177147⟩,
  ⟨2, (14458690,19131876), 136505, 531441⟩,
  ⟨2, (14926942,38263752), 271492, 531441⟩,
  ⟨2, (2751922,19131876), 409259, 531441⟩,
  ⟨2, (43472566,57395628), 926435, 1594323⟩,
  ⟨2, (59885830,344373768), 1351708, 4782969⟩,
  ⟨3, (457894,839808), 323, 729⟩,
  ⟨3, (177958,839808), 566, 729⟩,
  ⟨3, (84646,839808), 647, 729⟩,
  ⟨3, (201286,209952), 728, 729⟩,
  ⟨3, (38422,157464), 380, 2187⟩,
  ⟨3, (560998,629856), 1291, 2187⟩,
  ⟨3, (2324134,2519424), 1619, 2187⟩,
  ⟨3, (271270,629856), 1943, 2187⟩,
  ⟨3, (567622,1889568), 3137, 6561⟩,
  ⟨3, (1617382,1889568), 3866, 6561⟩,
  ⟨3, (1358182,1889568), 4658, 6561⟩,
  ⟨3, (1190854,1889568), 5665, 6561⟩,
  ⟨3, (987526,1889568), 6053, 6561⟩,
  ⟨3, (1197478,5668704), 7511, 19683⟩,
  ⟨3, (9233830,17006112), 8383, 59049⟩,
  ⟨3, (4348594,19131876), 276572, 531441⟩,
  ⟨3, (15624406,38263752), 508225, 531441⟩,
  ⟨3, (3721654,19131876), 523541, 531441⟩,
  ⟨3, (105582070,172186884), 235658, 4782969⟩,
  ⟨3, (307396918,344373768), 1154363, 4782969⟩,
  ⟨3, (142433974,172186884), 4125819, 4782969⟩,
  ⟨3, (1371842974,3099363912), 3175577, 43046721⟩,
  ⟨4, (319294,1417176), 1111, 19683⟩,
  ⟨4, (634222,1417176), 3298, 19683⟩,
  ⟨4, (949150,1417176), 5485, 19683⟩,
  ⟨4, (452566,1417176), 9583, 19683⟩,
  ⟨4, (3311110,5668704), 12046, 19683⟩,
  ⟨4, (919486,1417176), 13478, 19683⟩,
  ⟨4, (1335430,2834352), 14292, 19683⟩,
  ⟨4, (1018630,1417176), 16718, 19683⟩,
  ⟨4, (5125510,5668704), 19624, 19683⟩,
  ⟨4, (17234470,68024448), 1870, 59049⟩,
  ⟨4, (1759294,4251528), 6188, 59049⟩,
  ⟨4, (3648862,4251528), 19310, 59049⟩,
  ⟨4, (62584102,68024448), 21553, 59049⟩,
  ⟨4, (1137646,2125764), 25496, 59049⟩,
  ⟨4, (342118,4251528), 25871, 59049⟩,
  ⟨4, (3697390,4251528), 40536, 59049⟩,
  ⟨4, (39909286,68024448), 41236, 59049⟩,
  ⟨4, (4774150,8503056), 46650, 59049⟩,
  ⟨4, (390646,4251528), 47097, 59049⟩,
  ⟨4, (3940966,4251528), 55786, 59049⟩,
  ⟨4, (814510,4251528), 58676, 59049⟩,
  ⟨4, (11679526,12754584), 45554, 177147⟩,
  ⟨4, (11666278,12754584), 100911, 177147⟩,
  ⟨4, (9955702,25509168), 114565, 177147⟩,
  ⟨4, (3176470,12754584), 163652, 177147⟩,
  ⟨4, (26961814,76527504), 409810, 531441⟩,
  ⟨4, (527141494,1033121304), 9249467, 14348907⟩]

def charge (cs : List Cap) (x : Form) : ℕ :=
  min 5 (SquareTriplingClockEightThirdPriceBank.charge cs x)

theorem charge_le (cs : List Cap) (x : Form) : charge cs x ≤ 5 := min_le_left ..

theorem charge_at (cs : List Cap) (x : Form) (k : ℕ) : charge cs (value x k,0) ≤ charge cs x :=
  min_le_min le_rfl (SquareTriplingClockEightThirdPriceBank.charge_at cs x k)

theorem attained (cs : List Cap) (x : Form) :
    charge cs x=5 ∨ ∃ c∈cs, contains c.gate x=true ∧ charge cs x=c.fee := by
  unfold charge
  rcases SquareTriplingClockEightThirdPriceBank.attained cs x with h|⟨c,mem,hit,h⟩
  · exact Or.inl (by rw [h];decide)
  · by_cases five : 5≤c.fee
    · exact Or.inl (by rw [h,min_eq_left five])
    · exact Or.inr ⟨c,mem,hit,by rw [h,min_eq_right (by omega)]⟩

def raiseRule (prior : Rule) : Rule := ⟨prior.permit,fun x =>
  if avoids x 9216 550 then prior.fee x else max (prior.fee x) (charge caps x)⟩

def rule := raiseRule SquareTriplingClockEightThirdPriceBank.rule

def rank (base : ℕ→ℕ) (n : ℕ) : ℕ :=
  if n%9216=550 then max (SquareTriplingClockEightThirdPriceBank.rank base n) (charge caps (n,0)*n)
  else SquareTriplingClockEightThirdPriceBank.rank base n

theorem off (base : ℕ→ℕ) {n : ℕ} (h : n%9216≠550) :
    rank base n=SquareTriplingClockEightThirdPriceBank.rank base n := ite_eq_right h

theorem extends_rank (base : ℕ→ℕ) (n : ℕ) :
    SquareTriplingClockEightThirdPriceBank.rank base n≤rank base n := by
  unfold rank
  split
  · exact le_max_left ..
  · exact le_rfl

theorem upper (base : ℕ→ℕ) (n : ℕ) :
    rank base n ≤ max (SquareTriplingClockEightThirdPriceBank.rank base n) (5*n) := by
  unfold rank
  split
  · exact max_le_max le_rfl (Nat.mul_le_mul_right n (charge_le caps _))
  · exact le_max_left ..

theorem budget (base : ℕ→ℕ) {n : ℕ} (h : n%9216=550) :
    charge caps (n,0)*n≤rank base n := by
  rw [rank,ite_eq_left h];exact le_max_right ..

theorem prices_raise {prior : Rule} {W : ℕ→ℕ} {base : ℕ→ℕ}
    (oracle : Prices prior W) (old : ∀ n,SquareTriplingClockEightThirdPriceBank.rank base n ≤ W n) :
    Prices (raiseRule prior) (rank base) := by
  intro x k ok
  have px:= (old (value x k)).trans (oracle x k ok)
  change rank base (value x k) ≤ (if avoids x 9216 550=true then _ else _)*_
  by_cases h : avoids x 9216 550=true
  · rw [ite_eq_left h,off base (avoids_sound h k)];exact px
  rw [ite_eq_right h]
  have before := px.trans (Nat.mul_le_mul_right (value x k) (le_max_left (prior.fee x) (charge caps x)))
  unfold rank
  split
  · exact max_le before (Nat.mul_le_mul_right _ ((charge_at caps x k).trans (le_max_right ..)))
  · exact before

theorem prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) : Prices rule (rank base) :=
  prices_raise (SquareTriplingClockEightThirdPriceBank.prices hb) (fun _ => le_rfl)

theorem bounds {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n ≤ rank base n ∧ rank base n ≤ 2^20*n := by
  obtain ⟨lo,hi⟩:=SquareTriplingClockEightThirdPriceBank.bounds hb n
  refine ⟨lo.trans (extends_rank base n),?_⟩
  unfold rank
  split
  · exact max_le hi (Nat.mul_le_mul_right n ((charge_le caps (n,0)).trans (by decide)))
  · exact hi
end CollatzConjecture.SquareTriplingClockEightOnePriceBank

namespace CollatzConjecture.SquareTriplingClockSevenFourthPriceBank
open TriplingAffineRoute TriplingAffinePriceBank
open SquareTriplingClockEightThirdPriceBank (Cap)
open SquareTriplingClockNineZeroPriceBank (contains)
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
  min 4 (SquareTriplingClockEightOnePriceBank.charge cs x)

theorem charge_le (cs : List Cap) (x : Form) : charge cs x ≤ 4 := min_le_left ..

theorem charge_at (cs : List Cap) (x : Form) (k : ℕ) : charge cs (value x k,0) ≤ charge cs x :=
  min_le_min le_rfl (SquareTriplingClockEightOnePriceBank.charge_at cs x k)

theorem attained (cs : List Cap) (x : Form) :
    charge cs x=4 ∨ ∃ c∈cs, contains c.gate x=true ∧ charge cs x=c.fee := by
  unfold charge
  rcases SquareTriplingClockEightOnePriceBank.attained cs x with h|⟨c,mem,hit,h⟩
  · exact Or.inl (by rw [h];decide)
  · by_cases four : 4≤c.fee
    · exact Or.inl (by rw [h,min_eq_left four])
    · exact Or.inr ⟨c,mem,hit,by rw [h,min_eq_right (by omega)]⟩

def raiseRule (prior : Rule) : Rule := ⟨prior.permit,fun x =>
  if avoids x 9216 3268 then prior.fee x else max (prior.fee x) (charge caps x)⟩

def rule := raiseRule SquareTriplingClockEightOnePriceBank.rule

def rank (base : ℕ→ℕ) (n : ℕ) : ℕ :=
  if n%9216=3268 then max (SquareTriplingClockEightOnePriceBank.rank base n) (charge caps (n,0)*n)
  else SquareTriplingClockEightOnePriceBank.rank base n

theorem off (base : ℕ→ℕ) {n : ℕ} (h : n%9216≠3268) :
    rank base n=SquareTriplingClockEightOnePriceBank.rank base n := ite_eq_right h

theorem extends_rank (base : ℕ→ℕ) (n : ℕ) :
    SquareTriplingClockEightOnePriceBank.rank base n≤rank base n := by
  unfold rank
  split
  · exact le_max_left ..
  · exact le_rfl

theorem upper (base : ℕ→ℕ) (n : ℕ) :
    rank base n ≤ max (SquareTriplingClockEightOnePriceBank.rank base n) (4*n) := by
  unfold rank
  split
  · exact max_le_max le_rfl (Nat.mul_le_mul_right n (charge_le caps _))
  · exact le_max_left ..

theorem budget (base : ℕ→ℕ) {n : ℕ} (h : n%9216=3268) :
    charge caps (n,0)*n≤rank base n := by
  rw [rank,ite_eq_left h];exact le_max_right ..

theorem prices_raise {prior : Rule} {W : ℕ→ℕ} {base : ℕ→ℕ}
    (oracle : Prices prior W) (old : ∀ n,SquareTriplingClockEightOnePriceBank.rank base n ≤ W n) :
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
  prices_raise (SquareTriplingClockEightOnePriceBank.prices hb) (fun _ => le_rfl)

theorem bounds {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n ≤ rank base n ∧ rank base n ≤ 2^20*n := by
  obtain ⟨lo,hi⟩:=SquareTriplingClockEightOnePriceBank.bounds hb n
  refine ⟨lo.trans (extends_rank base n),?_⟩
  unfold rank
  split
  · exact max_le hi (Nat.mul_le_mul_right n ((charge_le caps (n,0)).trans (by decide)))
  · exact hi
end CollatzConjecture.SquareTriplingClockSevenFourthPriceBank

namespace CollatzConjecture.SquareTriplingDepthSevenPriceBank
open TriplingAffineRoute TriplingAffinePriceBank
open SquareTriplingClockEightThirdPriceBank (Cap)
open SquareTriplingClockNineZeroPriceBank (contains contains_point)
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

def rule := raiseRule SquareTriplingClockSevenFourthPriceBank.rule

def rank (base : ℕ→ℕ) (n : ℕ) : ℕ :=
  if n%512=384 then max (SquareTriplingClockSevenFourthPriceBank.rank base n) (charge caps (n,0)*n)
  else SquareTriplingClockSevenFourthPriceBank.rank base n

theorem off (base : ℕ→ℕ) {n : ℕ} (h : n%512≠384) :
    rank base n=SquareTriplingClockSevenFourthPriceBank.rank base n := ite_eq_right h

theorem extends_rank (base : ℕ→ℕ) (n : ℕ) :
    SquareTriplingClockSevenFourthPriceBank.rank base n≤rank base n := by
  unfold rank
  split
  · exact le_max_left ..
  · exact le_rfl

theorem upper (base : ℕ→ℕ) (n : ℕ) :
    rank base n ≤ max (SquareTriplingClockSevenFourthPriceBank.rank base n) (152*n) := by
  unfold rank
  split
  · exact max_le_max le_rfl (Nat.mul_le_mul_right n (charge_le caps _))
  · exact le_max_left ..

theorem budget (base : ℕ→ℕ) {n : ℕ} (h : n%512=384) :
    charge caps (n,0)*n≤rank base n := by
  rw [rank,ite_eq_left h];exact le_max_right ..

theorem prices_raise {prior : Rule} {W : ℕ→ℕ} {base : ℕ→ℕ}
    (oracle : Prices prior W) (old : ∀ n,SquareTriplingClockSevenFourthPriceBank.rank base n ≤ W n) :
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
  prices_raise (SquareTriplingClockSevenFourthPriceBank.prices hb) (fun _ => le_rfl)

theorem bounds {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n ≤ rank base n ∧ rank base n ≤ 2^20*n := by
  obtain ⟨lo,hi⟩:=SquareTriplingClockSevenFourthPriceBank.bounds hb n
  refine ⟨lo.trans (extends_rank base n),?_⟩
  unfold rank
  split
  · exact max_le hi (Nat.mul_le_mul_right n ((charge_le caps (n,0)).trans (by decide)))
  · exact hi
end CollatzConjecture.SquareTriplingDepthSevenPriceBank

namespace CollatzConjecture.SquareTriplingDepthSevenIntervalBank
open SquareTriplingDepthSevenPriceBank (rule)
open TriplingAffineRoute TriplingDescentWords TriplingAffinePriceBank
open private word replacement from Collatz.Community.Ledger.TriplingClockElevenPriceBank
open private part0 from Collatz.Community.Ledger.TriplingInitialInterval38
private def currentTree (a s : ℕ) (w : List ℕ) : Tree :=
  if a=34495 ∧ s=41472 then word "ODDIIDDGOOHOHOHOOHODDIRHOOOHHIDIIDDIDDDDIDIRHOHOHHHHI"
  else replacement a s w
private def repairedTree (a s : ℕ) (w : List ℕ) : Tree :=
  if a=146671 ∧ s=331776 then (.two (.two (word "OOOOHODDIIIIDGOHHOHHIDDGOOHHOOHHHHHHIDDIDIIDIIDGOHHHOOOOOHODDIIIIRHHHH") (.two (word "OOOOHOOOOOOHHIDIIIIDGOHHIDIIDIDIIDIIDGOHHHGHOOHOOOOHHHHHHODDDDDDIIDIIIIIRHHHH") (word "OOOOHOOOOOOHHIDIIIIDGOHHIDIIDIDIIDIIDGOHHHOOOOOOHHOOHOOHHIDDDDDIIDIIIIIRHHHH"))) (word "OOOOHODDIIIIDGOHHOHHHHOOOOHHIDIII")) else
  if a=146715 ∧ s=165888 then (.two (.two (.two (.two (word "ODGOHOHOOOOHHHHOHHIDIDIDIDIIDIR") (word "OOHOOOOOOHOHHODDDDIDRDIDDDIDDIDROOHHHOHOHOHHOHH")) (word "ODGIDGOHHHOHOOHOHOHHHHIIDIDIDIIDIR")) (.two (word "ODGOHOHOOOOHHHHHHI") (word "ODGOHOHOOOOHHHHHODDIIDDDIDDDIIDIDIRHOHOOOHHOHOOOHODDIIDDDDIDIIRHHOOHOOHOHHOR"))) (.two (.two (.three (word "OOHOODDDGOOOHHIDIIIDDIDDIDIIIRHHHOHOOHOHHH") (word "OOHOOODDDGOOOHHIDIIIIDDDIIRHHOHOODDDDIDIDROOHODDIRHOOHHHHH") (word "OOHOOODDDGOOOHHIDIIIIDDDIIRHHOHOODDDDIDIDROOHODDIRHOOHHHHH")) (.two (word "ODGOHOHOOOOHHHOHODDIDDIDROOHHIDDDIDDDIIDIDIRHOHOOOHHOHOOOHHHOODDDDIDDDIIIRHHHII") (word "ODGOHOHGHOOHHHOHOHODDIDDIDIIIRHHH"))) (.two (.three (word "OOHOOODDDGOOOHHIDIIIIDDDIIRHHOHOODDDDIDIDROOHODDIRHOOHHHHH") (word "OOHOOODDDGOOOHHIDIIIIDDDIIRHHOHOODDDDIDIDROOHODDIRHOOHHHHH") (word "OOHOODDDGOOOHHIDIIIDDIDDIDIIIRHHHOHOOHOHHH")) (word "ODGOHOHGHOOHHHOHHODDDDIDIIIRHHH")))) else
  if a=183535 ∧ s=995328 then (word "ODDIIDDGOOHOHOHOOOOOOHODDIIIIIRHHHHH") else
  if a=736495 ∧ s=995328 then (.two (.two (.three (word "DDDIDIIDDDGOOOHHHHORHOHOOHHOHH") (word "OOOOHODDIIIIDGOHHOHHHGOHHIDIIDIDIIDIIDGOHHIDIIGHOHOHOOHOOHHOHHIDDDIDIIDIIIIDIRHOHH") (word "OOOOHODDIIIIDGOHHOHHHGOHHIDIIDIDIIDIIDGOHHIDIIGHOHOHOOHOOHHOHHIDDDIDIIDIIIIDIRHOHH")) (.two (word "OOOOHOOOOOOHHIDIIIIDGOHHIDIIDIDIIDIIDGOHHHOOOOOOHHOOHOOHHIDDDDDIIDIIIIIRHHHH") (word "OOOOHOOOOOOHHIDIIIIDGOHHIDIIDIDIIDIIDGOHHHGHOOHOOOOHHHHHHODDDDDDIIDIIIIIRHHHH"))) (word "OOOOHODDIIIIDGOHHOHHHHOOOOHHIDIII")) else
  if a=1510639 ∧ s=2985984 then (word "ODDIIDDGOOHOHOHOOOOOOHODDIIIIIRHHHHH") else
  currentTree a s w
private def check (a s F : ℕ) (w : List ℕ) : Bool :=
  accepts (checkDescent rule) F (repairedTree a s w) a s
private abbrev ok' (t : Tree) (a s : ℕ) := accepts check 38 t a s = true
private theorem b2 {x y : Tree} {a s : ℕ} (l : ok' x a (2*s)) (r : ok' y (a+s) (2*s)) :
    ok' (.two x y) a s := Bool.and_eq_true_iff.mpr ⟨l,r⟩
private theorem b3 {x y z : Tree} {a s : ℕ} (l : ok' x a (3*s))
    (m : ok' y (a+s) (3*s)) (r : ok' z (a+2*s) (3*s)) :
    ok' (.three x y z) a s := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l,m⟩,r⟩
open private part1 part5 part7 part11 part12 part13 part14 part15 part17 part19 part20 part21 part22 part27 part28 part29 part30 part31 part32 part33 part39 part40 part41 part44 part45 part46 part47 part48 part50 part52 part53 part54 part55 part58 part59 part60 part62 part63 part66 part69 part71 part72 part73 part74 part75 part77 part79 part80 part81 part83 part87 part89 part90 part91 part93 part94 part97 part98 part99 part101 part102 part105 part107 part108 part110 part111 part112 part114 part116 part117 part118 part119 part120 from Collatz.Community.Ledger.TriplingInitialInterval38

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
private theorem p1 : ok' part1 2 2 := by decide +kernel
private theorem p5 : ok' part5 3 16 := by decide +kernel
private theorem p7 : ok' part7 11 48 := by decide +kernel
private theorem p11 : ok' part11 27 864 := by decide +kernel
private theorem p12 : ok' part12 315 864 := by decide +kernel
private theorem p13 : ok' part13 603 864 := by decide +kernel
private theorem p14 : ok' part14 171 288 := by decide +kernel
private theorem p15 : ok' part15 75 144 := by decide +kernel
private theorem p17 : ok' part17 123 432 := by decide +kernel
private theorem p19 : ok' part19 267 864 := by decide +kernel
private theorem p20 : ok' part20 699 864 := by decide +kernel
private theorem p21 : ok' part21 411 432 := by decide +kernel
private theorem p22 : ok' part22 43 48 := by decide +kernel
private theorem p27 : ok' part27 7 432 := by decide +kernel
private theorem p28 : ok' part28 151 432 := by decide +kernel
private theorem p29 : ok' part29 295 432 := by decide +kernel
private theorem p30 : ok' part30 55 144 := by decide +kernel
private theorem p31 : ok' part31 103 144 := by decide +kernel
private theorem p32 : ok' part32 23 48 := by decide +kernel
private theorem p33 : ok' part33 39 48 := by decide +kernel
private theorem p39 : ok' part39 15 2592 := by decide +kernel
private theorem p40 : ok' part40 879 2592 := by decide +kernel
private theorem p41 : ok' part41 1743 2592 := by decide +kernel
private theorem p44 : ok' part44 303 5184 := by decide +kernel
private theorem p45 : ok' part45 2031 5184 := by decide +kernel
private theorem p46 : ok' part46 3759 5184 := by decide +kernel
private theorem p47 : ok' part47 1167 1728 := by decide +kernel
private theorem p48 : ok' part48 591 864 := by decide +kernel
private theorem p50 : ok' part50 159 864 := by decide +kernel
private theorem p52 : ok' part52 447 2592 := by decide +kernel
private theorem p53 : ok' part53 1311 2592 := by decide +kernel
private theorem p54 : ok' part54 2175 2592 := by decide +kernel
private theorem p55 : ok' part55 735 864 := by decide +kernel
private theorem p58 : ok' part58 63 1296 := by decide +kernel
private theorem p59 : ok' part59 495 1296 := by decide +kernel
private theorem p60 : ok' part60 927 1296 := by decide +kernel
private theorem p62 : ok' part62 207 864 := by decide +kernel
private theorem p63 : ok' part63 639 864 := by decide +kernel
private theorem p66 : ok' part66 351 2592 := by decide +kernel
private theorem p69 : ok' part69 1215 10368 := by decide +kernel
private theorem p71 : ok' part71 6399 20736 := by decide +kernel
private theorem p72 : ok' part72 16767 20736 := by decide +kernel
private theorem p73 : ok' part73 3807 5184 := by decide +kernel
private theorem p74 : ok' part74 2079 2592 := by decide +kernel
private theorem p75 : ok' part75 783 864 := by decide +kernel
private theorem p77 : ok' part77 111 288 := by decide +kernel
private theorem p79 : ok' part79 255 864 := by decide +kernel
private theorem p80 : ok' part80 543 864 := by decide +kernel
private theorem p81 : ok' part81 831 864 := by decide +kernel
private theorem p83 : ok' part83 31 144 := by decide +kernel
private theorem p87 : ok' part87 79 2592 := by decide +kernel
private theorem p89 : ok' part89 1375 5184 := by decide +kernel
private theorem p90 : ok' part90 3967 5184 := by decide +kernel
private theorem p91 : ok' part91 511 1296 := by decide +kernel
private theorem p93 : ok' part93 943 2592 := by decide +kernel
private theorem p94 : ok' part94 2239 2592 := by decide +kernel
private theorem p97 : ok' part97 223 2592 := by decide +kernel
private theorem p98 : ok' part98 1519 2592 := by decide +kernel
private theorem p99 : ok' part99 655 1296 := by decide +kernel
private theorem p101 : ok' part101 1087 2592 := by decide +kernel
private theorem p102 : ok' part102 2383 2592 := by decide +kernel
private theorem p105 : ok' part105 367 2592 := by decide +kernel
private theorem p107 : ok' part107 1663 5184 := by decide +kernel
private theorem p108 : ok' part108 4255 5184 := by decide +kernel
private theorem p110 : ok' part110 799 2592 := by decide +kernel
private theorem p111 : ok' part111 2095 2592 := by decide +kernel
private theorem p112 : ok' part112 1231 1296 := by decide +kernel
private theorem p114 : ok' part114 127 432 := by decide +kernel
private theorem p116 : ok' part116 271 864 := by decide +kernel
private theorem p117 : ok' part117 703 864 := by decide +kernel
private theorem p118 : ok' part118 415 432 := by decide +kernel
private theorem p119 : ok' part119 47 48 := by decide +kernel
private theorem p120 : ok' part120 5 4 := by decide +kernel
private theorem checked_cover : ok' part0 2 1 := (b2 p1 (b2 (b2 (b2 p5 (b3 p7 (b3 (b2 (b3 p11 p12 p13) p14) p15 (b3 p17 (b2 p19 p20) p21)) p22)) (b2 (b3 (b3 (b3 p27 p28 p29) p30 p31) p32 p33) (b3 (b3 (b2 (b3 (b3 p39 p40 p41) (b2 (b3 p44 p45 p46) p47) p48) (b3 p50 (b3 p52 p53 p54) p55)) (b3 (b3 p58 p59 p60) (b2 p62 p63) (b2 (b3 p66 (b2 (b2 p69 (b2 p71 p72)) p73) p74) p75)) (b2 p77 (b3 p79 p80 p81))) (b3 p83 (b3 (b3 (b2 p87 (b2 p89 p90)) p91 (b2 p93 p94)) (b3 (b2 p97 p98) p99 (b2 p101 p102)) (b3 (b2 p105 (b2 p107 p108)) (b2 p110 p111) p112)) (b3 p114 (b2 p116 p117) p118)) p119))) p120))

theorem interval_cover : Covers (checkDescent rule) 38 := by
  intro n hn
  obtain ⟨a,s,k,w,start,ok⟩ := covers_tree (check:=check) (C:=38) part0 2 1 (n-2) checked_cover
  obtain ⟨x,t,j,path,hx,pass⟩ := covers_tree (check:=checkDescent rule) (C:=38) (repairedTree a s w) a s k ok
  exact ⟨x,t,j,path,by clear * - hn start hx; omega,pass⟩

theorem initial_interval {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (oracle : Prices rule V) {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos : 0<n) (fee : 38*n<V B) : P n↔P 1 := interval_of_cover hp oracle interval_cover below pos fee

end CollatzConjecture.SquareTriplingDepthSevenIntervalBank

namespace CollatzConjecture.SquareTriplingDepthSevenPriceBank
open TriplingAffineRoute TriplingAffinePriceBank

theorem initial_interval {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (oracle : Prices rule V) {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos:0<n) (fee:38*n<V B) : P n↔P 1 :=
  SquareTriplingDepthSevenIntervalBank.initial_interval hp oracle below pos fee
end CollatzConjecture.SquareTriplingDepthSevenPriceBank

namespace CollatzConjecture
private theorem reachesStep (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

private theorem phase (d u : ℕ) :
    triplingFiniteUpperPhase d u=d+2 ∨ triplingFiniteUpperPhase d u=d+3 := by
  unfold triplingFiniteUpperPhase; split <;> simp

end CollatzConjecture

-- ClockSevenLeft

/-!
# The left cofactor at clock seven

At depth at least three, lower agreement at the original parent rank implies
`ReachesOne u`. The open comparison then reduces to `ReachesOne v`.
The argument works for any compatible base weight.

The congruences `2^d*u ≡ 1 [MOD 9]` and `3^D*u ≡ 129 [MOD 256]` fix
`u` modulo 2304. At depths three and four the trees below partition each
progression into subprogressions. Each leaf gives a path to a positive
`z` with `38*z < 2^d*u`. The R6 checker verifies every comparison
on the path, including its cost. Depth five needs one inverse odd step.
At depth six and above the interval contains `u` itself.

In each word, O and H follow an odd step and a halving, D and I undo a
halving and an odd step, and G and R traverse the comparison in the
forward and reverse directions. No assumption is made on the label of v.
-/

namespace CollatzConjecture.TriplingClockSevenLeft
open TriplingAffinePriceBank (checkExit exit_sound)
open SquareTriplingDepthSevenPriceBank TriplingDescentWords
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def leaf (s : String) : Tree := .leaf (decode s)
private def test (a s F : ℕ) := checkExit rule a s F 38

-- Depth 3, phase 5. All u = 1979 + 2304t.
private def book35 : Tree :=
  let w1 := leaf "IDGOHHIDIIGHOHOOHODDIRHOOHHHHH"
  let w2 := leaf "OOHODDIIIIIDGOHHIDIIGHOHOOOOOOHODDIIIIIRHHHHH"
  let w3 := leaf "IIDGOHHOHHOHOHHH"
  let w4 := leaf "IDGOHHIDIIGHOHOOHOHHOOHHIDIDDIDDDDIIDROOOOHHOOHOOOHHIDIDDDDIIDIIIRHHHOHH"
  let w5 := leaf "OOHOOHHIDDDDDIIDIIGHOHOOOHOOHHOHHHHHHII"
  let w6 := leaf "IDGOHHIDIIGHOHOOHOHHORHOHH"
  let w7 := leaf "R"
  let w8 := leaf "OOHOOHHOOHHIDIDDIDIIDDGOOHOHHORDIDDDIIIGHOOOHOHHHHHHIDDDIIIDGIDDIDIIRHHOOHOHHHH"
  let w9 := leaf "OOHOOHHIDDDDDIIDIDDIIDROOOOHODDIIIRHHH"
  let w10 := leaf "IDDDDIDDIIDROOOOHODDIIIRHHH"
  let w11 := leaf "IIDGOHHIDIIGHOHGHOOOHOHHHHIDDIDIDDDIIIRHHHII"
  let w12 := leaf "IIDGOHHOHHOHOHHODDDDDDIIIDIDDIRHORH"
  let w13 := leaf "IDGOHHIDIIGHOHOOHOHHORHOR"
  let w14 := leaf "IDGOHHIDIIGHOHOOHOHHORDIDIDDIIDIIDGOHHHOOOHHHOHHHHI"
  let w15 := leaf "ODDDDDDIIDIRHOHHHOHHH"
  let w16 := leaf "DDDDDDIIDIRHOHHHOHH"
  let w17 := leaf "OOHOOHHOOHHIDIDDIDIDDIIDIIDGOHHHGHOOOHOHHHHHHIDDDIIIDGIDDIDIIRHHOOHOHHHH"
  let w18 := leaf "OOHOOHHOOHHIDIDDIDIIDDGOOHOHHORHHOHH"
  let w19 := leaf "OOHOOHHOOHHH"
  let w20 := leaf "OOHOOHHOOHODDIIIDGOHHIDIIDIDROOHODDIRHOOOHOHHI"
  let w21 := leaf "OOHOOHHOOOHODDIIIIDGOHHIDIIDIDROOHODDIRHODDDGOOOHHHHOROOHODDIRHODDDDIDIIIIRH"
  let w22 := leaf "OOHOOHHOOOHHIDIR"
  let w23 := leaf "OOHOOHHOHHI"
  (.three (.three (.three (.two w1 (.two (.two w6 w8) (.two w13 w4))) (.three (.two (.two (.two w13 w4) (.two w6
    w8)) w1) (.three (.two w1 (.two (.two w17 w6) w14)) (.two (.two
    (leaf "IDGOHHIDIIGHOHOOHOHHOOHHIDIIDDDIIDDDIDIDDIIRHHOHHHH")
    (leaf "IDGOHHIDIIGHOHOOHOHHORDIDIIDDGOOHOHHORHHODDIIDDDIIDDDIDIDDIIRHHOHHHH")) w1) (.three w9 w9 (.three w9
    (.three w10 (.three w10 w10 (leaf "IDGOHHIDIIDDDIIDDIIIRHHH")) w10) w9))) (.two (.two (.two w17 w6) w14)
    w1)) (.two w1 (.two w14 (.two w6 (.two w18 w19))))) (.two (.two (.two w20 w8) (.two (.three (.three w4
    (.three w4 (.three (leaf "IDGOHHIDIIGHOHOOHOHHORHOODDDDDDIIDRDIDIDDDIIDIRHOHHHOHOOHOHH") w15 w15) w15) w4)
    w4 w4) (.two (.two (leaf "OOHOOHHOOOHODDIIIIDGOHHIDIIDIDROOHODDIRHOOOHOHGIDDIDIDDIRHORH") w21) w22))) (.two
    w23 (.three w1 w1 (.two (leaf "OOHOOHHOHODDIIDGOHHIDIIDIDRDIDDDIIGHOHHOHHHHHHI") (.three w1 w1
    (leaf "OOHOOHHOHOODDDDIDIDDDIIDIDIIRHHOOHHHOODDDDIDIDROOHOHHORH")))))) (.three (.two w1 (.two (.two w13 w4)
    (.two w8 w6))) (.three w7 w7 (.three w7 (leaf "IDDIDIIDDGOOHOHHORHHHOHH") w7)) w7)) (.two (.two (.two (.two
    w22 (.two (.two (leaf "OOHOOHHOOOHODDIIIIDGOHHIDIIDIDROOHODDIRHOOOHOHOOOHHIDDDDDIDIIIIRH")
    (leaf "OOHOOHHOOOHODDIIIIDGOHHIDIIDIDROOHODDIRHOOOHOHOOOHODDIIRH")) w21)) (.two (.two
    (leaf "OOHOOHHOOOOHODDIIIIIDGOHHIDIIDIDROOHODDIRHOOOHOHOHH") (leaf "OOHOOHHOOOOHHIDIIR")) (.two (.two
    (leaf "OOHOOHHOOOOOHODDIIIIIIDGOHHIDIIDIDROOHODDIRHOOOHOHOHGIDDIDIIIIRH") (leaf "OOHOOHHOOOOOHHIDIIIR"))
    (.two (.three (.three w5 w5 (leaf "IIDDGOOHOOOOHHHHHOHHHHI")) w5 (.three w5 w5 (.three (leaf "IIDIIII") w5
    w5))) (.two (leaf "OOHOOHHOOOOOOHODDIIIIIIIDGOHHIDIIDIDROOHODDIRHOOOHOHOHOHH")
    (leaf "OOHOOHHOOOOOOHHIDIIIIR")))))) (.two (.two w19 w18) w20)) (.two w23 (.two (.two (.two
    (leaf "OOHOOHHOHOOHHI") (.two (leaf "OOHOOHHIDDGOOHOHHHHIDGOHHIDIIGIDDDDIIIIIRHHHHH")
    (leaf "OOHOOHHOHOOHODDIDDDDDDIIIRHHHOOHOOHODDIIDGOHHIDIIGHOHOHHOHHIDDDIIIDIIIIRH"))) (.two (.two
    (leaf "OOHOOHHOHOOOHODDIIDDDDDDIIIRHHHOOHOOHOHHI") (leaf "OOHOOHHOHODDIIDGOHHIDIIDIDROOHODDIRHOOOHOOHOHHH"))
    (.two (leaf "OOHOOHHOHODDIIDGOHHIDIIDIDROOHODDIRHOOOHOOHODDIIDGOHHHHOHODDIIDDIIDROOOOHODDIIIRHHH")
    (leaf "OOHOOHHOHODDIIDGOHHIDIIGHOHOHHOOHHIDIDDIIIDIIDGOHHHOOHHHHHHII")))) (.two (leaf "OOHOOHHOHOHH")
    (leaf "OOHOOHHOHOHODDDDDDDDIIIRHHHOOHOOHHH"))))) (.three (.three (.three w2 (.three w2 w2 (.three
    (leaf "OOHODDIIIIDDDDDDIRHOOHHOOOOOOHODDIIIIIIIDGOHHOHOOHHOHHIDDDIDIIDIDDIIIRHHHI") w2 w2)) w2) (.three w2
    (leaf "IIIDIII") w2) (.three (leaf "OOHODDIIIIR") w2 (leaf "IIIGHOOHOHHHH"))) (.three (.three (.two w11 w3)
    (leaf "IR") (.two w11 w3)) (.three (.two w3 w11) (.two w11 w3) (.three (.two w3 w12) (.three (.three (.two
    w12 w3) w16 w16) w16 (.two w12 w3)) (.two w3 w12))) (.two (.two
    (leaf "IIDGOHHOHHIDDGOOHOHHORDIDDDIIIGHOOOHOHHHHIDDIDIDDDIIIRHHHII") (.two
    (leaf "IIDGOHHOHHOHOHGOHHIDIDDIDDDDIIDROOOOHHOOHOOOHHIDIDDDDIIDIIIRHHHOHH") (leaf "IIDGOHHOHHOHOHHOR")))
    w3)) (leaf "IIII")))

private theorem ok35 : accepts test 8 book35 1979 2304 = true := by decide +kernel

-- Depth 3, phase 6. All u = 233 + 2304t.
private def book36 : Tree :=
  let w1 := leaf "IDGOHHHOOHODDIRHOOHHIDII"
  let w2 := leaf "OHODDIIIDGOHHOOHHOHHOHHIDDDDDIRHOOHHIDII"
  let w3 := leaf "OHODDIIIDGOHHOOHHOHHOHOHHHH"
  let w4 := leaf "IR"
  let w5 := leaf "OHODDIIRH"
  let w6 := leaf "IIDIIII"
  let w7 := leaf "OHODDIIIDGOHHOOHHOHHOHOHHODDDDDDIIIDIIDROOOOOOHODDIIIIIRHHH"
  let w8 := leaf "OHODDIIIIDGOHHOHHHHOOHHIDII"
  let w9 := leaf "OHODDIIIIIGHOOHOHOOHODDIRHOOHHIDII"
  let w10 := leaf "OHOOOOHODDIIIIDGOHHOHHHOHHODDDDDDIIIIIRHHH"
  let w11 := leaf "OHOOOOHOOHHIDDGOOHHIDIIIDIDIDDIIIIRHHH"
  let w12 := leaf "OHOOOOHODDIIIIDGOHHOHHHHHHII"
  let w13 := leaf "ODDDDDDIIDIRHOHHHOHHH"
  let w14 := leaf "OHOOOOHOHHODDDDIDRDIDIDROOHOHOOOHODDIIRHH"
  let w15 := leaf "OHOOOOHOHOHGIDDDDIIIIIRHHH"
  let w16 := leaf "OHOOOOHOHGHOHHHHIDDIDIR"
  let w17 := leaf "OHODDIIIDGOHHOOHHOHHOHOHHODDDDDDIIIDIIDIDDIDIRHOHOHOHHHH"
  let w18 := leaf "OHODDIIIIDDIDGOHOOOHHHHORHOOHHIDII"
  let w19 := leaf "IDDDGOOOHHHHHOHOOOOOHHIDIIIDDIDIDROOHOHHHHH"
  let w20 := leaf "IDDDGOOOHHHHHOHOOOHHIDIDDIDIDROOHODDIRHOOHHOHH"
  let w21 := leaf "IDDDGOOOHHHHHOHOOOHODDIIRDDDIRHOOHHIDII"
  let w22 := leaf "IDDDGOOOHHHHHOHOOHHIDDDIDIDROOHODDIRHOOHHH"
  let w23 := leaf "IDDDGOOOHHHHHOHOOHODDIRDDDIRHOOHHH"
  let w24 := leaf "IDDDGOOOHHHHHOHOOHODDIRHOR"
  (.three (.two (.two (.two (.two w14 (.two (leaf "OHOOOOHOHHOHHI") w14)) (.two
    (leaf "OHOOOOHOHHHODDIDDIIDIDIDROOHOHOOOHODDIIRHH") (leaf "OHOOOOHOHHHH"))) (.two (.two
    (leaf "OHOOOOHOHOHODDIDDIDRDIDIDROOHOHOOOHHHODDDDDDIDIRHOHOHHHOH") (.two w15 (.two (leaf "OHOOOOHOHOHHHH")
    w15))) (.two w10 (.two (.two (.two (.two (leaf "OHOOOOHOHGHOHHOHHIDIDIDIR")
    (leaf "OHOOOOHOHGHOHHOHODDIIIDDDDDIIIIIRHHH")) (leaf "OHOOOOHOHOOHHHH")) (.two
    (leaf "OHOOOOHOHGHOHHHODDIIDDDDDIIIIIRHHH") (.two (.two
    (leaf "OHOOOOHOHOOHHOOHODDIIIDGOHHIDIIDIDIRHOHOOOHODDIIDDDDIDIRHOHOHHHH") w16) w16)))
    (leaf "OHOOOOHODDIIIIDGOHHOHHHOHHHHI"))))) (.two (.three w2 (.three w2 w2 w5) (.three w2 w2 (.three w2 w2
    w6))) (.two (.two (.two (.two (.two (leaf "OHOOOOHOOHHHOHH")
    (leaf "OHOOOOHOOHHHOHODDIDDIDIIDROOOOOHODDIIIIRHH")) (.two (.three (.three
    (leaf "OHOOOOHOOHHHOOODDDDDDIIDIDIDIIIIIDDIRHOOOHOHOOOHODDIIRHHOHHH")
    (leaf "IIGHOOOOHHIDIIDGOHHHOOHHHGOHHIDIIDDDIIIIDIRHOHH") w5)
    (leaf "OHODDIIIDGOHHOOHHOHHOHOHOHHODDDDDDIIIIDIDIDDDIIRHHOHOOHODDIRHOOHOOHOHH") (.three
    (leaf "OHOOOOHOOHHIDDGOOHHIDIIIDIDIIDIIIIIGHOOHOHHHHOHHIDII") w11 (.three w11 w6 w11)))
    (leaf "OHOOOOHOOHHHGIDDDDIIIDIIDROOOOOOHODDIIIIIRHHH"))) (.two
    (leaf "OHOOOOHOOHHHHODDDDIDIIDROOOOOHODDIIIIRHH") (leaf "OHOOOOHOOHHHHH"))) (.two (.three (.three w5 w7
    (leaf "IIGHOOOOHHIDIIDGOHHHOOHHHHOHHI")) w7 (.three w7 w17 (.three w6 w7 w17))) (.two (.two
    (leaf "OHOOOOHOOHHOHHH") (.two (.two (.two (.two (leaf "OHOOOOHOOHHOHHOOOHODDIIIDDDDIDIDDIRHORHH")
    (leaf "OHOOOOHOOHHOHHOOOHHIDII")) (.two (.two (.two (leaf "OHOOOOHOOHHOHHOOOOOHODDIIIIIDDDDIDIDDIRHORHH")
    (leaf "OHOOOOHOOHHOHHOOOOOHHIDIIII")) (.two
    (leaf "OHOOOOHOOHHOHHIDDDIDIIDDGOOHOHHORHOHOOHOOHODDIDDDDIDIIRDDDIIIDIIDROOOOOOHODDIIIIIRHHH")
    (leaf "OHOOOOHOOHHOHHIDDDIDIIDDGOOHOHHORHOHOOHOOHHIDDDDDIIDDDDDIIDIIIRHHHOHHOOHH"))) (.two
    (leaf "OHOOOOHOOHHOHHOOOOHHIDIII") (leaf "OHOOOOHOOHHOHHOOOOHODDIIIIDDDDIDIDDIRHORHH")))) (.two
    (leaf "OHOOOOHOOHHOHHOOHHI") (leaf "OHOOOOHOOHHOHHOOHODDIIDDDDIDIDDIRHORHH"))) (.two
    (leaf "OHOOOOHOOHHOHHOHH") (leaf "OHOOOOHOOHHOHHOHODDIDDDDIDIDDIRHORHH")))) (.three (.three w3 w3 w5)
    (.three (.three w3 w6 w3) w3 w3) w3)))) w12))) (.three (.three (.three w8 (leaf "IIIDIII") w8) (.three
    (leaf "OHODDIIIR") w8 (leaf "IIIGHOOHHOHHI")) w8) (.three (.three (.three w9 w9 w18) w9 (.three w9
    (leaf "OHODDIIIIIDDDIDGOHOOHHOHHHOHHHHII") w18)) (.two (.two (.two w12 (.two
    (leaf "IIDGOHHOOOHHIDIIDGOHHHOOHHHGOHHIDIIGIDDIDIIDIIIRHHHII") (.two w19
    (leaf "IIDGOHHOOOHHIDIIDGOHHHOOHHHHOHHI")))) (.two w20 w21)) (.two w22 (.two w23 (.two w24 w10)))) (.three
    w4 (.three w4 w4 (.three w4 (leaf "IIDDIDIIDDGOOHOHHORHHHII") w4)) (.two (.two w22 (.two w23 (.two w10
    w24))) (.two (.two w12 (.two (.two (leaf "IIDGOHHIDIIGHOHOOHOHOOHHHHOHHI") w19)
    (leaf "IIDGOHHIDIIGHOHOOHOHOOHHHGOHHIDIIGIDDIDIIDIIIRHHHII"))) (.two w21 w20))))) (leaf "IIII")) (.three
    (.three w1 (.three w1 w1 (.three w1 w13 (.three w13 w1 w13))) w1) (.three w1 (leaf "R") w1) w1))

private theorem ok36 : accepts test 8 book36 233 2304 = true := by decide +kernel

-- Depth 4, phase 6. All u = 2281 + 2304t.
private def book46 : Tree :=
  let w1 := leaf "OHOOOOHODDIIIR"
  (.two w1 (.two w1 (.two w1 (.two w1 (.two w1 (.two (leaf "OHOOOOHOOOHHHH")
    (leaf "OHOOOOHOOOHHHODDIDDIDIDROOHOHHHOH")))))))

private theorem ok46 : accepts test 16 book46 2281 2304 = true := by decide +kernel

private theorem ok47 : accepts test 16 (leaf "OOHHH") 931 2304 = true := by decide +kernel

private theorem ok5 : accepts test 32 (leaf "I") 2 3 = true := by decide +kernel

/-- The budget stays at the original parent for the whole path. -/
private theorem fund {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {F u : ℕ} (below : TriplingAgreementBelowWith (rank base) P (F * u))
    {book : Tree} {a s : ℕ} (pass : accepts test F book a s = true) (res : u % s = a) :
    P u ↔ P 1 := by
  obtain ⟨x, y, k, w, eq, ok⟩ := covers_tree book a s (u / s) pass
  have e : x + y * k = u := eq.symm.trans (by rw [← res, Nat.mod_add_div])
  have room := (extendedTriplingWeight_ge (F * u)).trans ((hb.1 _).trans (bounds hb _).1)
  have pay : F * (x + y * k) ≤ rank base (F * u) := by rw [e]; exact room
  obtain ⟨z, pos, cost, path⟩ := exit_sound hp (prices hb) ok k pay below
  rw [e] at path cost
  exact path.trans (initial_interval hp (prices hb) below pos (cost.trans_le room))

/-- The left arm at clock seven for all compatible base weights and depths at least three. -/
theorem all_left {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (depth : 3 ≤ d) (phase : D = d + 2 ∨ D = d + 3)
    (adm : (2^d * u) % 9 = 1) (odd : v % 2 = 1) (shape : 3^D * u = 1 + 128 * v)
    (below : TriplingAgreementBelowWith (rank base) P (2^d * u)) : P u ↔ P 1 := by
  by_cases deep : 6 ≤ d
  · have hu : 0 < u := by
      by_contra h
      rw [show u = 0 by omega, Nat.mul_zero] at adm
      omega
    have le : 64 * u ≤ 2^d * u :=
      Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) deep)
    have room := (extendedTriplingWeight_ge (2^d * u)).trans ((hb.1 _).trans (bounds hb _).1)
    exact initial_interval hp (prices hb) below hu (by omega)
  rcases (show d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl | rfl | rfl
  · rcases phase with rfl | rfl
    · exact fund hp hb below ok35 (by omega)
    · exact fund hp hb below ok36 (by omega)
  · rcases phase with rfl | rfl
    · exact fund hp hb below ok46 (by omega)
    · exact fund hp hb below ok47 (by omega)
  · exact fund hp hb below ok5 (by omega)

end CollatzConjecture.TriplingClockSevenLeft

namespace CollatzConjecture.LowClocks
open private extendedTriplingWeight_compatible from Collatz.Ledger.TriplingRevisedRank

/-- At clock seven and depth at least three, the lower cofactor reaches one
under the same agreement hypothesis as `RemainingLowClocks`. -/
theorem clockSeven_left {b d u v : ℕ} (adm : b % 9 = 1) (depth : 3 ≤ d)
    (param : TriplingFiniteUpperParameters b d u 7 v)
    (below : TriplingAgreementBelowWith
      (SquareTriplingDepthSevenPriceBank.rank extendedTriplingWeight) ReachesOne b) :
    ReachesOne u := by
  rw [param.base] at adm below
  have left := TriplingClockSevenLeft.all_left reachesStep
    extendedTriplingWeight_compatible depth (phase d u)
    adm (Nat.odd_iff.mp param.odd_v) param.upper below
  exact left.mpr ⟨0, rfl⟩

/-- The remaining clock-seven comparison at these depths is exactly the
right cofactor goal, at the original parent rank. -/
theorem clockSeven_comparison_iff_right {b d u v : ℕ} (adm : b % 9 = 1) (depth : 3 ≤ d)
    (param : TriplingFiniteUpperParameters b d u 7 v)
    (below : TriplingAgreementBelowWith
      (SquareTriplingDepthSevenPriceBank.rank extendedTriplingWeight) ReachesOne b) :
    (ReachesOne u ↔ ReachesOne v) ↔ ReachesOne v := by
  have left := clockSeven_left adm depth param below
  exact ⟨fun h => h.mp left, fun right => ⟨fun _ => right, fun _ => left⟩⟩


end CollatzConjecture.LowClocks


-- ClockSevenPair

/-!
# Clock seven, depth four and phase six

Two simultaneous lower comparisons give periodically repeating paths
of lengths 3 and 11. After synchronization the labels agree and both
rank margins are retained. The final theorem gives two sufficient exit
conditions for the right arm, one for each path.
-/
namespace CollatzConjecture.TriplingClockSevenPair
open SquareTriplingDepthSevenPriceBank
open private extendedTriplingWeight_compatible from Collatz.Ledger.TriplingRevisedRank

abbrev R6 := rank extendedTriplingWeight
private theorem lower_R6 (n : ℕ) : n ≤ R6 n :=
  (extendedTriplingWeight_ge n).trans (bounds extendedTriplingWeight_compatible n).1

def T (n : ℕ) := if n % 2 = 0 then n / 2 else (3*n+1)/2

private theorem toShortcut {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (T n)) (n : ℕ) :
    P n ↔ P (shortcutStep n) := by
  simpa only [T, shortcutStep, Nat.even_iff] using hp n

def b (t : Nat) := 36496+36864*t
def u (t : Nat) := 2281+2304*t
def v (t : Nat) := 12991+13122*t
def q (t : Nat) := 23095+23328*t
def c (t : Nat) := 34642+34992*t

theorem profile (t : Nat) :
    b t = 16*u t ∧ 729*u t = 128*v t+1 ∧ b t % 9 = 1 ∧
    u t % 2 = 1 ∧ v t % 2 = 1 ∧ 9*q t+1 = 16*v t ∧ 3*c t+2 = 8*v t ∧
    T (q t) = c t + 1 := by
  unfold T b u v q c
  split <;> omega

set_option maxHeartbeats 4000000
theorem budgets (t : Nat) :
    R6 (q t) = q t ∧ R6 (c t) = c t ∧
    13401+13536*t ≤ R6 (b t) - R6 (q t) ∧
    1854+1872*t ≤ R6 (b t) - R6 (c t) := by
  have pq := prices extendedTriplingWeight_compatible (23095,23328) t (by decide +kernel)
  have pc := prices extendedTriplingWeight_compatible (34642,34992) t (by decide +kernel)
  rw [show rule.fee (23095,23328) = 1 by decide +kernel, Nat.one_mul] at pq
  rw [show rule.fee (34642,34992) = 1 by decide +kernel, Nat.one_mul] at pc
  change R6 (23095+23328*t) ≤ 23095+23328*t at pq
  change R6 (34642+34992*t) ≤ 34642+34992*t at pc
  have eq := Nat.le_antisymm pq (lower_R6 _)
  have ec := Nat.le_antisymm pc (lower_R6 _)
  refine ⟨eq, ec, ?_⟩
  have hb := lower_R6 (b t)
  unfold b at hb
  unfold b q c
  omega

private theorem edge {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {x y : Nat} (h : T x = y) : P x ↔ P y := by
  rw [← h]
  exact step x

theorem both (P : Nat → Prop) (step : ∀ n, P n ↔ P (T n)) (t : Nat)
    (below : TriplingAgreementBelowWith R6 P (b t)) :
    (P (v t) ↔ P (c t+1)) ∧ (P (v t) ↔ P (c t)) ∧
    (P (c t+1) ↔ P (27*v t-1)) ∧ (P (c t) ↔ P (27*v t-7)) := by
  obtain ⟨_,_,hq,hc⟩ := budgets t
  have Q := below (q t) (by unfold q; omega) (by unfold q; omega) (by omega)
  have C := below (c t) (by unfold c; omega) (by unfold c; omega) (by omega)
  have adj : P (q t) ↔ P (c t+1) := edge step (profile t).2.2.2.2.2.2.2
  unfold c q at adj
  unfold q at Q
  unfold c at C
  unfold c v
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ ↔ P (19487+19683*t) := edge step (by unfold T; split <;> omega)
      _ ↔ P (38974+39366*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ P (77948+78732*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ P (51965+52488*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ _ := (edge step (by unfold T; split <;> omega)).symm
  · symm
    calc
      _ ↔ P (17321+17496*t) := edge step (by unfold T; split <;> omega)
      _ ↔ P (25982+26244*t) := edge step (by unfold T; split <;> omega)
      _ ↔ _ := edge step (by unfold T; split <;> omega)
  · refine (adj.symm.trans Q).trans ?_
    calc
      _ ↔ P (103927+104976*t) := edge step (by unfold T; split <;> omega)
      _ ↔ P (155891+157464*t) := edge step (by unfold T; split <;> omega)
      _ ↔ P (233837+236196*t) := edge step (by unfold T; split <;> omega)
      _ ↔ _ := edge step (by unfold T; split <;> omega)
  · refine C.trans ?_
    calc
      _ ↔ P (467666+472392*t) := edge step (by unfold T; split <;> omega)
      _ ↔ P (233833+236196*t) := edge step (by unfold T; split <;> omega)
      _ ↔ _ := edge step (by unfold T; split <;> omega)

private theorem repeatBlock {P : Nat → Prop} {A B d : Nat} (ha : 0<A) (hb : 0<B)
    (block : ∀ x : Nat, 0<x → (P (A*x-d) ↔ P (B*x-d)))
    (m x : Nat) (hx : 0<x) : P (A^m*x-d) ↔ P (B^m*x-d) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (A^m) A,
        Nat.mul_assoc A, Nat.mul_assoc (B^m)]
    refine (block _ (Nat.mul_pos (Nat.pow_pos ha) hx)).trans ?_
    rw [← Nat.mul_assoc B, Nat.mul_comm B (A^m), Nat.mul_assoc]
    exact ih _ (Nat.mul_pos hb hx)

private theorem cycleQ {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    (x : Nat) (hx : 0<x) : P (8*x-5) ↔ P (9*x-5) := by
  calc
    _ ↔ P (12*x-7) := edge step (by unfold T; split <;> omega)
    _ ↔ P (18*x-10) := edge step (by unfold T; split <;> omega)
    _ ↔ P (9*x-5) := edge step (by unfold T; split <;> omega)

private theorem cycleC {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    (x : Nat) (hx : 0<x) : P (2048*x-17) ↔ P (2187*x-17) := by
  calc
    _ ↔ P (3072*x-25) := edge step (by unfold T; split <;> omega)
    _ ↔ P (4608*x-37) := edge step (by unfold T; split <;> omega)
    _ ↔ P (6912*x-55) := edge step (by unfold T; split <;> omega)
    _ ↔ P (10368*x-82) := edge step (by unfold T; split <;> omega)
    _ ↔ P (5184*x-41) := edge step (by unfold T; split <;> omega)
    _ ↔ P (7776*x-61) := edge step (by unfold T; split <;> omega)
    _ ↔ P (11664*x-91) := edge step (by unfold T; split <;> omega)
    _ ↔ P (17496*x-136) := edge step (by unfold T; split <;> omega)
    _ ↔ P (8748*x-68) := edge step (by unfold T; split <;> omega)
    _ ↔ P (4374*x-34) := edge step (by unfold T; split <;> omega)
    _ ↔ P (2187*x-17) := edge step (by unfold T; split <;> omega)

private theorem startQ {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    (x : Nat) (hx : 0<x) : P (432*x-28) ↔ P (81*x-5) := by
  calc
    _ ↔ P (216*x-14) := edge step (by unfold T; split <;> omega)
    _ ↔ P (108*x-7) := edge step (by unfold T; split <;> omega)
    _ ↔ P (162*x-10) := edge step (by unfold T; split <;> omega)
    _ ↔ P (81*x-5) := edge step (by unfold T; split <;> omega)

private theorem startC {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    (x : Nat) (hx : 0<x) : P (54*x-34) ↔ P (27*x-17) := by
  calc
    _ ↔ P (27*x-17) := edge step (by unfold T; split <;> omega)

def Q (n w : Nat) := 3^(22*n+2)*w-5
def C (n w : Nat) := 3^(21*n+3)*w-17

theorem upperQ {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {n w v : Nat} (hn : 0<n) (hw : 0<w) (shape : v+1=2^(33*n+1)*w) :
    P (27*v-1) ↔ P (Q n w) := by
  let m := 11*n-1
  have em : 33*n+1 = 4+3*m := by unfold m; omega
  have fm : 22*n+2 = 2*m+4 := by unfold m; omega
  rw [em, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc] at shape
  change v+1=16*(8^m*w) at shape
  have hx : 0<8^m*w := Nat.mul_pos (Nat.pow_pos (by decide)) hw
  have h := startQ step _ hx
  rw [show 27*v-1=432*(8^m*w)-28 by omega]
  refine h.trans ?_
  unfold Q
  rw [fm, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc, ← Nat.mul_assoc 81,
    Nat.mul_comm 81 (8^m), Nat.mul_assoc]
  exact repeatBlock (by decide : 0<8) (by decide : 0<9) (cycleQ step) m (81*w) (by omega)

theorem upperC {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {n w v : Nat} (hw : 0<w) (shape : v+1=2^(33*n+1)*w) :
    P (27*v-7) ↔ P (C n w) := by
  let m := 3*n
  have em : 33*n+1 = 1+11*m := by unfold m; omega
  have fm : 21*n+3 = 7*m+3 := by unfold m; omega
  rw [em, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc] at shape
  change v+1=2*(2048^m*w) at shape
  have hx : 0<2048^m*w := Nat.mul_pos (Nat.pow_pos (by decide)) hw
  have h := startC step _ hx
  rw [show 27*v-7=54*(2048^m*w)-34 by omega]
  refine h.trans ?_
  unfold C
  rw [fm, Nat.pow_add, Nat.pow_mul 3 7 m, Nat.mul_assoc, ← Nat.mul_assoc 27,
    Nat.mul_comm 27 (2048^m), Nat.mul_assoc]
  exact repeatBlock (by decide : 0<2048) (by decide : 0<2187) (cycleC step) m (27*w) (by omega)

theorem link {n w : Nat} (hn : 0<n) (hw : 0<w) : Q n w+5=3^(n-1)*(C n w+17) := by
  have h : 27 ≤ 3^(21*n+3)*w := by
    have le := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤21*n+3)
    exact Nat.le_trans le (by simpa using Nat.mul_le_mul_left (3^(21*n+3)) hw)
  have f : 22*n+2=n-1+(21*n+3) := by omega
  unfold Q C
  rw [Nat.sub_add_cancel (by omega : 17≤3^(21*n+3)*w), f, Nat.pow_add, Nat.mul_assoc]
  have z : 1 ≤ 3^(n-1) := Nat.pow_pos (by decide)
  have h' := Nat.mul_le_mul_right (3^(21*n+3)*w) z
  rw [Nat.one_mul] at h'
  omega

/-- Both labels and both margins survive for every number of synchronized blocks. -/
theorem paired {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {n w t : Nat} (hn : 0<n) (hw : 0<w) (shape : v t+1=2^(33*n+1)*w)
    (below : TriplingAgreementBelowWith R6 P (b t)) :
    (P (v t) ↔ P (Q n w)) ∧ (P (v t) ↔ P (C n w)) ∧
    Q n w+5=3^(n-1)*(C n w+17) ∧
    13401+13536*t ≤ R6 (b t) - R6 (q t) ∧
    1854+1872*t ≤ R6 (b t) - R6 (c t) := by
  obtain ⟨va,vb,ax,bz⟩ := both P step t below
  exact ⟨(va.trans ax).trans (upperQ step hn hw shape),
    (vb.trans bz).trans (upperC step hw shape),link hn hw,(budgets t).2.2⟩

private theorem dyadic {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n)) (k x : Nat) :
    P (2^k*x) ↔ P x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
    have z := step (2*(2^k*x))
    rw [show T (2*(2^k*x))=2^k*x by unfold T; split <;> omega] at z
    exact z.trans ih

/-- If both labels were divisible by eight, a power of three would be five modulo eight. -/
theorem disjoint {n w : Nat} (hn : 0 < n) (hw : 0 < w) :
    ¬ (8 ∣ Q n w ∧ 8 ∣ C n w) := by
  have pow (r : Nat) : 3^r % 8 = 1 ∨ 3^r % 8 = 3 := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      rcases ih with g|g <;> rw [g] <;> decide
  rintro ⟨hq,hc⟩
  have h := congrArg (fun z : Nat => z % 8) (link hn hw)
  change (Q n w+5)%8 = (3^(n-1)*(C n w+17))%8 at h
  rw [Nat.mul_mod, show (C n w+17)%8=1 by omega, Nat.mul_one] at h
  have j := pow (n-1)
  omega

/-- Each sufficient exponent depends only on the block count and the path.
    Any larger exponent can be used without changing the rank hypothesis. -/
theorem scaled {n w t e k : Nat} (shape : v t+1=2^(33*n+1)*w)
    (cost : 38*3^e < 5*2^(k+33*n)) :
    38*(3^e*w) < 2^k*b t := by
  have B : 5*(2^(33*n)*w) ≤ b t := by
    rw [Nat.pow_succ, Nat.mul_comm (2^(33*n)) 2, Nat.mul_assoc] at shape
    unfold b
    unfold v at shape
    omega
  have wp : 0 < w := by
    by_cases h : 0 < w
    · exact h
    rw [show w=0 by omega, Nat.mul_zero] at shape
    omega
  have f := Nat.mul_lt_mul_of_pos_right cost wp
  rw [Nat.pow_add, ← Nat.mul_assoc 5, Nat.mul_comm 5 (2^k), Nat.mul_assoc (2^k),
      Nat.mul_assoc 38, Nat.mul_assoc (2^k), Nat.mul_assoc 5] at f
  exact Nat.lt_of_lt_of_le f (Nat.mul_le_mul_left _ B)

def Landing (n w : Nat) : Prop :=
  (∃ k : Nat, 38*3^(22*n+2) < 5*2^(k+33*n) ∧ 2^k ∣ Q n w) ∨
  (∃ k : Nat, 38*3^(21*n+3) < 5*2^(k+33*n) ∧ 2^k ∣ C n w)

private theorem feeBound {d e a : Nat} (n : Nat)
    (bound : 3^d ≤ 2^(a+33)) (cost : 38*3^e < 5*2^8) :
    38*3^(d*n+e) < 5*2^(a*n+8+33*n) := by
  have B := Nat.pow_le_pow_left bound n
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.add_mul] at B
  rw [Nat.pow_add 3, Nat.mul_comm (3^(d*n)), ← Nat.mul_assoc,
      show a*n+8+33*n=8+(a*n+33*n) by omega, Nat.pow_add 2, ← Nat.mul_assoc 5]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right cost (Nat.pow_pos (by decide)))
    (Nat.mul_le_mul_left _ B)

/-- A convenient uniform choice, with smaller exponents allowed by Landing. -/
theorem easyLanding {n w : Nat}
    (h : 2^(2*n+8) ∣ Q n w ∨ 2^(n+8) ∣ C n w) : Landing n w := by
  rcases h with qh|ch
  · exact Or.inl ⟨2*n+8, feeBound (a:=2) n (by decide) (by decide), qh⟩
  · have f := feeBound (d:=21) (e:=3) (a:=1) n (by decide) (by decide)
    rw [Nat.one_mul] at f
    exact Or.inr ⟨n+8, f, ch⟩

private theorem exitOne {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {t X k : Nat} (small : ∀ y : ℕ, 0 < y → 38*y < R6 (b t) → (P y ↔ P 1))
    (pos : 0<X) (div : 2^k ∣ X) (cost : 38*X < 2^k*b t) : P X ↔ P 1 := by
  obtain ⟨y,rfl⟩ := div
  rw [Nat.mul_left_comm 38] at cost
  have low := Nat.lt_of_mul_lt_mul_left cost
  have hy : 0<y := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at pos; omega)
  exact (dyadic step k y).trans (small y hy (Nat.lt_of_lt_of_le low (lower_R6 _)))

theorem dyadicExit {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {n w t : Nat} (hn : 0<n) (hw : 0<w) (shape : v t+1=2^(33*n+1)*w)
    (below : TriplingAgreementBelowWith R6 P (b t)) (small : ∀ y : ℕ, 0 < y → 38*y < R6 (b t) → (P y ↔ P 1))
    (landing : Landing n w) :
    (P (u t) ↔ P 1) ∧ (P (v t) ↔ P 1) ∧
    (P (Q n w) ↔ P 1) ∧ (P (C n w) ↔ P 1) := by
  obtain ⟨vq,vc,_⟩ := paired step hn hw shape below
  have right : P (v t) ↔ P 1 := by
    rcases landing with ⟨k,cost,div⟩|⟨k,cost,div⟩
    · have h := scaled shape cost
      have lo : 9 ≤ 3^(22*n+2)*w := by
        have le := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤22*n+2)
        exact Nat.le_trans le (by simpa using Nat.mul_le_mul_left (3^(22*n+2)) hw)
      exact vq.trans (exitOne step small (by unfold Q; omega) div (by unfold Q; omega))
    · have h := scaled shape cost
      have lo : 27 ≤ 3^(21*n+3)*w := by
        have le := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤21*n+3)
        exact Nat.le_trans le (by simpa using Nat.mul_le_mul_left (3^(21*n+3)) hw)
      exact vc.trans (exitOne step small (by unfold C; omega) div (by unfold C; omega))
  have left : P (u t) ↔ P 1 := by
    have H := profile t
    rw [H.1] at below
    exact TriplingClockSevenLeft.all_left (toShortcut step) extendedTriplingWeight_compatible
      (d := 4) (D := 6) (v := v t) (by decide) (Or.inl rfl)
      (by unfold u; omega) H.2.2.2.2.1 (by rw [show (3:ℕ)^6 = 729 by decide, Nat.add_comm 1]; exact H.2.1) below
  exact ⟨left, right, vq.symm.trans right, vc.symm.trans right⟩

/-- Either divisibility condition closes both arms at the original parent. -/
theorem close {n w t : ℕ} (hn : 0 < n) (hw : 0 < w)
    (shape : v t + 1 = 2^(33*n + 1) * w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (landing : Landing n w) :
    ReachesOne (u t) ∧ ReachesOne (v t) ∧ ReachesOne (Q n w) ∧ ReachesOne (C n w) := by
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
  obtain ⟨l,r,a,z⟩ := dyadicExit step hn hw shape below (fun _ pos h =>
    initial_interval reachesStep (prices extendedTriplingWeight_compatible) below pos h) landing
  have one : ReachesOne 1 := ⟨0,rfl⟩
  exact ⟨l.mpr one,r.mpr one,a.mpr one,z.mpr one⟩

private theorem pow36 (j w : Nat) :
    (3^(2*j+2)*w) % 36 = (9*w) % 36 ∧
    (3^(2*j+3)*w) % 36 = (27*w) % 36 := by
  have h : 3^(2*j+2) % 36 = 9 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2*(j+1)+2=2*j+2+2 by omega, Nat.pow_add, Nat.mul_mod, ih]
  have k : 3^(2*j+3) % 36 = 27 := by
    rw [Nat.pow_succ, Nat.mul_mod, h]
  constructor
  · rw [Nat.mul_mod, h, Nat.mul_mod 9 w 36]
  · rw [Nat.mul_mod, k, Nat.mul_mod 27 w 36]

/-- The synchronized gap has exactly one factor of 3. It is divisible by 12
    except when n is even and w is odd. -/
theorem gap {n w : Nat} (hn : 0 < n) (hw : 0 < w) :
    (Q n w - C n w) % 36 = if n % 2 = 0 ∧ w % 2 = 1 then 30 else 12 := by
  have lo : 27 ≤ 3^(21*n+3)*w := by
    have le := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤21*n+3)
    exact Nat.le_trans le (by simpa using Nat.mul_le_mul_left (3^(21*n+3)) hw)
  have hi : 3^(21*n+3)*w ≤ 3^(22*n+2)*w :=
    Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<3) (by omega))
  have a := (pow36 (11*n) w).1
  rw [show 2*(11*n)+2=22*n+2 by omega] at a
  unfold Q C
  by_cases e : n%2 = 0
  · have z := (pow36 (21*n/2) w).2
    rw [show 2*(21*n/2)+3=21*n+3 by omega] at z
    split <;> omega
  · have z := (pow36 ((21*n+1)/2) w).1
    rw [show 2*((21*n+1)/2)+2=21*n+3 by omega] at z
    split <;> omega

theorem twelve {n w : Nat} (hn : 0 < n) (hw : 0 < w) :
    3 ∣ Q n w - C n w ∧ ¬ 9 ∣ Q n w - C n w ∧
    (12 ∣ Q n w - C n w ↔ n%2 = 1 ∨ w%2 = 0) := by
  have h := gap hn hw
  split at h <;> omega


end CollatzConjecture.TriplingClockSevenPair


-- ClockSevenBridge

/-!
# An exit from the smaller rank margin at clock seven

At profile (4,6), write v+1 = 2^(11m+1) w with m at least 12.
The lower comparison c gives the offset 17 after m blocks of length 11.
One residue modulo eight transfers that orbit to offset 7, with blocks
of length three going back into the factor-38 interval. The result
returns the original arms, both exchanged labels and both rank margins.
The other path has a separate return using thirteen fixed bits.
-/
namespace CollatzConjecture.TriplingClockSevenPair
open SquareTriplingDepthSevenPriceBank
open private extendedTriplingWeight_compatible from Collatz.Ledger.TriplingRevisedRank

theorem upper11 {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {m w v : Nat} (hw : 0<w) (shape : v+1=2^(11*m+1)*w) :
    P (27*v-7) ↔ P (3^(7*m+3)*w-17) := by
  have em : 11*m+1 = 1+11*m := by omega
  rw [em, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc] at shape
  change v+1=2*(2048^m*w) at shape
  have hx : 0<2048^m*w := Nat.mul_pos (Nat.pow_pos (by decide)) hw
  have h := startC step _ hx
  rw [show 27*v-7=54*(2048^m*w)-34 by omega]
  refine h.trans ?_
  rw [Nat.pow_add, Nat.pow_mul 3 7 m, Nat.mul_assoc, ← Nat.mul_assoc 27,
    Nat.mul_comm 27 (2048^m), Nat.mul_assoc]
  exact repeatBlock (by decide : 0<2048) (by decide : 0<2187) (cycleC step) m (27*w) (by omega)

private theorem cycle7 {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    (x : Nat) (hx : 0<x) : P (8*x-7) ↔ P (9*x-7) := by
  calc
    _ ↔ P (12*x-10) := edge step (by unfold T; split <;> omega)
    _ ↔ P (6*x-5) := edge step (by unfold T; split <;> omega)
    _ ↔ P (9*x-7) := edge step (by unfold T; split <;> omega)

/-- A bridge from the 11-step cycle to the 3-step cycle. -/
theorem meet7 {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {z : Nat} (high : 7 ≤ z) (r : z%8 = 3) : P (3*z-17) ↔ P (z-7) := by
  let k := z/8
  calc
    _ ↔ P (12*k-4) := edge step (by unfold T; unfold k; split <;> omega)
    _ ↔ P (6*k-2) := edge step (by unfold T; split <;> omega)
    _ ↔ P (3*k-1) := edge step (by unfold T; split <;> omega)
    _ ↔ P (2*k-1) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (4*k-2) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (z-7) := (edge step (by unfold T; unfold k; split <;> omega)).symm

private theorem shrink7 {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {w m : Nat} (hw : 0 < w) (hm : 12 ≤ m) :
    ∃ x, 0<x ∧ 38*x < 5*(2^(11*m)*w) ∧ (P (3^(7*m+2)*w-7) ↔ P x) := by
  let s := (7*m+2)/2
  let r := (7*m+2)%2
  have f : 7*m+2 = 2*s+r := by unfold s r; omega
  have z : r=0 ∨ r=1 := by unfold r; omega
  have a : 3*s+2*r+3 ≤ 11*m := by unfold s r; omega
  have j : 3^r ≤ 2^(2*r) := by rcases z with h|h <;> rw [h] <;> decide
  have bound : 8*(8^s*(3^r*w)) ≤ 2^(11*m)*w := by
    have H := Nat.pow_le_pow_right (by decide : 0<2) a
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul 2 3 s] at H
    have D := Nat.le_trans (Nat.mul_le_mul_right (2^3) (Nat.mul_le_mul_left ((2^3)^s) j)) H
    rw [Nat.mul_comm _ (2^3)] at D
    rw [← Nat.mul_assoc (8^s), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right w D
  have y : 0 < 3^r*w := Nat.mul_pos (Nat.pow_pos (by decide)) hw
  have big : 8 ≤ 8^s*(3^r*w) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<8) (show 1≤ s by unfold s; omega))
      (by simpa using Nat.mul_le_mul_left (8^s) y)
  refine ⟨8^s*(3^r*w)-7, by omega, by omega, ?_⟩
  rw [f,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
  exact (repeatBlock (by decide : 0<8) (by decide : 0<9) (cycle7 step) s _ y).symm

/-- The residue condition costs three bits, independently of the block count. -/
theorem bridge {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {w m v : Nat} (hw : 0<w) (hm : 12≤ m) (shape : v+1=2^(11*m+1)*w)
    (r : (3^(7*m+3)*w)%8=1) :
    ∃ x, 0<x ∧ 38*x < 5*(2^(11*m)*w) ∧ (P (27*v-7) ↔ P x) := by
  have big : 9 ≤ 3^(7*m+2)*w :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) (show 2≤ 7*m+2 by omega))
      (by simpa using Nat.mul_le_mul_left (3^(7*m+2)) hw)
  have link := upper11 step hw shape
  rw [show 7*m+3=7*m+2+1 by omega, Nat.pow_succ, Nat.mul_comm _ 3, Nat.mul_assoc] at link r
  obtain ⟨x,hx,cost,endp⟩ := shrink7 step hw hm
  exact ⟨x,hx,cost,link.trans ((meet7 (z:=3^(7*m+2)*w) step (by omega) (by omega)).trans endp)⟩

/-- A same-cycle return obtained by changing the number of odd steps by six. -/
theorem meet10 {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {z : Nat} (r : 8192 ∣ 729*z-5) (hz : 0<z) : P (729*z-5) ↔ P (z-10) := by
  let k := z/8192
  have E : z = 4877+8192*k := by unfold k; omega
  have A : 729*z-5=2^13*(434+729*k) := by omega
  rw [A]
  refine (dyadic step 13 _).trans (Iff.symm ?_)
  rw [E, show 4877+8192*k-10=4867+8192*k by omega]
  calc
    _ ↔ P (7301+12288*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (10952+18432*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (5476+9216*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (2738+4608*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (1369+2304*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (2054+3456*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (1027+1728*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (1541+2592*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (2312+3888*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (1156+1944*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (578+972*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (289+486*k) := edge step (by unfold T; split <;> omega)
    _ ↔ P (434+729*k) := edge step (by unfold T; split <;> omega)

private theorem cycle10 {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    (y : Nat) (hy : 0 < y) : P (8*y-10) ↔ P (9*y-10) := by
  by_cases h : y = 1
  · rw [h]
  calc
    _ ↔ P (4*y-5) := edge step (by unfold T; split <;> omega)
    _ ↔ P (6*y-7) := edge step (by unfold T; split <;> omega)
    _ ↔ _ := edge step (by unfold T; split <;> omega)

theorem rescue {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {n w : Nat} (hn : 0<n) (hw : 0<w) (r : 8192 ∣ Q n w) :
    ∃ x, 0<x ∧ 38*x < 5*(2^(33*n)*w) ∧ (P (Q n w) ↔ P x) := by
  let s := 11*n-2
  have key : 3^(22*n+2)*w=729*(9^s*w) := by
    rw [show 22*n+2=6+2*s by unfold s; omega, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc]
  have low : 9 ≤ 9^s*w :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<9) (show 1 ≤ s by unfold s; omega))
      (by simpa using Nat.mul_le_mul_left (9^s) hw)
  have size : 64*(8^s*w) = 2^(33*n)*w := by
    rw [show 33*n=6+3*s by unfold s; omega, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc]
  have low' : 64 ≤ 8^s*w :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<8) (show 2 ≤ s by unfold s; omega))
      (by simpa using Nat.mul_le_mul_left (8^s) hw)
  have h := repeatBlock (by decide : 0<8) (by decide : 0<9) (cycle10 step) s w hw
  refine ⟨8^s*w-10, by omega, by omega, ?_⟩
  unfold Q at r ⊢
  rw [key] at r ⊢
  exact (meet10 step r (by omega)).trans h.symm

/-- Close both original arms and both exchanged targets at the same R6 parent. -/
theorem smallerMargin {m w t : ℕ} (hm : 12≤ m) (hw : 0<w)
    (shape : v t+1=2^(11*m+1)*w) (r : (3^(7*m+3)*w)%8=1)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    ReachesOne (u t) ∧ ReachesOne (v t) ∧
    ReachesOne (27*v t-1) ∧ ReachesOne (27*v t-7) ∧
    13401+13536*t ≤ R6 (b t) - R6 (q t) ∧
    1854+1872*t ≤ R6 (b t) - R6 (c t) := by
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
  obtain ⟨x,pos,cost,path⟩ := bridge step hw hm shape r
  have B : 5*(2^(11*m)*w) ≤ b t := by
    rw [Nat.pow_succ, Nat.mul_comm (2^(11*m)) 2, Nat.mul_assoc] at shape
    unfold b
    unfold v at shape
    omega
  have room := Nat.lt_of_lt_of_le cost (Nat.le_trans B (lower_R6 _))
  have small := initial_interval reachesStep (prices extendedTriplingWeight_compatible) below pos room
  have one : ReachesOne 1 := ⟨0,rfl⟩
  have win := path.mpr (small.mpr one)
  obtain ⟨va,vb,ax,bz⟩ := both ReachesOne step t below
  have right := vb.mpr (bz.mpr win)
  have left : ReachesOne (u t) := by
    have H := profile t
    rw [H.1] at below
    exact (TriplingClockSevenLeft.all_left (toShortcut step) extendedTriplingWeight_compatible
      (d := 4) (D := 6) (v := v t) (by decide) (Or.inl rfl)
      (by unfold u; omega) H.2.2.2.2.1
      (by rw [show (3:ℕ)^6 = 729 by decide, Nat.add_comm 1]; exact H.2.1) below).mpr one
  exact ⟨left,right,ax.mp (va.mp right),win,(budgets t).2.2⟩

/-- For synchronized blocks either transfer suffices. The two budgets
    and both synchronized points are returned at the original parent. -/
theorem eitherTransfer {n w t : ℕ} (hn : 0 < n) (hw : 0 < w)
    (shape : v t + 1 = 2^(33*n + 1)*w)
    (test : (4 ≤ n ∧ (3^(21*n+3)*w)%8=1) ∨ 8192 ∣ Q n w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    ReachesOne (u t) ∧ ReachesOne (v t) ∧
    ReachesOne (Q n w) ∧ ReachesOne (C n w) ∧
    13401+13536*t ≤ R6 (b t) - R6 (q t) ∧
    1854+1872*t ≤ R6 (b t) - R6 (c t) := by
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
  obtain ⟨pq,pc,_,fund⟩ := paired step hn hw shape below
  have one : ReachesOne 1 := ⟨0,rfl⟩
  have right : ReachesOne (v t) := by
    rcases test with ⟨large,ok⟩|div
    · have h : v t+1=2^(11*(3*n)+1)*w := by rw [show 11*(3*n)=33*n by omega]; exact shape
      rw [show 21*n=7*(3*n) by omega] at ok
      exact (smallerMargin (m:=3*n) (by omega) hw h ok below).2.1
    · obtain ⟨x,pos,cost,path⟩ := rescue step hn hw div
      have B : 5*(2^(33*n)*w) ≤ b t := by
        rw [Nat.pow_succ, Nat.mul_comm (2^(33*n)) 2, Nat.mul_assoc] at shape
        unfold b
        unfold v at shape
        omega
      have room := Nat.lt_of_lt_of_le cost (Nat.le_trans B (lower_R6 _))
      have small := initial_interval reachesStep (prices extendedTriplingWeight_compatible) below pos room
      exact pq.mpr (path.mpr (small.mpr one))
  refine ⟨?_,right,pq.mp right,pc.mp right,fund⟩
  have H := profile t
  rw [H.1] at below
  exact (TriplingClockSevenLeft.all_left (toShortcut step) extendedTriplingWeight_compatible
    (d := 4) (D := 6) (v := v t) (by decide) (Or.inl rfl)
    (by unfold u; omega) H.2.2.2.2.1
    (by rw [show (3:ℕ)^6 = 729 by decide, Nat.add_comm 1]; exact H.2.1) below).mpr one

end CollatzConjecture.TriplingClockSevenPair


-- ClockSevenCenter

/-!
# Three bits per exit and a return through the original trajectory

At (4,6), three tests leave only (Q,C,V) = (2,4,4) mod 8 for even n,
and settle all odd n in the synchronized slices n ≥ 4.
Two deep binary prefixes also force the original
trajectory into a single congruence class. A 205-step affine meeting
there saves five initial odd steps and enters the R6 interval.
-/
namespace CollatzConjecture.TriplingClockSevenPair
open SquareTriplingDepthSevenPriceBank
open private extendedTriplingWeight_compatible from Collatz.Ledger.TriplingRevisedRank

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

private abbrev M : ℕ := 2^205
private abbrev r : ℕ := 7346614954240216540059037028260600786287171145769018154851885
private abbrev rho : ℕ := 30853210449772613290405672172950321968426297480629622437786419

/-- Only two numerical trajectories are used. The slopes include all odd steps. -/
private theorem twoSeeds :
    shortcutStep^[205] (243*r-1) = shortcutStep^[205] (r-1) ∧
    shortcutSlope 205 (243*r-1)*243 = shortcutSlope 205 (r-1) := by
  decide +kernel

theorem affineMeeting {z : ℕ} (res : z%M=r) :
    shortcutStep^[205] (243*z-1) = shortcutStep^[205] (z-1) := by
  let k := z/M
  have E : z=r+2^205*k := by
    change z=r+M*(z/M)
    rw [← res, Nat.mod_add_div]
  have A : 243*z-1 = 243*r-1 + 2^205*(243*k) := by unfold r at *; omega
  have B : z-1=r-1+2^205*k := by unfold r at *; omega
  rw [A, B, shortcutIterate_add_pow, shortcutIterate_add_pow,
      twoSeeds.1, ← Nat.mul_assoc (shortcutSlope 205 (243*r-1)), twoSeeds.2]

private theorem labelIter (x : ℕ) (k : ℕ) :
    ReachesOne x ↔ ReachesOne (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (reachesStep x).trans (ih _)

private theorem oddBlock {P : ℕ → Prop} (step : ∀ x, P x ↔ P (T x))
    (l w : ℕ) (hw : 0 < w) : P (2^l*w-1) ↔ P (3^l*w-1) := by
  refine repeatBlock (by decide : 0<2) (by decide : 0<3) ?_ l w hw
  intro x hx
  exact edge step (by unfold T; split <;> omega)


private theorem forcedPower {a y : ℕ} (u : M ∣ a*y+3) (v : y%M=15) : a%M=rho := by
  let i : ℕ := 23996941460934254781426633912294694864331564707156373007167215
  have H := Nat.mod_eq_zero_of_dvd u
  rw [Nat.add_mod, Nat.mul_mod, v, show 3%M=3 by decide +kernel] at H
  generalize ha : (a % M * 15) % M = b at H
  have B : b<M := ha ▸ Nat.mod_lt _ (by decide : 0<M)
  have E : (a*15)%M=M-3 := by
    rw [Nat.mul_mod, show 15%M=15 by decide +kernel, ha]
    have big : 3<M := by decide
    by_cases small : b+3 < M
    · rw [Nat.mod_eq_of_lt small] at H
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : M ≤ b+3),
        Nat.mod_eq_of_lt (by omega : b+3-M < M)] at H
      omega
  have A : (a*15*i)%M=rho := by
    rw [Nat.mul_mod, E]
    decide +kernel
  rw [Nat.mul_assoc, Nat.mul_mod a, show (15*i)%M=1 by decide +kernel,
      Nat.mul_one, Nat.mod_mod] at A
  exact A

/-- Recover the residue of the original path using both simultaneous prefixes. -/
theorem centerResidue {n w : ℕ} (hn : 0<n) (hw : 0<w)
    (fq : M ∣ Q n w+8) (fc : M ∣ C n w+2) :
    (3^(33*n-4)*w)%M=r := by
  have cy : C n w+17=3^(21*n+3)*w := by
    have L : 27 ≤ 3^(21*n+3)*w :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) (show 3 ≤ 21*n+3 by omega))
        (by simpa using Nat.mul_le_mul_left (3^(21*n+3)) hw)
    unfold C
    omega
  have B : (C n w+17)%M=15 := by
    have h := Nat.mod_eq_zero_of_dvd fc
    rw [show C n w+17=C n w+2+15 by omega, Nat.add_mod, h]
    decide +kernel
  have A : (3^(n-1))%M=rho := by
    refine forcedPower (y:=C n w+17) ?_ B
    rw [← link hn hw, Nat.add_assoc]
    exact fq
  have idn : 3^(33*n-4)*w= (243*(3^(n-1))^12)*(C n w+17) := by
    rw [cy, ← Nat.pow_mul, show 33*n-4=5+(n-1)*12+(21*n+3) by omega,
      Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  rw [idn,Nat.mul_mod, B, Nat.mul_mod 243, Nat.pow_mod (3^(n-1)), A]
  decide +kernel

/-- The original orbit needs only the recovered residue to return below R6. -/
theorem centerReturn {n w t : ℕ} (hn : 0<n) (hw : 0<w)
    (shape : v t+1=2^(33*n+1)*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (res : (3^(33*n-4)*w)%M=r) : ReachesOne (v t) := by
  let l := 33*n-4
  have E : 33*n+1=5+l := by unfold l; omega
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
  have ample : 2 ≤ 2^l*w :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ l by unfold l; omega))
      (by simpa using Nat.mul_le_mul_left (2^l) hw)
  have pay : 38*(2^l*w-1) < b t := by
    rw [E, Nat.pow_add, Nat.mul_assoc] at shape
    unfold b
    unfold v at shape
    omega
  have ok := initial_interval reachesStep (prices extendedTriplingWeight_compatible)
    below (by omega : 0<2^l*w-1) (Nat.lt_of_lt_of_le pay (lower_R6 _))
  have small := (oddBlock step l w hw).mp (ok.mpr ⟨0,rfl⟩)
  have mid := (labelIter _ 205).mp small
  rw [← affineMeeting res] at mid
  have hi := (labelIter _ 205).mpr mid
  have path := oddBlock step (33*n+1) w hw
  rw [← shape, Nat.add_sub_cancel, E, Nat.pow_add, Nat.mul_assoc] at path
  exact path.mpr hi

/-- The two simultaneous center conditions suffice for every larger depth too. -/
theorem jointCenter {n w t : ℕ} (hn : 0<n) (hw : 0<w)
    (shape : v t+1=2^(33*n+1)*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (fq : 2^205 ∣ Q n w+8) (fc : 2^205 ∣ C n w+2) :
    ReachesOne (u t) ∧ ReachesOne (v t) ∧
    ReachesOne (Q n w) ∧ ReachesOne (C n w) ∧
    13401+13536*t ≤ R6 (b t) - R6 (q t) ∧
    1854+1872*t ≤ R6 (b t) - R6 (c t) := by
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
  obtain ⟨pq,pc,_,fund⟩ := paired step hn hw shape below
  have right := centerReturn hn hw shape below (centerResidue hn hw fq fc)
  refine ⟨?_,right,pq.mp right,pc.mp right,fund⟩
  have H := profile t
  rw [H.1] at below
  exact (TriplingClockSevenLeft.all_left (toShortcut step) extendedTriplingWeight_compatible
    (d := 4) (D := 6) (v := v t) (by decide) (Or.inl rfl)
    (by unfold u; omega) H.2.2.2.2.1
    (by rw [show (3:ℕ)^6 = 729 by decide, Nat.add_comm 1]; exact H.2.1) below).mpr ⟨0,rfl⟩


private theorem binarySlice {W t : ℕ} (hW : 8388608 ∣ W) (eq : W=6496+6561*t) :
    ∃ k, t=3711648+8388608*k := by
  obtain ⟨z,hz⟩ := hW
  have H : t+4676960+8388608*(2770*t+2742) = 8388608*(3541601*z) := by omega
  clear eq hz
  generalize 2770*t+2742 = a at H
  generalize 3541601*z = d at H
  exact ⟨d-a-1, by omega⟩

private theorem binarySmall {W t : ℕ} (hW : 16384 ∣ W) (eq : W=6496+6561*t) :
    ∃ k, t=8864+16384*k := by
  obtain ⟨z,hz⟩ := hW
  have H : t+7520+16384*(1064*t+1053) = 16384*(2657*z) := by omega
  clear eq hz
  generalize 1064*t+1053 = a at H
  generalize 2657*z = d at H
  exact ⟨d-a-1, by omega⟩

open TriplingAffinePriceBank (checkExit exit_sound)
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks

private theorem gateWord : checkExit rule 24352129019 55037657088 5 38
    (decode "IDDGOOHOOHOHOOHHHOHGOHHHHHOHHHHI") = true := by decide +kernel

/-- Two further comparisons below the original rank fund W-5. -/
theorem fundFive {t W : ℕ} (hW : 8388608 ∣ W) (eq : W = 6496+6561*t)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    ReachesOne (W-5) := by
  obtain ⟨k,tk⟩ := binarySlice hW eq
  clear hW
  have E : W-5 = 24352129019+55037657088*k := by
    omega
  have room : 5*(W-5) ≤ R6 (b t) := by
    refine Nat.le_trans ?_ (lower_R6 _)
    unfold b
    omega
  rw [E] at room
  obtain ⟨z, pos, cost, path⟩ :=
    exit_sound reachesStep (prices extendedTriplingWeight_compatible) gateWord k room below
  rw [E]
  exact (path.trans (initial_interval reachesStep (prices extendedTriplingWeight_compatible)
    below pos (cost.trans_le room))).mpr ⟨0,rfl⟩

private theorem shortWord : checkExit rule 43292673820 97844723712 3 38
    (decode "HHOOOHOHOHOHOHOHOH") = true := by decide +kernel

/-- The gate A=(q+1)/2 returns 27W-7 through 9A-1. -/
theorem fundSeven {t W : ℕ} (hW : 8388608 ∣ W) (eq : W = 6496+6561*t)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    ReachesOne (27*W-7) := by
  let A := 11548+11664*t
  obtain ⟨k,tk⟩ := binarySlice hW eq
  clear hW
  have E : A=43292673820+97844723712*k := by
    unfold A
    omega
  have room : 3*A ≤ R6 (b t) := by
    refine Nat.le_trans ?_ (lower_R6 _)
    unfold b A
    omega
  have fee := prices extendedTriplingWeight_compatible
    (43292673820,97844723712) k (by decide +kernel)
  rw [show rule.fee (43292673820,97844723712) = 1 by decide +kernel, Nat.one_mul] at fee
  change R6 (43292673820+97844723712*k) ≤ 43292673820+97844723712*k at fee
  rw [← E] at fee
  have rankA : R6 A < R6 (b t) := by
    have H : A < 3*A := by unfold A; omega
    exact fee.trans_lt (H.trans_le room)
  have agree := below A (by unfold A; omega) (by unfold A; omega) rankA
  rw [E] at room
  obtain ⟨z,pos,cost,path⟩ := exit_sound reachesStep (prices extendedTriplingWeight_compatible)
    shortWord k room below
  have paid : ReachesOne A := by
    rw [E]
    exact (path.trans (initial_interval reachesStep (prices extendedTriplingWeight_compatible)
      below pos (cost.trans_le room))).mpr ⟨0,rfl⟩
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
  have p : ReachesOne (27*W-7) ↔ ReachesOne (9*A-1) := by
    clear E tk
    calc
      _ ↔ ReachesOne (18*W-5) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ ReachesOne (36*W-10) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ ReachesOne (24*W-7) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ _ := (edge step (by unfold T A; split <;> omega)).symm
  exact p.mpr (agree.mp paid)

private theorem wordNine : checkExit rule 183824434 339738624 1 23
    (decode "HOHOOHHOOHOHOHOHOHOHOH") = true := by decide +kernel

/-- At every long odd run, 9W-1 is paid by a further comparison. -/
theorem fundNine {t W : ℕ} (hW : 16384 ∣ W) (eq : W = 6496+6561*t)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    ReachesOne (9*W-1) := by
  let A := 20530+20736*t
  obtain ⟨k,tk⟩ := binarySmall hW eq
  clear hW
  have E : A=183824434+339738624*k := by
    unfold A
    omega
  have room : A < R6 (b t) := by
    refine Nat.lt_of_lt_of_le ?_ (lower_R6 _)
    unfold b A
    omega
  have fee := prices extendedTriplingWeight_compatible (20530,20736) t (by decide +kernel)
  rw [show rule.fee (20530,20736) = 1 by decide +kernel, Nat.one_mul] at fee
  change R6 A ≤ A at fee
  have agree := below A (by unfold A; omega) (by unfold A; omega) (fee.trans_lt room)
  have pay : 1*(183824434+339738624*k) ≤ R6 (b t) := by
    rw [← E, Nat.one_mul]
    exact room.le
  obtain ⟨z,pos,cost,path⟩ := exit_sound reachesStep (prices extendedTriplingWeight_compatible)
    wordNine k pay below
  rw [← E, Nat.one_mul] at cost
  rw [← E] at path
  have cheap : 38*z < R6 (b t) := by
    refine Nat.lt_of_lt_of_le ?_ (lower_R6 _)
    unfold A at cost
    unfold b
    omega
  have paid := (path.trans (initial_interval reachesStep (prices extendedTriplingWeight_compatible)
    below pos cheap)).mpr ⟨0,rfl⟩
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
  have p : ReachesOne (9*W-1) ↔ ReachesOne (9*A-1) := by
    rw [eq]
    clear eq E tk
    calc
      _ ↔ ReachesOne (38975+39366*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ ReachesOne (77950+78732*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ ReachesOne (155900+157464*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ ReachesOne (103933+104976*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ ReachesOne (207866+209952*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ ReachesOne (138577+139968*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ ReachesOne (277154+279936*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ _ := (edge step (by unfold T A; split <;> omega)).symm
  exact p.mpr (agree.mp paid)

private theorem fiveSteps {z : ℕ} (dv : 32 ∣ 9*z-5) (hz : 1≤z) :
    shortcutStep^[5] (9*z-5) = shortcutStep^[5] (z-5) := by
  let k := z/32
  have E : z=29+32*k := by unfold k; omega
  rw [show 9*z-5=256+2^5*(9*k) by omega, show z-5=24+2^5*k by omega,
    shortcutIterate_add_pow, shortcutIterate_add_pow, ← Nat.mul_assoc (shortcutSlope 5 256)]
  rfl

private theorem nextFive {x : ℕ} (hx : x%32=16) :
    shortcutStep^[5] x = shortcutStep^[5] (x+4) := by
  let k := x/32
  have E : x=16+2^5*k := by unfold k; omega
  rw [show x+4=20+2^5*k by omega, E, shortcutIterate_add_pow, shortcutIterate_add_pow]
  rfl

private theorem fourSteps {x : ℕ} (hx : x%16=8) :
    shortcutStep^[4] x = shortcutStep^[4] (3*x+8) := by
  let k := x/16
  have E : x=8+2^4*k := by unfold k; omega
  rw [show 3*x+8=32+2^4*(3*k) by omega, E, shortcutIterate_add_pow, shortcutIterate_add_pow,
      ← Nat.mul_assoc (shortcutSlope 4 32)]
  rfl

/-- The extra anchor 27W-7 covers 8 modulo 16. The other two cases
    use W-5 and the odd path starting at 2^(22n+2)w-1. -/
theorem threeBits {n w t : ℕ} (hn : 0<n) (hw : 0<w)
    (shape : v t+1=2^(33*n+1)*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (dv : 8 ∣ Q n w) : ReachesOne (Q n w) := by
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
  have e : 2^(33*n)*w = 6496+6561*t := by
    rw [Nat.pow_succ, Nat.mul_comm (2^(33*n)) 2, Nat.mul_assoc] at shape
    unfold v at shape
    omega
  have D : 2^23 ∣ 2^(33*n)*w :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 23 ≤ 33*n by omega)) _
  have key : Q n w=9*(9^(11*n)*w)-5 := by
    unfold Q
    rw [show 22*n+2=2+2*(11*n) by omega, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc]
  have zpos : 1 ≤ 9^(11*n)*w := Nat.mul_pos (Nat.pow_pos (by decide)) hw
  by_cases h : Q n w%16=8
  · have paid := fundSeven D e below
    have link7 := repeatBlock (by decide : 0<8) (by decide : 0<9) (cycle7 step) (11*n)
      (27*w) (by omega)
    rw [show 33*n=3*(11*n) by omega, Nat.pow_mul, ← Nat.mul_assoc, Nat.mul_comm 27,
      Nat.mul_assoc] at paid
    have high := link7.mp paid
    rw [← Nat.mul_assoc, Nat.mul_comm _ 27, Nat.mul_assoc] at high
    apply (labelIter _ 4).mpr
    rw [fourSteps h, show 3*Q n w+8=27*(9^(11*n)*w)-7 by omega]
    exact (labelIter _ 4).mp high
  apply (labelIter _ 5).mpr
  by_cases a : 32 ∣ Q n w
  · have paid := fundFive D e below
    have link5 := repeatBlock (by decide : 0<8) (by decide : 0<9) (cycleQ step) (11*n) w hw
    rw [show 33*n=3*(11*n) by omega, Nat.pow_mul] at paid
    have high := link5.mp paid
    rw [key] at a ⊢
    rw [fiveSteps a zpos]
    exact (labelIter _ 5).mp high
  rw [nextFive (show Q n w%32=16 by omega)]
  have low : 8*(2^(22*n+2)*w) ≤ 2^(33*n)*w := by
    have g := Nat.mul_le_mul_right w
      (Nat.pow_le_pow_right (by decide : 0<2) (show 3+(22*n+2) ≤ 33*n by omega))
    rw [Nat.pow_add, Nat.mul_assoc] at g
    exact g
  have big : 2 ≤ 2^(22*n+2)*w :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ 22*n+2 by omega))
      (by simpa using Nat.mul_le_mul_left (2^(22*n+2)) hw)
  have pay : 38*(2^(22*n+2)*w-1) < b t := by unfold b; omega
  have ok := initial_interval reachesStep (prices extendedTriplingWeight_compatible)
    below (by omega : 0<2^(22*n+2)*w-1) (Nat.lt_of_lt_of_le pay (lower_R6 _))
  have Z := (oddBlock step (22*n+2) w hw).mp (ok.mpr ⟨0,rfl⟩)
  have big' : 9 ≤ 3^(22*n+2)*w :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) (show 2 ≤ 22*n+2 by omega))
      (by simpa using Nat.mul_le_mul_left (3^(22*n+2)) hw)
  rw [show Q n w+4=3^(22*n+2)*w-1 by unfold Q; omega]
  exact (labelIter _ 5).mp Z

/-- Three bits on each side, with the original margins. -/
theorem eitherThree {n w t : ℕ} (hn : 4≤n) (hw : 0<w)
    (shape : v t+1=2^(33*n+1)*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (test : 8 ∣ Q n w ∨ 8 ∣ C n w) :
    ReachesOne (u t) ∧ ReachesOne (v t) ∧
    ReachesOne (Q n w) ∧ ReachesOne (C n w) ∧
    13401+13536*t ≤ R6 (b t) - R6 (q t) ∧
    1854+1872*t ≤ R6 (b t) - R6 (c t) := by
  have pos : 0<n := by omega
  rcases test with h|h
  · have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
      simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
    obtain ⟨pq,pc,_,fund⟩ := paired step pos hw shape below
    have right := pq.mpr (threeBits pos hw shape below h)
    refine ⟨?_,right,pq.mp right,pc.mp right,fund⟩
    have H := profile t
    rw [H.1] at below
    exact (TriplingClockSevenLeft.all_left (toShortcut step) extendedTriplingWeight_compatible
      (d := 4) (D := 6) (v := v t) (by decide) (Or.inl rfl)
      (by unfold u; omega) H.2.2.2.2.1
      (by rw [show (3:ℕ)^6 = 729 by decide, Nat.add_comm 1]; exact H.2.1) below).mpr ⟨0,rfl⟩
  · apply eitherTransfer pos hw shape _ below
    have L : 27 ≤ 3^(21*n+3)*w :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) (show 3 ≤ 21*n+3 by omega))
        (by simpa using Nat.mul_le_mul_left (3^(21*n+3)) hw)
    unfold C at h
    exact Or.inl ⟨hn, by omega⟩

private theorem squarePower (j : ℕ) : 3^(2*j)%8=1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]

private theorem meetOdd {z : ℕ} (h : z%4=3) :
    shortcutStep^[2] (z-1) = shortcutStep^[2] (3*z-1) := by
  let k := z/4
  have E : z=3+4*k := by unfold k; omega
  rw [show z-1=2+2^2*k by omega, show 3*z-1=8+2^2*(3*k) by omega,
      shortcutIterate_add_pow, shortcutIterate_add_pow, ← Nat.mul_assoc (shortcutSlope 2 8)]
  rfl

/-- This extra path is available on every sufficiently long initial odd run. -/
theorem oddReturn {a w t : ℕ} (ha : 14≤a) (hw : 0<w)
    (shape : v t+1=2^(a+1)*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (res : (3^(a+1)*w)%4=3) : ReachesOne (v t) := by
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
  have e : 2^a*w = 6496+6561*t := by
    rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc] at shape
    unfold v at shape
    omega
  have D : 2^14 ∣ 2^a*w := dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) _
  have paid := fundNine D e below
  rw [← Nat.mul_assoc, Nat.mul_comm 9, Nat.mul_assoc] at paid
  have win := (oddBlock step a (9*w) (by omega)).mp paid
  have orig := oddBlock step (a+1) w hw
  rw [← shape, Nat.add_sub_cancel] at orig
  apply orig.mpr
  apply (labelIter _ 2).mpr
  rw [meetOdd res, show 3*(3^(a+1)*w)=3^a*(9*w) by rw [Nat.pow_succ]; ring]
  exact (labelIter _ 2).mp win

/-- Only one joint residue can miss. It occurs exclusively for even n. -/
theorem remainingClass {n w : ℕ} (hn : 0<n) (hw : 0<w) (odd : w%2=1)
    (hq : ¬8 ∣ Q n w) (hc : ¬8 ∣ C n w) (hv : (3^(33*n+1)*w)%4≠3) :
    n%2=0 ∧ Q n w%8=2 ∧ C n w%8=4 ∧ (3^(33*n+1)*w)%8=5 := by
  have L : 27 ≤ 3^(21*n+3)*w :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) (show 3 ≤ 21*n+3 by omega))
      (by simpa using Nat.mul_le_mul_left (3^(21*n+3)) hw)
  have cq : (Q n w+5)%8=(3^(n-1)%8*((C n w+17)%8))%8 := by
    rw [link hn hw, Nat.mul_mod]
  have cy : C n w+17=3^(21*n+3)*w := by unfold C; omega
  have vc : (3^(33*n+1)*w)%8=(C n w+17)%8 := by
    rw [cy, show 33*n+1=2*(6*n-1)+(21*n+3) by omega, Nat.pow_add, Nat.mul_assoc,
      Nat.mul_mod, squarePower, Nat.one_mul, Nat.mod_mod]
  have par : (3^(33*n+1)*w)%2=1 := by
    rw [Nat.mul_mod, odd, Nat.pow_mod]
    simp
  by_cases even : n%2=0
  · have pn : 3^(n-1)%8=3 := by
      rw [show n-1=2*((n-2)/2)+1 by omega, Nat.pow_succ, Nat.mul_mod, squarePower]
    rw [pn] at cq
    omega
  · rw [show n-1=2*(n/2) by omega, squarePower] at cq
    omega

/-- The synchronized family is settled outside a single residue triple.
    In particular every odd block count n at least five is covered. -/
theorem adaptiveExchange {n w t : ℕ} (hn : 4≤n) (hw : 0<w) (odd : w%2=1)
    (shape : v t+1=2^(33*n+1)*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (ok : ¬ (n%2=0 ∧ Q n w%8=2 ∧ C n w%8=4 ∧ (3^(33*n+1)*w)%8=5)) :
    ReachesOne (u t) ∧ ReachesOne (v t) ∧
    ReachesOne (Q n w) ∧ ReachesOne (C n w) ∧
    13401+13536*t ≤ R6 (b t) - R6 (q t) ∧
    1854+1872*t ≤ R6 (b t) - R6 (c t) := by
  by_cases q8 : 8 ∣ Q n w
  · exact eitherThree hn hw shape below (Or.inl q8)
  by_cases c8 : 8 ∣ C n w
  · exact eitherThree hn hw shape below (Or.inr c8)
  have hv : (3^(33*n+1)*w)%4=3 := by
    by_contra miss
    exact ok (remainingClass (by omega) hw odd q8 c8 miss)
  have right := oddReturn (a:=33*n) (by omega) hw shape below hv
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
  obtain ⟨pq,pc,_,fund⟩ := paired step (by omega : 0<n) hw shape below
  refine ⟨?_,right,pq.mp right,pc.mp right,fund⟩
  have H := profile t
  rw [H.1] at below
  exact (TriplingClockSevenLeft.all_left (toShortcut step) extendedTriplingWeight_compatible
    (d := 4) (D := 6) (v := v t) (by decide) (Or.inl rfl)
    (by unfold u; omega) H.2.2.2.2.1
    (by rw [show (3:ℕ)^6 = 729 by decide, Nat.add_comm 1]; exact H.2.1) below).mpr ⟨0,rfl⟩

private theorem halfWord : checkExit rule 29081599 53747712 10 38
    (decode "DDDIDIDROOHOHHOHH") = true := by decide +kernel

/-- A second, smaller starting value needed on the opposite parity. -/
theorem fundHalf {t W : ℕ} (hW : 16384 ∣ W) (eq : W = 6496+6561*t)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    ReachesOne (W/2-1) := by
  obtain ⟨k,tk⟩ := binarySmall hW eq
  clear hW
  have E : W/2-1 = 29081599+53747712*k := by omega
  have room : 10*(W/2-1) ≤ R6 (b t) := by
    refine Nat.le_trans ?_ (lower_R6 _)
    unfold b
    omega
  rw [E] at room
  obtain ⟨z, pos, cost, path⟩ :=
    exit_sound reachesStep (prices extendedTriplingWeight_compatible) halfWord k room below
  rw [E]
  exact (path.trans (initial_interval reachesStep (prices extendedTriplingWeight_compatible)
    below pos (cost.trans_le room))).mpr ⟨0,rfl⟩

/-- Across every phase, lower agreement identifies the original right arm
    with its smaller neighbor. No hypothesis on the two exchanged exits. -/
theorem halfNeighbor {a w t : ℕ} (ha : 14≤a) (hw : 0<w) (odd : w%2=1)
    (shape : v t+1=2^(a+1)*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    ReachesOne (v t) ↔ ReachesOne ((v t-1)/2) := by
  have step (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
    simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x
  have e : 2^a*w = 6496+6561*t := by
    rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc] at shape
    unfold v at shape
    omega
  have D : 2^14 ∣ 2^a*w := dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) _
  have mid := oddBlock step a w hw
  rw [show (v t-1)/2=2^a*w-1 by unfold v; omega, mid]
  have par : (3^a*w)%2=1 := by
    rw [Nat.mul_mod, odd, Nat.pow_mod]
    simp
  by_cases test : (3^a*w)%4=3
  · have orig := oddBlock step (a+1) w hw
    rw [← shape, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm _ 3, Nat.mul_assoc] at orig
    exact orig.trans (((labelIter _ 2).trans
      ((iff_of_eq (congrArg ReachesOne (meetOdd test))).trans (labelIter _ 2).symm)).symm)
  have res : (3^(a+1)*w)%4=3 := by
    rw [Nat.pow_succ, Nat.mul_comm _ 3, Nat.mul_assoc]
    omega
  have original := oddReturn ha hw shape below res
  have paid := fundHalf D e below
  have F : 2^a*w=2*(2^(a-1)*w) := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ', show (a-1).succ=a by omega]
  rw [F, Nat.mul_div_cancel_left _ (by decide : 0<2)] at paid
  have path := (oddBlock step (a-1) w hw).mp paid
  have H : 3^a*w=3*(3^(a-1)*w) := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ', show (a-1).succ=a by omega]
  have check : (3^(a-1)*w)%4=3 := by omega
  refine ⟨fun _ => ?_,fun _ => original⟩
  apply (labelIter _ 2).mpr
  rw [H, ← meetOdd check]
  exact (labelIter _ 2).mp path
end CollatzConjecture.TriplingClockSevenPair


-- ClockSevenSquare

/-!
# The middle of three odd runs at clock seven

At (4,6), an additional comparison on the smaller neighbor gives Q-2.
For Q = 2 mod 16 an adaptive comparison around -1 closes the right
arm, with no bound on the number of further odd moves.
-/

namespace CollatzConjecture.TriplingClockSevenPair
open SquareTriplingDepthSevenPriceBank
open private extendedTriplingWeight_compatible from Collatz.Ledger.TriplingRevisedRank

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem nextLabel (x : ℕ) : ReachesOne x ↔ ReachesOne (T x) := by
  simpa only [T, shortcutStep, Nat.even_iff] using reachesStep x

private theorem matchThree {y : ℕ} (hy : y%4=3) :
    ReachesOne (y-1) ↔ ReachesOne (3*y-1) := by
  rw [labelIter (y-1) 2, labelIter (3*y-1) 2, meetOdd hy]

/-- At least one of the two neighboring pairs has a common forward iterate. -/
theorem middleOfThree {x : ℕ} (hx : 0<x) :
    (ReachesOne (x-1) ↔ ReachesOne (3*x-1)) ∨
    (ReachesOne (3*x-1) ↔ ReachesOne (9*x-1)) := by
  obtain ⟨k,w,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (ne_of_gt hx)
  obtain ⟨b,hb⟩ := odd
  have hw : 0<w := by omega
  have par : (3^k*w)%2=1 := by
    rw [Nat.mul_mod, show w%2=1 by omega, Nat.pow_mod]
    simp
  rw [eq, show 3*(2^k*w)=2^k*(3*w) by ring, show 9*(2^k*w)=2^k*(9*w) by ring,
    oddBlock nextLabel k w hw, oddBlock nextLabel k (3*w) (by omega),
    oddBlock nextLabel k (9*w) (by omega),
    show 3^k*(3*w)=3*(3^k*w) by ring, show 3^k*(9*w)=3*(3*(3^k*w)) by ring]
  by_cases r : (3^k*w)%4=3
  · exact Or.inl (matchThree r)
  · exact Or.inr (matchThree (by omega))

theorem middleReturn {x : ℕ} (hx : 0<x) (lo : ReachesOne (x-1))
    (hi : ReachesOne (9*x-1)) : ReachesOne (3*x-1) := by
  rcases middleOfThree hx with h|h
  · exact h.mp lo
  · exact h.mpr hi

/-- After four moves the three inputs give 3e-1, 9e-1, 27e-1. -/
theorem offsetSeven {Z : ℕ} (r : Z%16=15)
    (lo : ReachesOne (Z-5)) (hi : ReachesOne (Z-1)) : ReachesOne (9*Z-7) := by
  let e := Z/16+1
  have E : Z+1=16*e := by unfold e; omega
  have l : ReachesOne (Z-5) ↔ ReachesOne (3*e-1) := by
    calc
      _ ↔ ReachesOne (8*e-3) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ ReachesOne (12*e-4) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ ReachesOne (6*e-2) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ _ := edge nextLabel (by unfold T; split <;> omega)
  have h : ReachesOne (Z-1) ↔ ReachesOne (27*e-1) := by
    calc
      _ ↔ ReachesOne (8*e-1) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ ReachesOne (12*e-1) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ ReachesOne (18*e-1) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ _ := edge nextLabel (by unfold T; split <;> omega)
  have m : ReachesOne (9*Z-7) ↔ ReachesOne (9*e-1) := by
    calc
      _ ↔ ReachesOne (72*e-8) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ ReachesOne (36*e-4) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ ReachesOne (18*e-2) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ _ := edge nextLabel (by unfold T; split <;> omega)
  have win := middleReturn (x:=3*e) (by omega) (l.mp lo) (by rw [← Nat.mul_assoc]; exact h.mp hi)
  rw [← Nat.mul_assoc] at win
  exact m.mpr win

def thirdGate (t : ℕ) := 19486+19683*t

/-- The gate on the half-neighbor needs neither of the old margins. -/
theorem halfGate {t : ℕ} (ht : 16 ∣ t)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    R6 (thirdGate t)=thirdGate t ∧
    17010+17181*t ≤ R6 (b t)-R6 (thirdGate t) ∧
    (ReachesOne ((v t-1)/2) ↔ ReachesOne (27*(6496+6561*t)-19)) := by
  obtain ⟨j,rfl⟩ := ht
  have fee := prices extendedTriplingWeight_compatible (19486,314928) j (by decide +kernel)
  rw [show rule.fee (19486,314928)=1 by decide +kernel, Nat.one_mul] at fee
  change R6 (19486+314928*j) ≤ 19486+314928*j at fee
  have ag : R6 (thirdGate (16*j))=thirdGate (16*j) := by
    rw [show thirdGate (16*j)=19486+314928*j by unfold thirdGate; omega]
    exact Nat.le_antisymm fee (lower_R6 _)
  have gap : 17010+17181*(16*j) ≤ R6 (b (16*j))-R6 (thirdGate (16*j)) := by
    rw [ag]
    have lt := lower_R6 (b (16*j))
    unfold b at lt
    unfold thirdGate b
    omega
  have cmp := below (thirdGate (16*j)) (by unfold thirdGate; omega)
    (by unfold thirdGate; omega) (by omega)
  refine ⟨ag,gap,?_⟩
  have path : ReachesOne ((v (16*j)-1)/2) ↔ ReachesOne (thirdGate (16*j)) := by
    unfold v thirdGate
    calc
      _ ↔ ReachesOne (9743+157464*j) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ _ := (edge nextLabel (by unfold T; split <;> omega)).symm
  rw [show 27*(6496+6561*(16*j))-19=9*thirdGate (16*j)-1 by unfold thirdGate; omega]
  exact path.trans cmp

theorem exitSeven {m w : ℕ} (hm : 0 < m) (hw : 0<w) :
    ReachesOne (27*(2^(3 * m)*w)-19) ↔ ReachesOne (9*(9 ^ m*w)-7) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm)
  let x := 8^j*w
  have pos : 0<x := Nat.mul_pos (Nat.pow_pos (by decide)) hw
  have start : ReachesOne (216*x-19) ↔ ReachesOne (81*x-7) := by
    calc
      _ ↔ ReachesOne (324*x-28) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ ReachesOne (162*x-14) := edge nextLabel (by unfold T; split <;> omega)
      _ ↔ _ := edge nextLabel (by unfold T; split <;> omega)
  have A : 27*(2^(3*j.succ)*w)=216*x := by
    unfold x
    rw [Nat.pow_mul]
    change 27*(8^j.succ*w)=216*(8^j*w)
    rw [Nat.pow_succ']
    ring
  have B : 9*(9^j.succ*w)=81*(9^j*w) := by
    rw [Nat.pow_succ']
    ring
  rw [A, B]
  have link := repeatBlock (by decide : 0<8) (by decide : 0<9) (cycle7 nextLabel) j (81*w)
    (by omega)
  rw [show 8^j*(81*w)=81*x by unfold x; ring, show 9^j*(81*w)=81*(9^j*w) by ring] at link
  exact start.trans link

/-- The extra exit works on every third phase of the odd run. -/
theorem halfExit {t m w : ℕ} (hm : 8 ≤ m) (hw : 0<w) (odd : w%2=1)
    (shape : v t+1=2^(3 * m+1)*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t)) :
    (ReachesOne (v t) ↔ ReachesOne (9*(9 ^ m*w)-7)) ∧
    17010+17181*t ≤ R6 (b t)-R6 (thirdGate t) := by
  have E : 2^(3 * m)*w=6496+6561*t := by
    rw [Nat.pow_succ, Nat.mul_comm (2^(3 * m)) 2, Nat.mul_assoc] at shape
    unfold v at shape
    omega
  have D : 2^4 ∣ 2^(3 * m)*w :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 4≤3 * m by omega)) _
  have half := halfNeighbor (a:=3 * m) (by omega) hw odd shape below
  obtain ⟨_,gap,h⟩ := halfGate (show 16 ∣ t by omega) below
  rw [← E] at h
  exact ⟨half.trans (h.trans (exitSeven (by omega) hw)),gap⟩

/-- The paid outside values force the new exit without a fixed lookahead. -/
theorem adaptiveSeven {t m w : ℕ} (hm : 8 ≤ m) (hw : 0<w) (odd : w%2=1)
    (shape : v t+1=2^(3 * m+1)*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (res : (9 ^ m*w)%16=15) : ReachesOne (v t) := by
  have exit := (halfExit hm hw odd shape below).1
  apply exit.mpr
  apply offsetSeven res
  · have E : 2^(3 * m)*w=6496+6561*t := by
      rw [Nat.pow_succ, Nat.mul_comm (2^(3 * m)) 2, Nat.mul_assoc] at shape
      unfold v at shape
      omega
    have D : 2^23 ∣ 2^(3 * m)*w :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 23≤3 * m by omega)) _
    have paid := fundFive D E below
    rw [Nat.pow_mul] at paid
    exact (repeatBlock (by decide : 0<8) (by decide : 0<9) (cycleQ nextLabel) m w hw).mp paid
  · have E : 2^(3 * m)*w=6496+6561*t := by
      rw [Nat.pow_succ, Nat.mul_comm (2^(3 * m)) 2, Nat.mul_assoc] at shape
      unfold v at shape
      omega
    have low : 8*(2^(2 * m)*w) ≤ 2^(3 * m)*w := by
      have g := Nat.mul_le_mul_right w
        (Nat.pow_le_pow_right (by decide : 0<2) (show 3+2 * m ≤ 3 * m by omega))
      rw [Nat.pow_add, Nat.mul_assoc] at g
      exact g
    have big : 2 ≤ 2^(2 * m)*w :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ 2 * m by omega))
        (by simpa using Nat.mul_le_mul_left (2^(2 * m)) hw)
    have pay : 38*(2^(2 * m)*w-1) < b t := by unfold b; omega
    have ok := initial_interval reachesStep (prices extendedTriplingWeight_compatible)
      below (by omega : 0<2^(2 * m)*w-1) (Nat.lt_of_lt_of_le pay (lower_R6 _))
    have Z := (oddBlock nextLabel (2 * m) w hw).mp (ok.mpr ⟨0,rfl⟩)
    rw [Nat.pow_mul 3] at Z
    exact Z

private theorem squareNine (j : ℕ) : 9^(2*j)%16=1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]

/-- The diagonal retains the original labels, the two exchanged exits,
    the new neighbor and all three rank margins. -/
theorem squareExchange {t n w : ℕ} (hn : 4≤n) (hw : 0<w) (odd : w%2=1)
    (shape : v t+1=2^(33*n+1)*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (ok : ¬ (n%2=0 ∧ w%16=7)) :
    ReachesOne (u t) ∧ ReachesOne (v t) ∧ ReachesOne ((v t-1)/2) ∧
    ReachesOne (Q n w) ∧ ReachesOne (Q n w-2) ∧ ReachesOne (C n w) ∧
    13401+13536*t ≤ R6 (b t)-R6 (q t) ∧
    1854+1872*t ≤ R6 (b t)-R6 (c t) ∧
    17010+17181*t ≤ R6 (b t)-R6 (thirdGate t) := by
  have shape' : v t+1=2^(3*(11*n)+1)*w := by rw [show 3*(11*n)=33*n by omega]; exact shape
  have big : 8≤11*n := by omega
  have idQ : Q n w=9*(9^(11*n)*w)-5 := by
    unfold Q
    rw [show 22*n+2=2+2*(11*n) by omega, Nat.pow_add, Nat.pow_mul, Nat.mul_assoc]
  have pos : 1 ≤ 9^(11*n)*w := Nat.mul_pos (Nat.pow_pos (by decide)) hw
  have right : ReachesOne (v t) := by
    by_cases miss : n%2=0 ∧ Q n w%8=2 ∧ C n w%8=4 ∧ (3^(33*n+1)*w)%8=5
    · have hq := miss.2.1
      have even := miss.1
      have id9 : 9^(11*n)%16=1 := by
        rw [show 11*n=2*(11*(n/2)) by omega, squareNine]
      have r : (9^(11*n)*w)%16=w%16 := by rw [Nat.mul_mod, id9, Nat.one_mul, Nat.mod_mod]
      exact adaptiveSeven big hw odd shape' below (by omega)
    · exact (adaptiveExchange hn hw odd shape below miss).2.1
  obtain ⟨pq,pc,_,qgap,cgap⟩ := paired nextLabel (by omega : 0<n) hw shape below
  obtain ⟨hh,hgap⟩ := halfExit big hw odd shape' below
  have half := halfNeighbor (a:=33*n) (by omega) hw odd shape below
  rw [show 9*(9^(11*n)*w)-7=Q n w-2 by omega] at hh
  refine ⟨?_,right,half.mp right,pq.mp right,hh.mp right,pc.mp right,qgap,cgap,hgap⟩
  have H := profile t
  rw [H.1] at below
  exact (TriplingClockSevenLeft.all_left (toShortcut nextLabel) extendedTriplingWeight_compatible
    (d := 4) (D := 6) (v := v t) (by decide) (Or.inl rfl)
    (by unfold u; omega) H.2.2.2.2.1
    (by rw [show (3:ℕ)^6 = 729 by decide, Nat.add_comm 1]; exact H.2.1) below).mpr ⟨0,rfl⟩

end CollatzConjecture.TriplingClockSevenPair


namespace CollatzConjecture.TriplingClockSevenPair
/-- The comparison required by the low-clock problem on the synchronized subfamily. -/
theorem squareComparison {t n w : ℕ} (hn : 4≤n) (hw : 0<w) (odd : w%2=1)
    (shape : v t+1=2^(33*n+1)*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (ok : ¬ (n%2=0 ∧ w%16=7)) :
    ReachesOne (u t) ↔ ReachesOne (v t) := by
  obtain ⟨hu,hv,_⟩ := squareExchange hn hw odd shape below ok
  exact ⟨fun _ => hv, fun _ => hu⟩
end CollatzConjecture.TriplingClockSevenPair
