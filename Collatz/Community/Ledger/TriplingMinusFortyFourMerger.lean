import Collatz.Community.Ledger.TriplingTowerDiscountRank

/-! A two-purchase height merger at the negative-forty-four centre.
All prices are explicit and all purchases use the same original Below.
The frozen TowerDiscountRank does not supply these helper prices. -/
namespace CollatzConjecture.TriplingMinusFortyFourMerger
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private theorem leftSource : follow (fun _ => false) (786431,786432)
    (digits "OO")=some (1769471,1769472) := by decide +kernel
private theorem leftHelper : follow (fun _ => false) (75497428,75497472)
    (digits "HHOHHHH")=some (1769471,1769472) := by decide +kernel
private theorem rightSource : follow (fun _ => false) (393215,393216)
    (digits "OOOO")=some (1990655,1990656) := by decide +kernel
private theorem rightHelper : follow (fun _ => false) (84934612,84934656)
    (digits "HHOHHHH")=some (1990655,1990656) := by decide +kernel
private theorem upperFirst : follow (fun _ => false) (679476851,679477248)
    (digits "OOHHOHOHOOHHHOHHOOHHOHO")=some (14348900,14348907) := by decide +kernel
private theorem upperSecond : follow (fun _ => false) (764411507,764411904)
    (digits "OOHHOHOHOOHHHOHHOOHH")=some (14348900,14348907) := by decide +kernel

private theorem word_label {P : ℕ → Prop} (hp : ∀ n, P n↔ P (shortcutStep n))
    {x y : Form} {w : String} (cert : follow (fun _ => false) x (digits w)=some y) (k : ℕ) :
    P (value x k)↔ P (value y k) :=
  walk_label hp (afford:=fun _ => false) (k:=k) (by intros; contradiction) (digits w) x y cert

/-- Two admitted comparisons merge every positive point of this tower with
its half-height neighbour. The original parent and rank are never changed. -/
theorem two_gate_half {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n↔ P (shortcutStep n)) {A : ℕ}
    (below : TriplingAgreementBelowWith V P A) (t : ℕ) (pt : 0 < t)
    (fee0 : V (75497472*t-44) < V A) (fee1 : V (84934656*t-44) < V A) :
    P (786432*t-1)↔ P (393216*t-1) := by
  have a:=word_label hp leftSource (t-1)
  have b:=word_label hp leftHelper (t-1)
  have c:=word_label hp rightSource (t-1)
  have d:=word_label hp rightHelper (t-1)
  have e:=word_label hp upperFirst (t-1)
  have f:=word_label hp upperSecond (t-1)
  simp only [value] at a b c d e f
  have gate0:=below (75497472*t-44) (by omega) (by omega) fee0
  have gate1:=below (84934656*t-44) (by omega) (by omega) fee1
  have x0 : 786431+786432*(t-1)=786432*t-1 := by omega
  have y0 : 75497428+75497472*(t-1)=75497472*t-44 := by omega
  have x1 : 393215+393216*(t-1)=393216*t-1 := by omega
  have y1 : 84934612+84934656*(t-1)=84934656*t-44 := by omega
  have z0 : 679476851+679477248*(t-1)=9*(75497472*t-44)-1 := by omega
  have z1 : 764411507+764411904*(t-1)=9*(84934656*t-44)-1 := by omega
  rw [x0] at a
  rw [y0] at b
  rw [x1] at c
  rw [y1] at d
  rw [z0] at e
  rw [z1] at f
  exact a.trans (b.symm.trans (gate0.trans (e.trans (f.symm.trans (gate1.symm.trans (d.trans c.symm))))))

def first (h q : ℕ) : ℕ := 2^(h+5)*9*q-44

def second (h q : ℕ) : ℕ := 2^(h+2)*81*q-44

/-- A genuine height-decreasing label map, with its two exact price premises. -/
theorem height_half {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n↔ P (shortcutStep n)) {A : ℕ}
    (below : TriplingAgreementBelowWith V P A) (h q : ℕ) (hh : 18≤h) (pq : 0 < q)
    (fee0 : V (first h q) < V A) (fee1 : V (second h q) < V A) :
    P (2^h*(3*q)-1)↔ P (2^(h-1)*(3*q)-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
  have pt : 0 < 2^j*q := by positivity
  have e0 : first (18+j) q=75497472*(2^j*q)-44 := by
    unfold first
    rw [show 18+j+5=j+23 by omega,pow_add]
    norm_num
    ring
  have e1 : second (18+j) q=84934656*(2^j*q)-44 := by
    unfold second
    rw [show 18+j+2=j+20 by omega,pow_add]
    norm_num
    ring
  have sx : 2^(18+j)*(3*q)-1=786432*(2^j*q)-1 := by
    rw [pow_add]
    norm_num
    ring
  have tx : 2^((18+j)-1)*(3*q)-1=393216*(2^j*q)-1 := by
    rw [show 18+j-1=j+17 by omega,pow_add]
    norm_num
    ring
  rw [e0] at fee0
  rw [e1] at fee1
  rw [sx,tx]
  exact two_gate_half hp below _ pt fee0 fee1

/-- Seven repetitions preserve the single original induction hypothesis. -/
theorem seven_heights {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n↔ P (shortcutStep n)) {A : ℕ}
    (below : TriplingAgreementBelowWith V P A) (h q : ℕ) (hh : 24≤h) (pq : 0 < q)
    (fees : ∀ i : ℕ, i < 7 → V (first (h-i) q) < V A ∧ V (second (h-i) q) < V A) :
    P (2^h*(3*q)-1)↔ P (2^(h-7)*(3*q)-1) := by
  have p0:=height_half hp below h q (by omega) pq (fees 0 (by omega)).1 (fees 0 (by omega)).2
  have p1:=height_half hp below (h-1) q (by omega) pq (fees 1 (by omega)).1 (fees 1 (by omega)).2
  have p2:=height_half hp below (h-2) q (by omega) pq (fees 2 (by omega)).1 (fees 2 (by omega)).2
  have p3:=height_half hp below (h-3) q (by omega) pq (fees 3 (by omega)).1 (fees 3 (by omega)).2
  have p4:=height_half hp below (h-4) q (by omega) pq (fees 4 (by omega)).1 (fees 4 (by omega)).2
  have p5:=height_half hp below (h-5) q (by omega) pq (fees 5 (by omega)).1 (fees 5 (by omega)).2
  have p6:=height_half hp below (h-6) q (by omega) pq (fees 6 (by omega)).1 (fees 6 (by omega)).2
  simp only [Nat.sub_sub,Nat.reduceAdd] at p0 p1 p2 p3 p4 p5 p6
  exact p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans p6)))))

/-- This is the complete high-height comparison if the fourteen stated
helper prices are supplied at the original parent. No candidate rank is
asserted to satisfy those prices, and heights seven through twenty-three
are outside this theorem. -/
theorem high_retention_of_prices {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n↔ P (shortcutStep n)) (h q : ℕ) (hh : 24≤h) (pq : 0 < q)
    (below : TriplingAgreementBelowWith V P (32*(2^h*(3*q)-1)))
    (fees : ∀ i : ℕ, i < 7 →
      V (first (h-i) q) < V (32*(2^h*(3*q)-1)) ∧
      V (second (h-i) q) < V (32*(2^h*(3*q)-1))) :
    P (32*(2^h*(3*q)-1))↔ P (9*(32*(2^h*(3*q)-1))-1) := by
  have core:=seven_heights hp below h q hh pq fees
  have l:=iter_label hp (adaptive_odd_shift h (3*q) (by positivity))
  have r:=iter_label hp (adaptive_odd_shift (h-7) (3*q) (by positivity))
  exact (TriplingTowerDiscountRank.discounted_debt_iff_ladder hp h (3*q)
    (by omega) (by positivity)).mpr (l.symm.trans (core.trans r))

#print axioms two_gate_half
#print axioms height_half
#print axioms seven_heights
#print axioms high_retention_of_prices
end CollatzConjecture.TriplingMinusFortyFourMerger
