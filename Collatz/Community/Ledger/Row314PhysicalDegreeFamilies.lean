import Collatz.Community.Ledger.HeightOneOldformReadings
import Collatz.Community.Ledger.Row314BoardOriginalRemaining

namespace CollatzConjecture.Row314PhysicalDegreeFamilies

open Row314BoardOriginalRemaining (Required Family Catalogued)
open Row314BoardChargePartition (cell Member)
open Row314CrossedFloorBatchCriterion (Remaining)
open HeightOneBuyerCoefficient (readAt selected)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Natural board address and exponents of its physical stride. A zero stride is a singleton. -/
structure Clause where
  start : ℕ
  stride : ℕ
  twos : ℕ
  threes : ℕ

/-- Board order is B01–B24, ternary siblings T1 through T7, Point, Ray40. -/
def row : Fin 40 → Clause := ![
  ⟨0, 2, 7, 2⟩,
  ⟨1, 4, 8, 2⟩,
  ⟨7, 8, 9, 2⟩,
  ⟨11, 16, 10, 2⟩,
  ⟨19, 32, 11, 2⟩,
  ⟨3, 64, 12, 2⟩,
  ⟨99, 128, 13, 2⟩,
  ⟨35, 256, 14, 2⟩,
  ⟨419, 512, 15, 2⟩,
  ⟨675, 1024, 16, 2⟩,
  ⟨163, 2048, 17, 2⟩,
  ⟨1187, 4096, 18, 2⟩,
  ⟨7331, 8192, 19, 2⟩,
  ⟨3235, 16384, 20, 2⟩,
  ⟨11427, 32768, 21, 2⟩,
  ⟨60579, 65536, 22, 2⟩,
  ⟨27811, 131072, 23, 2⟩,
  ⟨224419, 262144, 24, 2⟩,
  ⟨93347, 524288, 25, 2⟩,
  ⟨355491, 1048576, 26, 2⟩,
  ⟨1928355, 2097152, 27, 2⟩,
  ⟨879779, 4194304, 28, 2⟩,
  ⟨2976931, 8388608, 29, 2⟩,
  ⟨15559843, 16777216, 30, 2⟩,
  ⟨23948451, 50331648, 30, 3⟩,
  ⟨40725667, 50331648, 30, 3⟩,
  ⟨7171235, 150994944, 30, 4⟩,
  ⟨57502883, 150994944, 30, 4⟩,
  ⟨409824419, 452984832, 30, 5⟩,
  ⟨107834531, 452984832, 30, 5⟩,
  ⟨1164799139, 1358954496, 30, 6⟩,
  ⟨258829475, 1358954496, 30, 6⟩,
  ⟨3429723299, 4076863488, 30, 7⟩,
  ⟨711814307, 4076863488, 30, 7⟩,
  ⟨2070768803, 12230590464, 30, 8⟩,
  ⟨6147632291, 12230590464, 30, 8⟩,
  ⟨22455086243, 36691771392, 30, 9⟩,
  ⟨34685676707, 36691771392, 30, 9⟩,
  ⟨10224495779, 0, 0, 0⟩,
  ⟨46916267171, 36691771392, 30, 9⟩]

def buyer (u : ℕ) := 82 + 576*u

/-- The singleton tests the vacuum; every progression uses the oldform divisibility criterion. -/
def Reading (i : Fin 40) (b : ℕ) : Prop :=
  let r := row i
  if r.stride = 0 then readAt b (buyer r.start) = (182,0)
  else selected b (buyer r.start) (2^r.twos*3^r.threes)

private theorem smooth : ∀ i : Fin 40, (row i).stride ≠ 0 →
    2^(row i).twos*3^(row i).threes = 576*(row i).stride := by decide +kernel

theorem reading_iff (i : Fin 40) (u : ℕ) :
    Reading i (buyer u) ↔ ∃ t, u=(row i).start+(row i).stride*t := by
  unfold Reading
  dsimp only
  split
  · rename_i hz
    rw [HeightOneBuyerCoefficient.selected_point]
    simp only [hz,zero_mul,Nat.add_zero,exists_const]
    unfold buyer
    omega
  · rename_i hz
    rw [HeightOneBuyerCoefficient.selected_iff,smooth i hz]
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨t,?_⟩
      unfold buyer at ht
      rw [Nat.mul_assoc] at ht
      omega
    · rintro ⟨t,rfl⟩
      exact ⟨t,by unfold buyer; ring⟩

def first (i : Fin 34) : Fin 40 := ⟨i.val,by have := i.isLt;omega⟩

private theorem address : ∀ i : Fin 34,
    (row (first i)).start=(cell i.castSucc).residue ∧
    (row (first i)).stride=(cell i.castSucc).stride := by decide +kernel

theorem buyer_eq_parent (u : ℕ) : buyer u = Row314CommonRank.parent (2*u) := by
  change 82+576*u = 82+288*(2*u)
  omega

/-- In the last of the 35 original cells, six literal rows split the cofactor.
The residue 2 modulo 9 starts at its isolated point, followed by the ray at 11. -/
private theorem axis_split (w : ℕ) : ∃ i : Fin 40, ∃ t : ℕ,
    2070768803+4076863488*w=(row i).start+(row i).stride*t := by
  have three := Nat.mod_add_div w 3
  have nine := Nat.mod_add_div w 9
  have bound := Nat.mod_lt w (by decide : 0 < 9)
  have compat := Nat.mod_mod_of_dvd w (by decide : 3 ∣ 9)
  by_cases a : w%3=0
  · refine ⟨34,w/3,?_⟩
    change _=2070768803+12230590464*(w/3)
    omega
  by_cases b : w%3=1
  · refine ⟨35,w/3,?_⟩
    change _=6147632291+12230590464*(w/3)
    omega
  by_cases c : w%9=5
  · refine ⟨36,w/9,?_⟩
    change _=22455086243+36691771392*(w/9)
    omega
  by_cases d : w%9=8
  · refine ⟨37,w/9,?_⟩
    change _=34685676707+36691771392*(w/9)
    omega
  by_cases e : w=2
  · exact ⟨38,0,by subst w; decide⟩
  refine ⟨39,w/9-1,?_⟩
  change _=46916267171+36691771392*(w/9-1)
  omega

private theorem exists_reading (u : ℕ) : ∃ i : Fin 40, Reading i (buyer u) := by
  obtain ⟨i,hi,_⟩ := Row314BoardChargePartition.total u
  have r := Nat.mod_add_div u (cell i).stride
  change u % (cell i).stride = (cell i).residue at hi
  rw [hi] at r
  by_cases small : i.val < 34
  · let n : Fin 34 := ⟨i.val,small⟩
    have e : n.castSucc=i := Fin.ext rfl
    obtain ⟨a,s⟩ := address n
    exact ⟨first n,(reading_iff _ _).2 ⟨u/(cell i).stride,by rw [a,s,e]; exact r.symm⟩⟩
  have eqi : i=34 := Fin.ext (by change i.val=34;omega)
  subst i
  change 2070768803+4076863488*(u/4076863488)=u at r
  obtain ⟨j,t,h⟩ := axis_split (u/4076863488)
  exact ⟨j,(reading_iff _ _).2 ⟨t,r.symm.trans h⟩⟩

private theorem separated : ∀ i j : Fin 40, i≠j →
    (row i).start % Nat.gcd (row i).stride (row j).stride ≠
      (row j).start % Nat.gcd (row i).stride (row j).stride ∨
    ((row i).stride=0 ∧ (row i).start < (row j).start) ∨
    ((row j).stride=0 ∧ (row j).start < (row i).start) := by decide +kernel

private theorem common_residue (a s t g : ℕ) (hs : g ∣ s) :
    (a+s*t)%g=a%g := by
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hs]
  simp

/-- Each original physical buyer selects exactly one of the forty literal board duties. -/
theorem unique_reading (u : ℕ) : ∃! i : Fin 40, Reading i (buyer u) := by
  obtain ⟨i,hi⟩ := exists_reading u
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra neq
  obtain ⟨v,hv⟩ := (reading_iff _ _).1 hj
  obtain ⟨w,hw⟩ := (reading_iff _ _).1 hi
  rcases separated j i neq with diff|⟨zero,lt⟩|⟨zero,lt⟩
  · apply diff
    let g := Nat.gcd (row j).stride (row i).stride
    calc
      _ = u % g := by rw [hv,common_residue _ _ _ _ (Nat.gcd_dvd_left _ _)]
      _ = _ := by rw [hw,common_residue _ _ _ _ (Nat.gcd_dvd_right _ _)]
  · rw [zero,zero_mul,add_zero] at hv
    omega
  · rw [zero,zero_mul,add_zero] at hw
    omega

/-- The original callback at every physical buyer selected by this row. -/
def Duty (P : ℕ → Prop) (i : Fin 40) : Prop :=
  ∀ u : ℕ, Reading i (buyer u) → Required P u

theorem duty_iff (P : ℕ → Prop) (i : Fin 34) : Duty P (first i) ↔ Family P i := by
  obtain ⟨a,s⟩ := address i
  constructor
  · intro pay t
    apply pay
    exact (reading_iff _ _).2 ⟨t,by rw [a,s]⟩
  · intro pay u read
    obtain ⟨t,rt⟩ := (reading_iff _ _).1 read
    rw [a,s] at rt
    exact rt ▸ pay t

private theorem axis_shapes : ∀ i : Fin 40, 34 ≤ i.val →
    (row i).start % 4076863488 = 2070768803 ∧ (row i).stride % 4076863488 = 0 := by
  decide +kernel

theorem funded_axis {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i : Fin 40) (hi : 34 ≤ i.val) : Duty P i := by
  intro u read
  apply Row314BoardOriginalRemaining.axis inv
  obtain ⟨t,rfl⟩ := (reading_iff _ _).1 read
  obtain ⟨a,s⟩ := axis_shapes i hi
  change ((row i).start+(row i).stride*t)%4076863488=2070768803
  rw [Nat.add_mod,Nat.mul_mod,s,a]
  simp

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ∀ i : Fin 40, Duty P i := by
  rw [Row314BoardOriginalRemaining.remaining_iff inv]
  constructor
  · intro all i
    by_cases hi : i.val < 34
    · let n : Fin 34 := ⟨i.val, hi⟩
      have e : first n=i := Fin.ext rfl
      exact e ▸ (duty_iff P n).mpr (all n)
    · exact funded_axis inv i (by omega)
  · intro all i
    exact (duty_iff P i).mp (all (first i))

theorem nineteen_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (catalogue : ∀ i : Fin 34, Catalogued i → Family P i) :
    Remaining P ↔ ∀ i : Fin 34, ¬Catalogued i → Duty P (first i) := by
  rw [Row314BoardOriginalRemaining.nineteen_suffice inv catalogue]
  exact ⟨fun f i o => (duty_iff P i).mpr (f i o),fun f i o => (duty_iff P i).mp (f i o)⟩

end CollatzConjecture.Row314PhysicalDegreeFamilies
