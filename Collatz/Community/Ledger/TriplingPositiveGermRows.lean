import Collatz.Community.Ledger.TriplingPositiveGermClockTwoRows
import Collatz.Community.Ledger.TriplingPositiveGermClockThreeRows
import Mathlib.Data.Nat.Prime.Basic

/-! The residual profile registry, surplus bounds, and physical coordinates. -/

/-! Arithmetic exclusion at the mixed point (v₂,v₃)=(-1,p.height−1) for
each profile remaining in the landed TriplingClockThreeSixEight reduction.
All statements below use the original parent's budget. -/
namespace CollatzConjecture.MixedFreeProfiles.Frontier
open CollatzConjecture.MixedFreeProfiles
set_option maxHeartbeats 16000000

def rows : List ((Nat × Nat × Nat) × Profile) := [
  ((2,1,3),profile_2_1_3),
  ((2,1,4),profile_2_1_4),
  ((2,2,4),profile_2_2_4),
  ((2,2,5),profile_2_2_5),
  ((2,3,5),profile_2_3_5),
  ((2,3,6),profile_2_3_6),
  ((2,4,6),profile_2_4_6),
  ((2,4,7),profile_2_4_7),
  ((2,5,7),profile_2_5_7),
  ((2,5,8),profile_2_5_8),
  ((2,6,8),profile_2_6_8),
  ((2,6,9),profile_2_6_9),
  ((3,0,3),profile_3_0_3),
  ((3,1,3),profile_3_1_3),
  ((3,1,4),profile_3_1_4),
  ((3,2,4),profile_3_2_4),
  ((3,2,5),profile_3_2_5),
  ((3,3,5),profile_3_3_5),
  ((3,3,6),profile_3_3_6),
  ((3,4,6),profile_3_4_6),
  ((3,4,7),profile_3_4_7),
  ((3,5,7),profile_3_5_7),
  ((3,5,8),profile_3_5_8)]
deriving instance DecidableEq for Profile

def profiles := rows.map Prod.snd

/-- Precisely the 12 clock-two and 11 clock-three profile indices from
the shared theorem at the 27-class rank. -/
theorem mem_rows_iff (g d D : Nat) :
    (g,d,D) ∈ rows.map Prod.fst ↔
      (g=2 ∧ 1≤d ∧ d≤6 ∧ (D=d+2 ∨ D=d+3)) ∨
      (g=3 ∧ ((d=0 ∧ D=3) ∨ (1≤d ∧ d≤5 ∧ (D=d+2 ∨ D=d+3)))) := by
  constructor
  · intro hm
    simp only [rows,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals (obtain ⟨rfl,rfl,rfl⟩ := h; decide)
  · intro hm
    rcases hm with ⟨rfl,lo,hi,hD⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨lo,hi,hD⟩⟩
    · interval_cases d <;> rcases hD with rfl|rfl <;> decide
    · decide
    · interval_cases d <;> rcases hD with rfl|rfl <;> decide

theorem noAligned {p : Profile} (hp : p ∈ profiles) (y k r e : Nat)
    (small : rate p*y < p.height*p.numerator*cap y) :
    ¬ Possible p y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  simp only [profiles,rows,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noAligned_2_1_3 _ _ _ _ small
  · exact noAligned_2_1_4 _ _ _ _ small
  · exact noAligned_2_2_4 _ _ _ _ small
  · exact noAligned_2_2_5 _ _ _ _ small
  · exact noAligned_2_3_5 _ _ _ _ small
  · exact noAligned_2_3_6 _ _ _ _ small
  · exact noAligned_2_4_6 _ _ _ _ small
  · exact noAligned_2_4_7 _ _ _ _ small
  · exact noAligned_2_5_7 _ _ _ _ small
  · exact noAligned_2_5_8 _ _ _ _ small
  · exact noAligned_2_6_8 _ _ _ _ small
  · exact noAligned_2_6_9 _ _ _ _ small
  · exact noAligned_3_0_3 _ _ _ _ small
  · exact noAligned_3_1_3 _ _ _ _ small
  · exact noAligned_3_1_4 _ _ _ _ small
  · exact noAligned_3_2_4 _ _ _ _ small
  · exact noAligned_3_2_5 _ _ _ _ small
  · exact noAligned_3_3_5 _ _ _ _ small
  · exact noAligned_3_3_6 _ _ _ _ small
  · exact noAligned_3_4_6 _ _ _ _ small
  · exact noAligned_3_4_7 _ _ _ _ small
  · exact noAligned_3_5_7 _ _ _ _ small
  · exact noAligned_3_5_8 _ _ _ _ small

private theorem ratios : profiles.all (fun p => decide (0 < p.denominator ∧
    9*p.numerator ≤ 6*p.denominator ∧ p.numerator < p.denominator)) = true := by decide +kernel

theorem numerator_lt_denominator {p : Profile} (hp : p ∈ profiles) :
    p.numerator < p.denominator := by
  have hr : 0 < p.denominator ∧ 9*p.numerator ≤ 6*p.denominator ∧
      p.numerator < p.denominator := of_decide_eq_true (List.all_eq_true.mp ratios _ hp)
  exact hr.2.2

/-- If d=0 the surplus shadow is -1; for d=1 the ternary-integral shadow is
-2. The following reverse condition divides only by 2, which is invertible
modulo 81, and hence is valid for dyadic rational ternary representatives. -/
structure AheadCandidate (p : Profile) (l r d : Nat) : Prop where
  forward : 0 < l
  total : p.denominator*2^r*3^l*3^d ≤ 9*p.numerator*2^l
  endPrice : p.denominator*2^r*3^l*3^d ≤ p.numerator*2^l ∨
      (p.height*2^r*3^(l+d)) % 81 = ((9+d)*2^l) % 81

instance (p : Profile) (l r d : Nat) : Decidable (AheadCandidate p l r d) :=
  decidable_of_iff (0 < l ∧ p.denominator*2^r*3^l*3^d ≤ 9*p.numerator*2^l ∧
    (p.denominator*2^r*3^l*3^d ≤ p.numerator*2^l ∨
      (p.height*2^r*3^(l+d)) % 81 = ((9+d)*2^l) % 81))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.forward,h.total,h.endPrice⟩⟩

theorem trailingInverses_zero (h : Nat) (integral : 3^h ∣ 2^h) : h=0 := by
  cases h with
  | zero => rfl
  | succ h =>
    exfalso
    have div : 3 ∣ 2^(h+1) := dvd_trans (dvd_pow_self _ (by omega)) integral
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three div
    omega

theorem surplusBounds {p : Profile} (hp : p ∈ profiles) {l r d : Nat}
    (b : p.denominator*2^r*3^l*3^d ≤ 9*p.numerator*2^l) :
    l < 5 ∧ r < 3 ∧ d < 2 := by
  have hr : 0 < p.denominator ∧ 9*p.numerator ≤ 6*p.denominator ∧
      p.numerator < p.denominator := of_decide_eq_true (List.all_eq_true.mp ratios _ hp)
  have reduced : 2^r*3^l*3^d ≤ 6*2^l := by
    apply Nat.le_of_mul_le_mul_left (c := p.denominator) _ hr.1
    calc
      p.denominator*(2^r*3^l*3^d) = p.denominator*2^r*3^l*3^d := by ring
      _ ≤ 9*p.numerator*2^l := b
      _ ≤ 6*p.denominator*2^l := Nat.mul_le_mul_right _ hr.2.1
      _ = p.denominator*(6*2^l) := by ring
  have larger (j : Nat) : 6*2^(5+j) < 3^(5+j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 5+(j+1) = (5+j)+1 by omega, pow_succ, pow_succ]
      omega
  have posR : 0 < 2^r := by positivity
  have posD : 0 < 3^d := by positivity
  have posL : 0 < 2^l := by positivity
  have rl : 2^r*3^l ≤ 2^r*3^l*3^d := Nat.le_mul_of_pos_right _ posD
  have onlyL : 3^l ≤ 2^r*3^l := Nat.le_mul_of_pos_left _ posR
  have cmp : 2^l ≤ 3^l := Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
  have boundR : 2^r ≤ 6 := by
    apply Nat.le_of_mul_le_mul_right _ posL
    exact (Nat.mul_le_mul_left _ cmp).trans (rl.trans reduced)
  have boundD : 3^d ≤ 6 := by
    apply Nat.le_of_mul_le_mul_left _ posL
    have h := Nat.mul_le_mul_right (3^d) (cmp.trans onlyL)
    exact h.trans (by simpa [Nat.mul_comm] using reduced)
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    obtain ⟨j,rfl⟩ : ∃ j, l=5+j := ⟨l-5,by omega⟩
    have := larger j
    omega
  · by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at this
    omega
  · by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    norm_num at this
    omega

private theorem surplusTable : profiles.all (fun p =>
    (List.range 5).all (fun l => (List.range 3).all (fun r => (List.range 2).all
      (fun d => decide (AheadCandidate p l r d →
        p=profile_3_1_3 ∧ l=2 ∧ r=1 ∧ d=0))))) = true := by decide +kernel

/-- Among all 23, a face-value reverse contact exists only at the whole
clock-three (1,3) profile's first right-fork branch. Its gate has dyadic
center zero and costs 152 times face value on the admitted (128,0) class. -/
theorem onlySurplus {p : Profile} (hp : p ∈ profiles) {l r d : Nat}
    (a : AheadCandidate p l r d) :
    p=profile_3_1_3 ∧ l=2 ∧ r=1 ∧ d=0 := by
  obtain ⟨hl,hr,hd⟩ := surplusBounds hp a.total
  have z := List.all_eq_true.mp surplusTable p hp
  have z := List.all_eq_true.mp z l (List.mem_range.mpr hl)
  have z := List.all_eq_true.mp z r (List.mem_range.mpr hr)
  have z := List.all_eq_true.mp z d (List.mem_range.mpr hd)
  exact (of_decide_eq_true z : AheadCandidate p l r d → _) a

theorem noFundedSurplus {p : Profile} (hp : p ∈ profiles) {l r d : Nat}
    (a : AheadCandidate p l r d)
    (zeroCenterCost : d=0 → 152*p.denominator*2^r*3^l ≤ 9*p.numerator*2^l) : False := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := onlySurplus hp a
  exact (by decide : ¬ (152*profile_3_1_3.denominator*2^1*3^2 ≤
    9*profile_3_1_3.numerator*2^2)) (zeroCenterCost rfl)

end CollatzConjecture.MixedFreeProfiles.Frontier

/-! Physical and mixed-parent checks for the 23 residual profiles at
the shared 27-class rank. For each modulus m=ab, where a is its 2-part,
the dyadic center B₂=2^d(1-2^g)/3^D matches a charged residue c exactly
when (2^g-1)2^d+c3^D is zero modulo a. The ternary coordinate B₃=p.parent
matches that residue exactly when B₃=c modulo b. -/
namespace CollatzConjecture.MixedFreeProfiles.Frontier
open CollatzConjecture.MixedFreeProfiles

abbrev Mark := Nat × Nat × Nat

def marks27 : List Mark := [
  (1024,9,4672),
  (4,1,1),
  (8192,1,2031),
  (262144,1,194543),
  (1,4782969,1),
  (1,4782969,4782952),
  (1099511627776,1,1099511627759),
  (1099511627776,1,1099511627768),
  (1099511627776,1,1099511627775),
  (1099511627776,1,0),
  (8,9,55),
  (128,1,0),
  (16,1,9),
  (16,1,3),
  (32,1,6),
  (32,1,2),
  (64,1,4),
  (64,1,44),
  (128,1,88),
  (128,1,72),
  (256,1,144),
  (256,1,48),
  (512,1,96),
  (512,1,32),
  (1024,1,64),
  (1024,1,704),
  (1024,1,192)]

/-- Additional two classes in the 29-class common rank. -/
def marks29 := [(512,9,3520),(512,9,2368)] ++ marks27

/-- A shadow has the given actual 2/3 coordinates at the parent. -/
def belongs (g d D : Nat) (p : Profile) (c : Mark) : Bool :=
  ((2^g-1)*2^d + c.2.2*3^D) % c.1 == 0 &&
    p.parent % c.2.1 == c.2.2 % c.2.1

def free (marks : List Mark) (g d D : Nat) (p : Profile) : Bool :=
  marks.all (fun c => !belongs g d D p c)

/-- Signed numerator of the shortcut iterate at an odd denominator b. -/
def numeratorStep (b : Nat) (x : Int) : Int :=
  if x % 2 == 0 then x / 2 else (3*x+b)/2

def visitNum (b : Nat) : Nat → Int → Int
  | 0, x => x
  | k+1, x => visitNum b k (numeratorStep b x)

def lowerCheck (b : Nat) : Nat → Int → Bool
  | 0, x => x == b
  | j+1, x => (x == b) || lowerCheck b j (numeratorStep b x)

theorem lowerCheck_sound {b f : Nat} {x : Int} (ok : lowerCheck b f x = true) :
    ∃ k ≤ f, visitNum b k x = b := by
  induction f generalizing x with
  | zero =>
    exact ⟨0,by omega,by simpa [lowerCheck,visitNum] using ok⟩
  | succ f ih =>
    simp only [lowerCheck,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with same | tail
    · exact ⟨0,by omega,same⟩
    · obtain ⟨k,le,h⟩ := ih tail
      exact ⟨k+1,by omega,h⟩

def physical (g d D : Nat) (p : Profile) : Bool :=
  let u := p.parent/2^d
  let v := p.height-1
  decide (0<u ∧ u%2=1 ∧ 0<v ∧ v%2=1 ∧ p.parent=2^d*u ∧ p.parent%9=1 ∧
    3^D*u = 1+2^g*v ∧ (D=d+2 ∨ (D=d+3 ∧ 3^(d+2)*u%4=3)) ∧
    p.numerator=2^(d+g) ∧ p.denominator=3^D)

private theorem checked : rows.all (fun row =>
    let g := row.1.1
    let d := row.1.2.1
    let D := row.1.2.2
    let p := row.2
    physical g d D p && free marks27 g d D p &&
    (free marks29 g d D p == !(g == 2 && d == 6)) &&
    lowerCheck (3^D) 21 (1-((2^g:Nat):Int))) = true := by decide +kernel

/-- Each row's mixed point is physically admissible at the positive ternary
representative, face-priced at M27, and its dyadic lower arm reaches +1.
Exactly the two depth-six clock-two parents become charged at M29. -/
theorem physicalShadow {g d D : Nat} {p : Profile} (mem : ((g,d,D),p) ∈ rows) :
    physical g d D p = true ∧ free marks27 g d D p = true ∧
    (free marks29 g d D p = true ↔ ¬ (g = 2 ∧ d = 6)) ∧
    ∃ k ≤ 21, visitNum (3^D) k (1-((2^g:Nat):Int)) = 3^D := by
  have z := List.all_eq_true.mp checked _ mem
  simp only [Bool.and_eq_true, beq_iff_eq] at z
  exact ⟨z.1.1.1,z.1.1.2,by rw [z.1.2]; by_cases h : g=2 <;> simp [h],by
    obtain ⟨k,bound,h⟩ := lowerCheck_sound z.2
    exact ⟨k,bound,by exact_mod_cast h⟩⟩

end CollatzConjecture.MixedFreeProfiles.Frontier
