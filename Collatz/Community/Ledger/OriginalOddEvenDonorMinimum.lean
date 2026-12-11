import Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockBarrier
import Mathlib.Data.Nat.PadicValNat

/-! # The least ordinary ancestor with an odd block and a halving tail

For each possible halving tail, stripping all factors of three gives the
unique least starting value. Every other starting value at that tail is
two modulo three. A quadratic bound reduces the search over arbitrary
clocks to a list with logarithmically many entries.
-/
namespace CollatzConjecture.OriginalOddEvenDonorMinimum

open OriginalPositiveCenterTwoBlock (word)
open OriginalPositiveCenterTwoBlockBarrier (block_iff)
open TriplingPhysicalBitHorizonWords (Route)

def mass (m X : ℕ) := 2^m*X+1
def height (m X : ℕ) := padicValNat 3 (mass m X)
def unit (m X : ℕ) := (mass m X).divMaxPow 3
def least (m X : ℕ) := 2^height m X * unit m X - 1

private theorem split (m X : ℕ) : 3^height m X * unit m X = mass m X := by
  simpa only [height,unit,Nat.mul_comm] using Nat.divMaxPow_mul_pow_padicValNat 3 (mass m X)

private theorem positive_unit (m X : ℕ) : 0<unit m X := by
  by_contra! zero
  have h := split m X
  rw [show unit m X=0 by omega,Nat.mul_zero] at h
  unfold mass at h
  omega

theorem attained {m X : ℕ} (xp : 0<X) :
    0<least m X ∧ Route (word (height m X) m) (least m X) X := by
  have vp := positive_unit m X
  have whole := split m X
  have prod : 0<2^height m X * unit m X := by positivity
  constructor
  · unfold least
    by_cases hz : height m X=0
    · rw [hz,pow_zero,one_mul] at whole ⊢
      rw [whole]
      unfold mass
      have h : 0<2^m*X := by positivity
      omega
    · have large := Nat.one_lt_pow hz (by decide : 1<(2:ℕ))
      have bound := Nat.le_mul_of_pos_right (2^height m X) vp
      omega
  · exact block_iff.mpr ⟨unit m X,vp,Nat.sub_add_cancel prod,whole⟩

/-- Every valid source with these two clocks has this exact size. The
unused factors of three are retained in its cofactor. -/
theorem source_size {n m C X : ℕ} (path : Route (word n m) C X) :
    ∃ r, height m X=n+r ∧ C+1=2^n*(3^r*unit m X) := by
  obtain ⟨v,vp,source,tail⟩ := block_iff.mp path
  have full : mass m X=3^n*v := tail.symm
  have pair := Nat.maxPowDvdDiv_base_pow_mul (p:=3) (n:=v) (by decide) vp.ne' n
  have h : height m X=multiplicity 3 v+n := by
    unfold height padicValNat
    rw [full,pair]
  refine ⟨multiplicity 3 v,by omega,?_⟩
  have cancel : v=3^(multiplicity 3 v)*unit m X := Nat.eq_of_mul_eq_mul_left
    (by positivity : 0<3^n) <| calc
      _ = mass m X := full.symm
      _ = 3^height m X*unit m X := (split m X).symm
      _ = _ := by rw [h,Nat.add_comm (multiplicity 3 v),pow_add,Nat.mul_assoc]
  exact source.trans (congrArg (2^n*·) cancel)

/-- Stripping fewer factors always gives a larger source. Such a source
has residue two modulo three, so it cannot be an admitted original donor. -/
theorem minimum {n m C X : ℕ} (path : Route (word n m) C X) :
    (n=height m X ∧ C=least m X) ∨ (least m X<C ∧ C%3=2) := by
  obtain ⟨r,hr,src⟩ := source_size path
  have vp := positive_unit m X
  have p0 : 0<2^height m X*unit m X := by positivity
  cases r with
  | zero =>
    simp only [Nat.add_zero,pow_zero,one_mul] at hr src
    exact .inl ⟨hr.symm,by unfold least;rw [hr];omega⟩
  | succ s =>
    have gap := Nat.pow_lt_pow_left (by decide : 2<3) (by omega : s+1≠0)
    have strict := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right gap vp)
      (by positivity : 0<2^n)
    have sum : 2^height m X*unit m X<C+1 := by
      rw [hr,pow_add,Nat.mul_assoc,src]
      exact strict
    have div : 3∣C+1 := by
      rw [src]
      exact ((dvd_pow_self 3 (by omega : s+1≠0)).mul_right _).mul_left _
    exact .inr ⟨by unfold least;omega,by omega⟩

/-- A square bound valid for all positive targets and all parity clocks.
The floor for the halving exponent can be much smaller for a large target. -/
theorem size_bound {n m C X : ℕ} (path : Route (word n m) C X) :
    2^m*X+1≤(C+1)^2 := by
  obtain ⟨v,vp,source,tail⟩ := block_iff.mp path
  calc
    _ = 3^n*v := tail.symm
    _ ≤ 4^n*v := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide) n)
    _ = 2^n*(C+1) := by rw [source,←Nat.mul_assoc,←Nat.mul_pow]
    _ ≤ _ := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (source ▸ Nat.le_mul_of_pos_right _ vp)

def tails (L X : ℕ) := (((L+1)^2-1)/X).log2+1

theorem in_range {n m C X L : ℕ} (xp : 0<X) (cap : C≤L) (path : Route (word n m) C X) :
    m<tails L X := by
  have size := (size_bound path).trans (Nat.pow_le_pow_left (by omega : C+1≤L+1) 2)
  have h := (Nat.le_div_iff_mul_le xp).mpr (by omega : 2^m*X≤(L+1)^2-1)
  have positive : 0<((L+1)^2-1)/X := (by positivity : 0<2^m).trans_le h
  exact Nat.lt_succ_of_le ((Nat.le_log2 positive.ne').mpr h)

/-- With admission enabled, only a least candidate of residue one modulo
nine is eligible. With it disabled, every positive candidate is eligible. -/
def accepts (admission : Bool) (L X : ℕ) : Bool :=
  (List.range (tails L X)).any fun m =>
    decide (least m X≤L ∧ (admission=true → least m X%9=1))

theorem accepts_iff (admission : Bool) (L : ℕ) {X : ℕ} (xp : 0<X) :
    accepts admission L X=true ↔
      ∃ C>0, C≤L ∧ (admission=true → C%9=1) ∧ ∃ n m, Route (word n m) C X := by
  simp only [accepts,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨m,_,small,adm⟩
    exact ⟨_,(attained (m:=m) xp).1,small,adm,_,_,(attained (m:=m) xp).2⟩
  · rintro ⟨C,_,cap,adm,n,m,path⟩
    refine ⟨m,in_range xp cap path,?_⟩
    rcases minimum path with ⟨_,rfl⟩|⟨small,remainder⟩
    · exact ⟨cap,adm⟩
    · exact ⟨small.le.trans cap,fun required => by have := adm required;omega⟩

#print axioms minimum
#print axioms in_range
#print axioms accepts_iff
end CollatzConjecture.OriginalOddEvenDonorMinimum
