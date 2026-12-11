import Collatz.Community.Ledger.HeightTwoPopulationTrajectory
import Collatz.Community.Ledger.HeightTwoLargeBook
import Collatz.Community.Ledger.HeightTwoLargeWall
namespace CollatzConjecture.HeightTwoPopulationGrid
open HeightTwoPopulationTrajectory
set_option maxHeartbeats 2400000
def grade (t : ℕ) := 71+54*t
def scale (t : ℕ) := 2^(a (grade t)-7)
def origin (t : ℕ) := (2^(a (grade t))-1024)/1152
def address (t w : ℕ) := origin t+scale t*w
def source (t w : ℕ) := B (grade t) (1+9*w)
def difference (t r : ℕ) := (r+2187-origin t%2187)%2187
def pick (t r : ℕ) := (1094^(a (grade t)-7)*difference t r)%2187
def blocks (t : ℕ) := limit (grade t)/19683

theorem old_base (t : ℕ) : source t 0=HeightTwoLargeWall.source (11*t) := by
  have eq : a (grade t)=HeightTwoLargeWall.exponent (11*t) := by unfold a grade HeightTwoLargeWall.exponent;omega
  simp [source,B,HeightTwoLargeWall.source,eq]

theorem clock (t : ℕ) : 2^(a (grade t))=128*scale t := by
  unfold scale
  rw [show (128:ℕ)=2^7 by decide,←pow_add]
  congr 1;unfold a grade;omega

theorem base (t : ℕ) : 2^(a (grade t))=1024+1152*origin t ∧ origin t%9=8 := by
  have rel:=old_base t
  have res:=(HeightTwoLargeWall.residues (11*t)).1
  rw [←rel] at res
  change (2^(a (grade t))*(1+9*0)-78)%10368=10162 at res
  unfold origin;omega

theorem position (t w : ℕ) : source t w=946+1152*address t w := by
  have O:=(base t).1
  have S:=clock t
  have shift : 2^(a (grade t))*(1+9*w)=2^(a (grade t))+1152*(scale t*w) := by rw [S];ring
  unfold source B address;rw [shift];omega

theorem old_rows (t w : ℕ) : source t w%147456=65458 ∧ source t w%589824≠128971 := by
  have rel:=old_base t
  have baseRow:=(HeightTwoLargeWall.residues (11*t)).2.1
  rw [←rel] at baseRow
  have div : 16384∣(2:ℕ)^(a (grade t)) := pow_dvd_pow 2 (show 14 ≤ a (grade t) by unfold a grade;omega)
  obtain ⟨v,e⟩:=div
  have step : 2^(a (grade t))*(1+9*w)=2^(a (grade t))+147456*(v*w) := by rw [e];ring
  have b:=(base t).1
  change (2^(a (grade t))*(1+9*0)-78)%147456=65458 at baseRow
  unfold source B;rw [step];omega

theorem not_power (t w e : ℕ) : source t w+12≠2^e := by
  rw [position]
  by_cases h : e≤1
  · have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h;omega
  have dv : 4∣(2:ℕ)^e := pow_dvd_pow 2 (show 2 ≤ e by omega)
  omega

theorem primary (t i : ℕ) : HeightTwoLargeBook.accepted (address t (9*i))=true := by
  apply List.any_eq_true.mpr
  refine ⟨HeightTwoLargeBook.primary,HeightTwoLargeBook.primary_mem,decide_eq_true ?_⟩
  change (origin t+scale t*(9*i))%9=8
  have p:=(base t).2
  rw [show scale t*(9*i)=9*(scale t*i) by ring];omega

theorem permutes (t r : ℕ) (small : r<2187) : address t (pick t r)%2187=r := by
  let h:=a (grade t)-7
  have per : 2*1094 ≡ 1 [MOD 2187] := by decide +kernel
  have unit : scale t*1094^h ≡ 1 [MOD 2187] := by
    have hp:=per.pow h
    rw [mul_pow,one_pow] at hp
    exact hp
  have eq : scale t*pick t r ≡ difference t r [MOD 2187] := calc
    scale t*pick t r ≡ scale t*(1094^h*difference t r) [MOD 2187] := (Nat.mod_modEq ..).mul_left _
    _ = (scale t*1094^h)*difference t r := by ring
    _ ≡ 1*difference t r [MOD 2187] := unit.mul_right _
    _ = difference t r := one_mul _
  have addr : address t (pick t r)%2187=(origin t+difference t r)%2187 := eq.add_left _
  rw [addr];unfold difference;omega

def slot (t r j : ℕ) := pick t r+2187*j

theorem mod_slot (t r j : ℕ) (small : r<2187) : address t (slot t r j)%2187=r := by
  have p:=permutes t r small
  unfold address slot at *
  rw [show scale t*(pick t r+2187*j)=scale t*pick t r+2187*(scale t*j) by ring]
  omega

theorem slot_bound {t j : ℕ} (r : ℕ) (h : j < blocks t) : 1+9*slot t r j ≤ limit (grade t) := by
  have m : pick t r<2187 := Nat.mod_lt _ (by decide)
  unfold blocks at h;unfold slot;omega

theorem slot_injective {t r s i j : ℕ} (hr : r<2187) (hs : s<2187)
    (eq : slot t r i=slot t s j) : r=s ∧ i=j := by
  have a:=mod_slot t r i hr
  have b:=mod_slot t s j hs
  rw [eq] at a
  have p : pick t r<2187 := Nat.mod_lt _ (by decide)
  have q : pick t s<2187 := Nat.mod_lt _ (by decide)
  unfold slot at eq;omega

theorem source_inj (t : ℕ) : Function.Injective (source t) := by
  intro i j eq
  have p:=Nat.two_pow_pos (a (grade t)-7)
  change 0 < scale t at p
  rw [position,position] at eq
  have add : address t i=address t j := by omega
  unfold address at add
  have mul : scale t*i=scale t*j := by omega
  exact Nat.eq_of_mul_eq_mul_left p mul

#print axioms position
#print axioms permutes
#print axioms slot_injective
#print axioms old_rows
end CollatzConjecture.HeightTwoPopulationGrid
