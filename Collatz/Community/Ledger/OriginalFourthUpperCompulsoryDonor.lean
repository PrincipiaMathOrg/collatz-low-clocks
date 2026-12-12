import Collatz.Community.Ledger.OriginalOrdinaryCutContact
import Collatz.Community.Ledger.OriginalTimedAffineCut
import Collatz.Community.Ledger.OriginalFourthUpperPartner
import Collatz.Community.Ledger.OriginalFourthUpperResidualBlock

/-! # A compulsory smaller ordinary donor on actual fourth-residual parents

The positive center 100685818 has one entrance from below the raw
source throughout the full height cap. Every bounded arrival and every
incoming clock uses the same smaller integer exactly 34 steps before
reaching the fourth upper state. The contact is realized by an explicit
all-odd prefix and a fixed outgoing suffix.
-/
namespace CollatzConjecture.OriginalFourthUpperCompulsoryDonor

open Function
open OriginalSinglePairReduction (upper)
open OriginalSeparatedRunHeights (Bounded)
open OriginalOrdinaryCutContact (Cut)
open OriginalFourthUpperResidualBlock (center)
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
open private check check_sound from Collatz.Community.Ledger.OriginalSeparatedRunHeights
open WidePaidDiophantine (CZRational23)
open TriplingFullHorizonResidual (Residual4)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1400

abbrev stride : ℕ := 16*3^80
private abbrev a0 : ℕ := 279052287
private abbrev a1 : ℕ := 2^34*3^62
private abbrev w0 : ℕ := 274939407026
private abbrev w1 : ℕ := 8192*(stride/3)
private abbrev r3 : ℕ := (81*center-2)/8
private abbrev d3 : ℕ := 162*3^80
private abbrev r4 : ℕ := 1529165861
private abbrev d4 : ℕ := 243*3^80
private abbrev f0 : ℕ := 4*center-1
private abbrev f1 : ℕ := 4*stride
private abbrev c0 : ℕ := 512*upper center
private abbrev c1 : ℕ := 512*(9*stride)

def parent (t : ℕ) := center+stride*t
def donor (t : ℕ) := a0+a1*t
def height (t : ℕ) := w0+w1*t

theorem of_address {P : ℕ} (bin : P%16=10) (tern : P ≡ center [MOD 3^80]) : ∃ t, P=parent t := by
  have binary : P ≡ center [MOD 16] := bin.trans (by decide)
  have both:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime 16 (3^80))).mp ⟨binary,tern⟩
  have raw : P%stride=center := Eq.trans both (Nat.mod_eq_of_lt (by decide +kernel))
  exact ⟨P/stride,by simpa only [parent,raw] using (Nat.mod_add_div P stride).symm⟩

private theorem upper_line (t : ℕ) : upper (parent t)=upper center+(9*stride)*t := by
  have pos : 0<9*center := by decide +kernel
  unfold parent upper
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

private theorem floor_line (t : ℕ) : 4*parent t-1=f0+f1*t := by
  have pos : 0<4*center := by decide +kernel
  unfold parent f0 f1;rw [Nat.mul_add,←Nat.mul_assoc];omega

private theorem cap_line (t : ℕ) : 512*upper (parent t)=c0+c1*t := by rw [upper_line];unfold c0 c1;ring

private theorem three (t : ℕ) : T^[3] (upper (parent t))=r3+d3*t := by
  rw [upper_line];exact lift_at (u:=18*3^80) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem four (t : ℕ) : T^[4] (upper (parent t))=r4+d4*t := by
  rw [upper_line];exact lift_at (u:=9*3^80) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem prices (t : ℕ) : parent t<donor t ∧ donor t<4*parent t-1 ∧
    3^18*donor t+384143689=2^30*parent t ∧ 3*height t=8192*parent t+22 ∧
      height t<304*upper (parent t) := by
  rw [floor_line,upper_line]
  unfold parent donor height
  refine ⟨Nat.add_lt_add_of_lt_of_le (by decide +kernel) (Nat.mul_le_mul_right t (by decide +kernel)),
    Nat.add_lt_add_of_lt_of_le (by decide +kernel) (Nat.mul_le_mul_right t (by decide +kernel)),?_,?_,?_⟩
  · have c : 3^18*a0+384143689=2^30*center := by decide +kernel
    have s : 3^18*a1=2^30*stride := by decide +kernel
    linear_combination c+t*s
  · have c : 3*w0=8192*center+22 := by decide +kernel
    have s : 3*w1=8192*stride := by decide +kernel
    linear_combination c+t*s
  · have c : w0<304*upper center := by decide +kernel
    have s : w1 ≤ 304*(9*stride) := by decide +kernel
    linear_combination Nat.add_lt_add_of_lt_of_le c (Nat.mul_le_mul_right t s)

theorem arrives (t : ℕ) : T^[34] (donor t)=T^[4] (upper (parent t)) := by
  rw [four]
  exact lift_at (u:=3^62) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem high (t : ℕ) : T^[17] (donor t)=height t :=
  lift_at (u:=a1/2^17) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

theorem bounded (t : ℕ) : Bounded (donor t) 34 (height t) :=
  check_sound (by decide +kernel : check w0 w1 34 a0 a1=true) t

private theorem tree : OriginalTimedAffineCut.inspect f0 f1 c0 c1 a0 a1 34 131 0 r4 d4=true := by decide +kernel

theorem cut (t : ℕ) : Cut (upper (parent t)) (donor t) (4*parent t-1) (512*upper (parent t)) 3 33 where
  header := by
    rw [cap_line,upper_line]
    exact check_sound (by decide +kernel : check c0 c1 4 (upper center) (9*stride)=true) t
  suffix := by
    have h:=(prices t).2.2.2.2
    exact fun i le=>(bounded t i le).trans (h.le.trans (Nat.mul_le_mul_right _ (by decide : 304 ≤ 512)))
  arrives := arrives t
  different := by
    have pen : T^[33] (donor t)=2*r4+(2*d4)*t :=
      lift_at (u:=a1/2^33) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
    rw [pen,three]
    exact (Nat.add_lt_add_of_lt_of_le (by decide +kernel : r3<2*r4)
      (Nat.mul_le_mul_right t (by decide +kernel : d3 ≤ 2*d4))).ne'
  forced := by
    intro y j small cap hit
    rw [floor_line] at small
    rw [cap_line] at cap
    rw [four] at hit
    exact OriginalTimedAffineCut.sound tree small cap hit

/-- On this ternary class the compulsory donor is a multiple of three,
and its double already exceeds the raw source. Its earlier ordinary
ancestors cannot furnish another eligible start. -/
theorem intrinsic (t : ℕ) : 3∣donor t ∧ 4*parent t-1 ≤ 2*donor t := by
  have first : 3∣a0+a1*t := dvd_add (by decide +kernel) ((by decide +kernel : 3∣a1).mul_right t)
  refine ⟨first,?_⟩
  rw [floor_line]
  dsimp only [donor]
  have c : f0 ≤ 2*a0 := by decide +kernel
  have s : f1 ≤ 2*a1 := by decide +kernel
  linear_combination Nat.add_le_add c (Nat.mul_le_mul_right t s)

/-- There is exactly one smaller start, one incoming clock and one upper
clock. The incoming clock was unrestricted in the hypotheses. -/
theorem unique {t y j s : ℕ} (small : y<4*parent t-1)
    (cap : Bounded y j (512*upper (parent t))) (scope : s ≤ 4) :
    T^[j] y=T^[s] (upper (parent t)) ↔ y=donor t ∧ s=4 ∧ j=34 :=
  (cut t).unique (intrinsic t).1 (intrinsic t).2 small cap scope

theorem no_direct {t j s : ℕ} (cap : Bounded (parent t) j (512*upper (parent t))) (scope : s ≤ 4) :
    T^[j] (parent t)≠T^[s] (upper (parent t)) := by
  intro hit
  have order:=(prices t).1
  exact order.ne ((unique (order.trans (prices t).2.1) cap scope).mp hit).1

/-- A bounded meeting of the *original* two orbits through upper clock
four is equivalent to the original lower orbit reaching the one smaller
donor. This equality holds for all incoming clocks. -/
theorem direct (t : ℕ) :
    (∃ j s, s ≤ 4 ∧ Bounded (parent t) j (512*upper (parent t)) ∧ T^[j] (parent t)=T^[s] (upper (parent t))) ↔
    ∃ i, Bounded (parent t) i (512*upper (parent t)) ∧ T^[i] (parent t)=donor t :=
  (cut t).reaches ((prices t).1.trans (prices t).2.1)

def Admits (t s L : ℕ) : Prop := ∃ y j, 0<y ∧ y<4*parent t-1 ∧ Bounded y j L ∧ T^[j] y=T^[s] (upper (parent t))

theorem sharp (t L : ℕ) : Admits t 4 L ↔ height t ≤ L := by
  constructor
  · rintro ⟨y,j,_,sm,cap,hit⟩
    by_cases small : L ≤ 512*upper (parent t)
    · obtain ⟨i,time,forced⟩:=(cut t).forced sm (fun z le=>(cap z le).trans small) hit
      have peak : T^[17+i] y=height t := by rw [iterate_add_apply,forced,high]
      exact peak ▸ cap (17+i) (by omega)
    · have ph:=(prices t).2.2.2.2
      omega
  · intro enough
    exact ⟨donor t,34,(Nat.zero_le _).trans_lt (prices t).1,(prices t).2.1,
      fun i le=>(bounded t i le).trans enough,arrives t⟩

/-- The compulsory donor and minimax apply to actual fourth-residual
parents with arbitrarily long independent separation of their original
arms. The three earlier affine-child equations all fail on these inputs. -/
theorem cofinal (cz : CZRational23) (H L : ℕ) : ∃ t, L<parent t ∧
    OriginalTransientUpperCycleTerminal.Node H (parent t) ∧ Residual4 (parent t) ∧
    (∀ C, ¬OriginalDisjointCycleChart.Edge (parent t) C ∧ ¬OriginalRepeatingMeetingChart.Edge (parent t) C ∧
      ¬OriginalTransientUpperCycleChart.Edge (parent t) C) ∧
    Cut (upper (parent t)) (donor t) (4*parent t-1) (512*upper (parent t)) 3 33 := by
  obtain ⟨P,big,near,site,res⟩:=OriginalFourthUpperResidualBlock.cofinal cz H L
  have ph:=site.profile
  obtain ⟨t,rfl⟩:=of_address (by omega : P%16=10) near
  exact ⟨t,big,site,res,OriginalFourthUpperResidualBlock.no_edges
    (near.of_dvd (pow_dvd_pow 3 (by decide : 19 ≤ 80))),cut t⟩

#print axioms unique
#print axioms no_direct
#print axioms cut
#print axioms direct
#print axioms sharp
#print axioms cofinal
end CollatzConjecture.OriginalFourthUpperCompulsoryDonor
