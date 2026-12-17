import Collatz.Community.Ledger.WideTotal
import Collatz.Community.Ledger.BinCoverage
import Collatz.Community.Ledger.ContactCore

namespace CollatzConjecture.ReferenceMinimum

open RiseShadow

/-- State at the end of the projected word over the reference base 1039. -/
def ref (w : List Bool) : ℕ := 1040*2^w.count false - 1 - RiseShadow.dist w

/-- A lower bound on total doubles for all reference tails with r odd steps. -/
def Lower (r b : ℕ) : Prop :=
  ∀ (w t : List Bool) (y : ℕ), Valid w → Run (ref w) t y → t.count true = r →
    b ≤ w.count false + t.count false

theorem ref_spec {w : List Bool} (hw : Valid w) :
    0 < ref w ∧ ref w + 1 + RiseShadow.dist w = 2^w.count false * 1040 := by
  have := hw.bound
  unfold ref
  omega

/-- Even ignoring the endpoint contribution beyond one, the balance
inequality bounds the reference gain by 1040. -/
theorem no_price {w t : List Bool} {y : ℕ} (hw : Valid w) (path : Run (ref w) t y) :
    ¬ 5308443 * 2^(t.count true + (w.count false + t.count false)) ≤ 4 * 3^t.count true := by
  have start : ref w + 1 ≤ 2^w.count false * 1040 := by
    have := (ref_spec hw).2
    omega
  have bound : 3^t.count true ≤ 2^(t.count true + (w.count false + t.count false)) * 1040 := by
    calc
      _ ≤ 3^t.count true * (y+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2^t.length * (ref w + 1) := (RisePrice.balance path).1
      _ ≤ 2^t.length * (2^w.count false * 1040) := Nat.mul_le_mul_left _ start
      _ = _ := by
        rw [← mul_assoc, ← pow_add, ← List.count_false_add_count_true t,
          show t.count false + t.count true + w.count false =
            t.count true + (w.count false + t.count false) by omega]
  have := Nat.two_pow_pos (t.count true + (w.count false + t.count false))
  omega

/-- A longer run has a prefix at the prescribed odd count. -/
theorem Lower.mono {r s b : ℕ} (lower : Lower r b) (hrs : r ≤ s) : Lower s b := by
  intro w t y hw path cnt
  obtain ⟨p,u,x,rfl,hp,pre,_⟩ := RiseCount.split_run path (hrs.trans cnt.ge)
  have := lower w p x hw pre hp
  rw [List.count_append]
  omega

#print axioms ref_spec
#print axioms no_price
#print axioms Lower.mono

end CollatzConjecture.ReferenceMinimum

namespace CollatzConjecture.ReferenceBest

open RiseShadow ReferenceMinimum

/-- Attainable total number of doubles for an exact odd count in the tail. -/
def Realized (r b : ℕ) : Prop :=
  ∃ (w t : List Bool) (y : ℕ), Valid w ∧ Run (ref w) t y ∧ t.count true = r ∧
    w.count false + t.count false = b

/-- When an inverse odd step would land on a multiple of three,
two extra doubles immediately before it change the endpoint y to 4y+1. -/
private theorem odd_unit {z x : ℕ} {t : List Bool} (p : Run z t x) (hx : x % 3 = 2) :
    ∃ u y, Run z u y ∧ u.count true = t.count true + 1 ∧
      u.count false ≤ t.count false + 2 ∧ y % 3 ≠ 0 := by
  let y := (2*x-1)/3
  have e : 2*x+2 = 3*(y+1) := by unfold y; omega
  by_cases bad : y % 3 = 0
  · exact ⟨_,4*y+1,p.double.double.inverseOdd (by omega),by simp,by simp,by omega⟩
  · exact ⟨_,y,p.inverseOdd e,by simp,by simp,bad⟩

/-- At a unit, at most one initial doubling makes an odd step legal. -/
private theorem next_unit {z x : ℕ} {t : List Bool} (p : Run z t x) (hx : x % 3 ≠ 0) :
    ∃ u y, Run z u y ∧ u.count true = t.count true + 1 ∧
      u.count false ≤ t.count false + 3 ∧ y % 3 ≠ 0 := by
  by_cases ready : x % 3 = 2
  · obtain ⟨u,y,path,cnt,dbl,unit⟩ := odd_unit p ready
    exact ⟨u,y,path,cnt,by omega,unit⟩
  · obtain ⟨u,y,path,cnt,dbl,unit⟩ := odd_unit p.double (by omega)
    simp at cnt dbl
    exact ⟨u,y,path,cnt,by omega,unit⟩

private theorem build (r : ℕ) :
    ∃ t y, Run (ref []) t y ∧ t.count true = r ∧ t.count false ≤ 3*r ∧ y % 3 ≠ 0 := by
  induction r with
  | zero => exact ⟨[],ref [],.nil,rfl,by simp,by decide⟩
  | succ r ih =>
    obtain ⟨t,x,p,cnt,dbl,unit⟩ := ih
    obtain ⟨u,y,path,cnt',dbl',unit'⟩ := next_unit p unit
    exact ⟨u,y,path,by omega,by omega,unit'⟩

theorem exists_realized (r : ℕ) : ∃ b, Realized r b := by
  obtain ⟨t,y,path,cnt,_,_⟩ := build r
  exact ⟨t.count false,[],t,y,.nil,path,cnt,by simp⟩

open Classical in
noncomputable def best (r : ℕ) := Nat.find (exists_realized r)

theorem realized (r : ℕ) : Realized r (best r) := by
  classical
  exact Nat.find_spec (exists_realized r)

theorem lower (r : ℕ) : Lower r (best r) := by
  classical
  intro w t y hw p cnt
  exact Nat.find_min' (exists_realized r) ⟨w,t,y,hw,p,cnt,rfl⟩

theorem monotone : Monotone best := by
  intro r s hrs
  obtain ⟨w,t,y,hw,p,cnt,dbl⟩ := realized s
  exact ((lower r).mono hrs w t y hw p cnt).trans_eq dbl

theorem best_le (r : ℕ) : best r ≤ 3*r := by
  obtain ⟨t,y,p,cnt,dbl,_⟩ := build r
  have h := lower r [] t y .nil p cnt
  simp at h
  exact h.trans dbl

@[simp] theorem best_zero : best 0 = 0 := Nat.eq_zero_of_le_zero (best_le 0)

/-- If a nonempty odd tail gets stuck, repair its last odd step
and add one double before the next odd step. Trailing doubles can be dropped. -/
private theorem extend {z x : ℕ} {t : List Bool} (path : Run z t x) (pos : 0 < t.count true) :
    ∃ u y, Run z u y ∧ u.count true = t.count true + 1 ∧
      u.count false ≤ t.count false + 3 := by
  induction path with
  | nil => simp at pos
  | double _ ih =>
    obtain ⟨u,y,p,cnt,dbl⟩ := ih (by simpa using pos)
    exact ⟨u,y,p,by simpa using cnt,by simp; omega⟩
  | @inverseOdd t x y p edge _ =>
    by_cases bad : y % 3 = 0
    · have e : 2*(2*(2*x))+2 = 3*((4*y+1)+1) := by omega
      have last : 2*(2*(4*y+1))+2 = 3*((4*(4*y+1)-1)/3+1) := by omega
      exact ⟨_,_,(p.double.double.inverseOdd e).double.inverseOdd last,by simp,by simp⟩
    · obtain ⟨u,a,run,cnt,dbl,_⟩ := next_unit (p.inverseOdd edge) bad
      exact ⟨u,a,run,cnt,dbl⟩

theorem jump (r : ℕ) : best (r+1) ≤ best r + 3 := by
  by_cases zero : r = 0
  · subst r
    simpa using best_le 1
  obtain ⟨w,t,x,hw,p,cnt,dbl⟩ := realized r
  obtain ⟨u,y,run,cnt',dbl'⟩ := extend p (by omega)
  have := lower (r+1) w u y hw run (by omega)
  omega

#print axioms realized
#print axioms lower
#print axioms monotone
#print axioms best_zero
#print axioms jump

end CollatzConjecture.ReferenceBest

/-!
# Transporting an inverse tail to a congruent starting value

Each inverse odd step consumes one power of three from the congruence.
Doubling preserves the full remaining modulus.
-/

namespace CollatzConjecture.ReferenceTail

open RiseShadow

/-- Extra ternary digits of the start give the same number of
congruent digits at the endpoint. -/
theorem transport_mod {x x' y k : ℕ} {t : List Bool} (path : Run x t y)
    (congr : x ≡ x' [MOD 3^(t.count true + k)]) :
    ∃ y', Run x' t y' ∧ y ≡ y' [MOD 3^k] := by
  induction path generalizing k with
  | nil => exact ⟨x', .nil, by simpa using congr⟩
  | @double w z _ ih =>
    obtain ⟨z', p, hz⟩ := ih (k := k) (by simpa using congr)
    exact ⟨2*z', .double p, hz.mul_left 2⟩
  | @inverseOdd w z y _ edge ih =>
    have hc : x ≡ x' [MOD 3^(w.count true + (k+1))] := by
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using congr
    obtain ⟨z', p, hz⟩ := ih hc
    have h := (hz.mul_left 2).add_right 2
    rw [edge, pow_succ'] at h
    have div : 3 ∣ 2*z'+2 := (h.dvd_iff (dvd_mul_right _ _)).mp (dvd_mul_right _ _)
    obtain ⟨y', edge'⟩ : ∃ y' : ℕ, 2*z'+2 = 3*(y'+1) := by
      exact ⟨(2*z'+2)/3 - 1, by omega⟩
    rw [edge'] at h
    exact ⟨y', .inverseOdd p edge',
      Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) h)⟩

/-- A legal inverse word is legal on the entire residue class modulo
three raised to the number of inverse odd steps. -/
theorem transport {x x' y : ℕ} {t : List Bool} (path : Run x t y)
    (congr : x ≡ x' [MOD 3^t.count true]) : ∃ y', Run x' t y' := by
  obtain ⟨y', p, _⟩ := transport_mod (k := 0) path congr
  exact ⟨y', p⟩

#print axioms transport_mod
#print axioms transport

end CollatzConjecture.ReferenceTail

/-!
# Excluding paid tails from the reference residue

The projected front ends in the same residue class as its counterpart
over 1039. A tail with at most r odd letters would transport in full
and contradict the reference price bound. A longer tail transports
through its rth odd letter and inherits the lower bound on doubles.
-/

namespace CollatzConjecture.ReferenceExclude

open RiseShadow ReferenceMinimum

/-- Deterministic exclusion for any rise height and any reference lower bound. -/
theorem «exclude» {m mq q x y r b : ℕ} {w t : List Bool}
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (head : w.head? ≠ some true)
    (count : w.count true = q) (front : Run mq w x) (tail : Run x t y)
    (same : m ≡ 1039 [MOD 3^r]) (lower : Lower r b)
    (fee : 5308443*2^(t.count true + (w.count false+t.count false)) ≤ 4*3^t.count true) :
    r < t.count true ∧ b ≤ w.count false+t.count false := by
  obtain ⟨hw, hx⟩ := (transfer_cleared (m := m) head (by rw [count]; exact rise)).mp front
  have residue : x ≡ ref w [MOD 3^r] := by
    apply Nat.ModEq.add_right_cancel' 1
    apply Nat.ModEq.add_right_cancel' (RiseShadow.dist w)
    rw [hx, (ref_spec hw).2]
    exact (same.add_right 1).mul_left _
  have long : r < t.count true := by
    by_contra! short
    obtain ⟨z, path⟩ := ReferenceTail.transport tail (residue.of_dvd (Nat.pow_dvd_pow 3 short))
    exact no_price hw path fee
  refine ⟨long, ?_⟩
  obtain ⟨p, u, z, rfl, cnt, pre, _⟩ := RiseCount.split_run tail long.le
  obtain ⟨v, path⟩ := ReferenceTail.transport (x' := ref w) pre (by rw [cnt]; exact residue)
  have bound := lower w p v hw path cnt
  rw [List.count_append]
  omega

#print axioms ReferenceExclude.exclude

end CollatzConjecture.ReferenceExclude

/-!
# A single congruence excludes all cheaper meetings on the rise

A positive path agreeing with the reference base modulo 3^r can pay
only after r excess odd steps and after incurring the reference lower
bound on doubles. This holds simultaneously over all clocks and heights.
-/
namespace CollatzConjecture.ReferenceActual
open ReferenceMinimum RiseShadow SparseCylinderFitsCount
open Function

def Meeting (k q j y mq : ℕ) : Prop :=
  2^q*(mq+1)=3^q*(972*k+68) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j] y = mq

theorem necessary {N k r b q j y mq : ℕ} (fit : Fits N k)
    (same : 972*k+67 ≡ 1039 [MOD 3^r]) (lower : Lower r b)
    (hit : Meeting k q j y mq) (cap : 2*(shortcutOddCount j y-q) ≤ 3*(N+5)) :
    q+r < shortcutOddCount j y ∧
      5308443*2^(shortcutOddCount j y-q+b) ≤ 4*3^(shortcutOddCount j y-q) := by
  obtain ⟨rise,_,cash,eq⟩ := hit
  have rise' : 2^q*(mq+1)=3^q*(972*k+67+1) := rise
  have pay : 5308443*y ≤ 4*(972*k+67)+2 := by omega
  obtain ⟨height,hu,_⟩ := RiseCount.data fit
  obtain ⟨v,path,odds⟩ := RiseCount.reversePath j y
  rw [eq] at path
  have pos := (ReferencePrice.fits height hu rise' path pay (by omega)).1
  have fee := (ReferencePrice.excessPrice (r := shortcutOddCount j y-q)
    height hu rise' path (by omega) cap (by omega)).mp pay
  obtain ⟨q',mq',x,w,t,_,rise2,head,cnt,front,tail,tc,dc⟩ :=
    ReferenceCancel.cancel rise' path pos
  have eqt : t.count true = shortcutOddCount j y-q := by omega
  have ft : 5308443*2^(t.count true+(w.count false+t.count false)) ≤
      4*3^t.count true := by rw [eqt,dc]; exact fee
  have prev := ReferenceExclude.exclude rise2 head cnt front tail same lower ft
  refine ⟨by omega, le_trans ?_ fee⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem past {N k r b q j y mq L : ℕ} (fit : Fits N k)
    (same : 972*k+67 ≡ 1039 [MOD 3^r]) (lower : Lower r b)
    (limit : 2*L ≤ 3*(N+5)) (expensive : 4*3^L < 5308443*2^(L+b))
    (hit : Meeting k q j y mq) : q+L < shortcutOddCount j y := by
  by_contra! tooSoon
  let E := shortcutOddCount j y-q
  obtain ⟨_,cost⟩ := necessary fit same lower hit (by omega)
  have e : E ≤ L := by unfold E; omega
  have cheaper : 5308443*2^(L+b) ≤ 4*3^L := by
    calc
      _ = 5308443*2^(E+b)*2^(L-E) := by
        rw [mul_assoc,← pow_add,show E+b+(L-E)=L+b by omega]
      _ ≤ 4*3^E*3^(L-E) := Nat.mul_le_mul cost (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le e]
  exact expensive.not_ge cheaper

#print axioms necessary
#print axioms past
end CollatzConjecture.ReferenceActual

/-!
# A common least excess among successful buyers

Choose the least excess over all permitted heights and all clocks for
each buyer. The reference price bound puts every chosen excess in
(L, I], so one value occurs for at least R distinct buyers.
-/

namespace CollatzConjecture.ReferenceShared

open ReferenceActual SparseCylinderFitsCount

/-- Some paid meeting on the permitted rise has excess e. -/
def Visit (N k e : ℕ) : Prop :=
  ∃ q j y mq, q ≤ 4*N+102 ∧ Meeting k q j y mq ∧ shortcutOddCount j y = q+e

/-- Minimality is over the entire rise and all clocks. -/
def First (N k e : ℕ) : Prop :=
  Visit N k e ∧ ∀ f, Visit N k f → e ≤ f

theorem shared {N r b L I R : ℕ} {U : Finset ℕ}
    (fit : ∀ k ∈ U, Fits N k)
    (same : ∀ k ∈ U, 972*k+67 ≡ 1039 [MOD 3^r])
    (lower : ReferenceMinimum.Lower r b)
    (limit : 2*L ≤ 3*(N+5)) (expensive : 4*3^L < 5308443*2^(L+b))
    (success : ∀ k ∈ U, ∃ e ≤ I, Visit N k e)
    (size : (I-L)*R ≤ U.card) (gap : L < I) :
    ∃ e, L < e ∧ e ≤ I ∧ ∃ V ⊆ U, R ≤ V.card ∧ ∀ k ∈ V, First N k e := by
  classical
  have least : ∀ k ∈ U, ∃ e, First N k e ∧ e ∈ Finset.Ioc L I := by
    intro k hk
    obtain ⟨i, hi, vi⟩ := success k hk
    have ex : ∃ e, Visit N k e := ⟨i, vi⟩
    refine ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩,
      Finset.mem_Ioc.mpr ⟨?_, (Nat.find_min' ex vi).trans hi⟩⟩
    obtain ⟨q, j, y, mq, _, hit, eq⟩ := Nat.find_spec ex
    have h := past (fit k hk) (same k hk) lower limit expensive hit
    rw [eq] at h
    exact Nat.lt_of_add_lt_add_left h
  choose! key first maps using least
  have ne : (Finset.Ioc L I).Nonempty := ⟨I, Finset.mem_Ioc.mpr ⟨gap, le_rfl⟩⟩
  have enough : (Finset.Ioc L I).card * R ≤ U.card := by rwa [Nat.card_Ioc]
  obtain ⟨e, he, many⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to maps ne enough
  obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp he
  refine ⟨e, lo, hi, U.filter (fun k => key k = e), Finset.filter_subset _ _, many, ?_⟩
  intro k hk
  obtain ⟨hu, eq⟩ := Finset.mem_filter.mp hk
  rw [← eq]
  exact first k hu

#print axioms shared

end CollatzConjecture.ReferenceShared

namespace CollatzConjecture.ReferenceData
open RiseShadow FitsShiftedInverse ReferenceMinimum

def adjust (w t : List Bool) : ℕ := 2^t.length * RiseShadow.dist w + shift t

def Hit (N u : ℕ) (w t : List Bool) : Prop :=
  2^(4*N+102+(w.count false+t.length))*u ≡ adjust w t [MOD 3^t.count true]

end CollatzConjecture.ReferenceData

namespace CollatzConjecture.ReferenceThreshold

open ReferenceBest

/-- The reference run realizing the minimum cannot pay its own price. -/
theorem diagonal (L : ℕ) : 4*3^L < 5308443*2^(L+best L) := by
  obtain ⟨w,t,y,hw,p,cnt,dbl⟩ := realized L
  have bad := ReferenceMinimum.no_price hw p
  rw [cnt,dbl] at bad
  exact lt_of_not_ge bad

/-- The first index over budget either starts at zero or exceeds
the budget by a factor of at most eight, since a jump costs at most three doubles. -/
theorem threshold (L : ℕ) :
    ∃ r, 4*3^L < 5308443*2^(L+best r) ∧
      (r=0 ∨ 5308443*2^(L+best r) ≤ 8*(4*3^L)) ∧
      ∀ i < r, 5308443*2^(L+best i) ≤ 4*3^L := by
  have ex : ∃ r, 4*3^L < 5308443*2^(L+best r) := ⟨L,diagonal L⟩
  have prev : ∀ i < Nat.find ex, 5308443*2^(L+best i) ≤ 4*3^L :=
    fun _ h => le_of_not_gt (Nat.find_min ex h)
  refine ⟨Nat.find ex,Nat.find_spec ex,?_,prev⟩
  cases eq : Nat.find ex with
  | zero => exact .inl rfl
  | succ s =>
    right
    calc
      _ ≤ 5308443*2^(L+best s+3) := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (by have := jump s; omega))
      _ = 8*(5308443*2^(L+best s)) := by rw [pow_add _ _ 3]; ring
      _ ≤ 8*(4*3^L) := Nat.mul_le_mul_left _ (prev s (by omega))

theorem sixteen_le {L r : ℕ} (hL : 200 ≤ L)
    (exceed : 4*3^L < 5308443*2^(L+best r)) : 16 ≤ r := by
  by_contra! small
  have limit : best r ≤ 45 := by have := best_le r; omega
  apply exceed.not_ge
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hL
  calc
    _ ≤ 5308443*2^(200+d+45) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 5308443*2^(200+45)*2^d := by rw [add_right_comm 200, pow_add _ _ d, mul_assoc]
    _ ≤ 4*3^200*3^d := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) d)
    _ = _ := by rw [pow_add, mul_assoc]

/-- The overshoot bound alone limits the minimum to at most L doubles. -/
theorem best_le_of_bound {L r : ℕ}
    (bound : r=0 ∨ 5308443*2^(L+best r) ≤ 8*(4*3^L)) : best r ≤ L := by
  rcases bound with rfl | bound
  · simp
  by_contra! large
  have le : 3^L ≤ 2^(L+best r) := by
    calc
      _ ≤ (2*2)^L := Nat.pow_le_pow_left (by decide) L
      _ = 2^(L+L) := by rw [mul_pow,pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.two_pow_pos (L+best r)
  omega

theorem threshold_large {L : ℕ} (hL : 200 ≤ L) :
    ∃ r, 16 ≤ r ∧ r ≤ L ∧ best r ≤ L ∧
      4*3^L < 5308443*2^(L+best r) ∧ 5308443*2^(L+best r) ≤ 8*(4*3^L) ∧
      ∀ i < r, 5308443*2^(L+best i) ≤ 4*3^L := by
  obtain ⟨r,exceed,bound,prev⟩ := threshold L
  have lo := sixteen_le hL exceed
  have hi : r ≤ L := le_of_not_gt fun h => (diagonal L).not_ge (prev L h)
  exact ⟨r,lo,hi,best_le_of_bound bound,exceed,bound.resolve_left (by omega),prev⟩

#print axioms threshold
#print axioms threshold_large

end CollatzConjecture.ReferenceThreshold

/-!
# Passing from distinct successful lift residues to a common least excess

This step uses no uniformity in the clock or the meeting height, and
does not count lifts with multiplicity.
-/
namespace CollatzConjecture.ReferenceFamilies
open ReferenceMinimum ReferenceShared SparseCylinderFitsCount Finset

theorem share {N L I r b R : ℕ} {U : Finset ℕ} (lower : Lower r b)
    (limit : 2*L ≤ 3*(N+5)) (expensive : 4*3^L < 5308443*2^(L+b))
    (gap : L < I) (size : (I-L)*R ≤ U.card)
    (success : ∀ u ∈ U, ∃ k, Fits N k ∧ k % 3^11 = 1 ∧
      972*k+68 = 2^(4*N+102)*u ∧ 972*k+67 ≡ 1039 [MOD 3^r] ∧ Visit N k I) :
    ∃ e, L < e ∧ e ≤ I ∧ ∃ V : Finset ℕ, R ≤ V.card ∧
      ∀ k ∈ V, Fits N k ∧ k % 3^11=1 ∧ First N k e := by
  classical
  choose! k hk using success
  let W := U.image k
  have inj : (U : Set ℕ).InjOn k := by
    intro u hu v hv same
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^(4*N+102))
      ((hk u hu).2.2.1.symm.trans (by rw [same];exact (hk v hv).2.2.1))
  have facts : ∀ x ∈ W, Fits N x ∧ x%3^11=1 ∧ 972*x+67 ≡ 1039 [MOD 3^r] ∧ Visit N x I := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have h := hk v hv
    exact ⟨h.1,h.2.1,h.2.2.2⟩
  obtain ⟨e,lo,hi,V,sub,card,first⟩ := shared (U := W)
    (fun x hx => (facts x hx).1) (fun x hx => (facts x hx).2.2.1)
    lower limit expensive (fun x hx => ⟨I,le_rfl,(facts x hx).2.2.2⟩)
    (size.trans_eq (card_image_of_injOn inj).symm) gap
  exact ⟨e,lo,hi,V,card,fun x hx => ⟨(facts x (sub hx)).1,(facts x (sub hx)).2.1,first x hx⟩⟩

#print axioms share
end CollatzConjecture.ReferenceFamilies

/-!
# The reference address of a successful continuation

At the end of the projected front, the actual and reference states
have the same displacement. A common legal prefix of the tail fixes
their congruence, so adding the displacement back and cancelling the
power of two recovers the original address.
-/

namespace CollatzConjecture.ReferenceData

open RiseShadow ReferenceMinimum FitsShiftedInverse

theorem run_affine {x z : ℕ} {t : List Bool} (path : Run x t z) :
    2^t.length*(x+1) = shift t + 3^t.count true*(z+1) := by
  induction path with
  | nil => simp [shift]
  | @double p v _ ih =>
    rw [List.length_append, List.length_singleton, pow_succ', mul_assoc, ih,
      shift_append, List.count_append, show [false].count true = 0 by decide,
      Nat.add_zero, List.length_singleton, show shift [false] = 1 by decide]
    ring
  | @inverseOdd p v y _ edge ih =>
    rw [List.length_append, List.length_singleton, pow_succ', mul_assoc, ih,
      shift_append, List.count_append, show [true].count true = 1 by decide,
      pow_succ, List.length_singleton, show shift [true] = 0 by decide,
      mul_assoc (3^p.count true) 3, ← edge]
    ring

theorem run_shift {x z : ℕ} {t : List Bool} (path : Run x t z) :
    2^t.length*(x+1) ≡ shift t [MOD 3^t.count true] := by
  unfold Nat.ModEq
  rw [run_affine path, Nat.add_mul_mod_self_left]

theorem hit_shift {N u x : ℕ} {w t : List Bool}
    (eq : x+1+RiseShadow.dist w = 2^w.count false*(2^(4*N+102)*u))
    (hit : Hit N u w t) :
    2^t.length*(x+1) ≡ shift t [MOD 3^t.count true] := by
  apply Nat.ModEq.add_left_cancel' (2^t.length * RiseShadow.dist w)
  rw [add_comm, ← Nat.mul_add, eq, ← mul_assoc _ _ u, ← mul_assoc _ _ u,
    ← pow_add, ← pow_add, show t.length + (w.count false + (4*N+102)) =
      4*N+102+(w.count false+t.length) by omega]
  exact hit

private theorem from_address {N u : ℕ} (up : 0 < u) (small : u < 3^(N+5))
    (addr : 2^(4*N+102)*u ≡ 1040 [MOD 3^16]) :
    ∃ k, SparseCylinderFitsCount.Fits N k ∧ k % 3^11 = 1 ∧
      972*k+68 = 2^(4*N+102)*u := by
  have scale : 2^(4*N+102)*u = 4*(2^(4*N+100)*u) := by
    rw [show 4*N+102 = 4*N+100+2 by omega, pow_add]
    ring
  rw [scale] at addr
  have h : 4*(2^(4*N+100)*u) ≡ 4*260 [MOD 3^16] := addr
  have c := Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 4 by decide).pow_left 16) h
  change (2^(4*N+100)*u) % 43046721 = 260 % 43046721 at c
  let k := (2^(4*N+100)*u)/243
  have lift : 17 + 243*k = 2^(4*N+100)*u := by unfold k; omega
  refine ⟨k, ?_, ?_, ?_⟩
  · change 2^(4*N+100) ∣ 17+243*k ∧ 2^(4*N+100) ≤ 17+243*k ∧
      17+243*k < 2^(4*N+100)*3^(N+5)
    rw [lift]
    exact ⟨dvd_mul_right _ _, Nat.le_mul_of_pos_right _ up,
      Nat.mul_lt_mul_of_pos_left small (by positivity)⟩
  · change k % 177147 = 1
    unfold k
    omega
  · rw [scale, ← lift]
    omega

/-- Every hit continuing a reference tail of depth at least 16
gives a Fits buyer with all digits through that depth prescribed. -/
theorem address {N u z : ℕ} {w t s : List Bool} (up : 0 < u)
    (small : u < 3^(N+5)) (depth : 16 ≤ t.count true) (hw : Valid w)
    (path : Run (ref w) t z) (hit : Hit N u w (t++s)) :
    ∃ k, SparseCylinderFitsCount.Fits N k ∧ k % 3^11 = 1 ∧
      972*k+68 = 2^(4*N+102)*u ∧ 972*k+67 ≡ 1039 [MOD 3^t.count true] := by
  have lt : RiseShadow.dist w < 2^w.count false*(2^(4*N+102)*u) :=
    hw.bound.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨x, eq⟩ : ∃ x, x+1+RiseShadow.dist w = 2^w.count false*(2^(4*N+102)*u) :=
    ⟨2^w.count false*(2^(4*N+102)*u) - RiseShadow.dist w - 1, by omega⟩
  have h := prefix_address (run_shift path) (hit_shift eq hit)
  have full := h.add_right (RiseShadow.dist w)
  rw [eq, (ref_spec hw).2] at full
  have addr := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left (t.count true)).pow_right (w.count false)) full
  obtain ⟨k, fit, c, rep⟩ := from_address up small (addr.of_dvd (Nat.pow_dvd_pow 3 depth))
  refine ⟨k, fit, c, rep, Nat.ModEq.add_right_cancel' 1 ?_⟩
  change 972*k+68 ≡ 1040 [MOD 3^t.count true]
  rw [rep]
  exact addr

#print axioms address

end CollatzConjecture.ReferenceData

/-!
# From a shifted congruence to a paid meeting

Lift the projected word to the rise at its own odd count. The displacement
in the congruence cancels exactly at the end of this word. Only the tail
then needs a legality check, with no upper bound on its odd count.
-/

namespace CollatzConjecture.ReferenceData

open RiseShadow ReferenceMinimum FitsShiftedInverse

private theorem prepend {w t : List Bool} {a x y : ℕ}
    (front : Run a w x) (tail : Legal t x y) : Legal (w ++ t) a y := by
  induction front generalizing t with
  | nil => exact tail
  | double _ ih =>
    rw [List.append_assoc]
    exact ih (t := false :: t) tail
  | @inverseOdd w x z _ edge ih =>
    rw [List.append_assoc]
    apply ih (t := true :: t)
    refine ⟨x/3, by omega, ?_⟩
    rw [show 2*(x/3)+1 = z by omega]
    exact tail

private theorem payment {k x y : ℕ} {w t : List Bool}
    (front : x+1+RiseShadow.dist w = 2^w.count false*(972*k+68))
    (tail : Legal t x y) (fee : 5308443*2^(w.count false+t.length) ≤ 4*3^t.count true) :
    196609*y ≤ 10+144*k := by
  have lower : 3^t.count true*(y+1) ≤ 2^t.length*(x+1) := by
    rw [affine tail]
    exact Nat.le_add_left _ _
  have bound : 3^t.count true*(5308443*(y+1)) ≤ 3^t.count true*(4*(972*k+68)) := by
    calc
      _ = 5308443*(3^t.count true*(y+1)) := by ring
      _ ≤ 5308443*(2^t.length*(x+1)) := Nat.mul_le_mul_left _ lower
      _ ≤ 5308443*(2^t.length*(2^w.count false*(972*k+68))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 5308443*2^(w.count false+t.length)*(972*k+68) := by rw [pow_add]; ring
      _ ≤ 4*3^t.count true*(972*k+68) := Nat.mul_le_mul_right _ fee
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_left bound (by positivity)
  omega

/-- A successful pair of words gives a meeting at height w.count true
and clock (w ++ t).length, with excess t.count true. -/
theorem visit {N k u : ℕ} {w t : List Bool}
    (up : 0 < u) (scale : 972*k+68 = 2^(4*N+102)*u)
    (hw : Valid w) (height : w.count true ≤ 4*N+102) (hit : Hit N u w t)
    (fee : 5308443*2^(w.count false+t.length) ≤ 4*3^t.count true) :
    ReferenceShared.Visit N k (t.count true) := by
  let v := 2^(4*N+102-w.count true)*u
  let mq := 3^w.count true*v-1
  have base : 972*k+68 = 2^w.count true*v := by
    unfold v
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le height, scale]
  have init : mq+1 = 3^w.count true*v :=
    Nat.sub_add_cancel (show 0 < 3^w.count true*v by unfold v; positivity)
  have rise : 2^w.count true*(mq+1) = 3^w.count true*(972*k+68) := by
    rw [init, base, mul_left_comm]
  have pos : 0 < mq := by
    have low : 2^w.count true*(972*k+68) ≤ 2^w.count true*(mq+1) := by
      rw [rise]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    have := Nat.le_of_mul_le_mul_left low (by positivity)
    omega
  obtain ⟨x, front, hx⟩ := hw.lift init
  have eq : x+1+RiseShadow.dist w = 2^w.count false*(972*k+68) := by
    rw [hx, base, ← List.count_false_add_count_true w, pow_add, mul_assoc]
  have shifted : 2^(4*N+102+(w.count false+t.length))*u =
      2^t.length*RiseShadow.dist w + 2^t.length*(x+1) := by
    rw [← mul_add, add_comm (RiseShadow.dist w), eq, scale, pow_add, pow_add]
    ring
  unfold Hit adjust at hit
  rw [shifted] at hit
  obtain ⟨y, tail⟩ := (congr_iff t x).mp (Nat.ModEq.add_left_cancel' _ hit)
  obtain ⟨yp, orbitEq, count⟩ := orbit (prepend front tail) pos
  exact ⟨w.count true, (w ++ t).length, y, mq, height,
    ⟨rise, yp, payment eq tail fee, orbitEq⟩, count.trans List.count_append⟩

#print axioms visit

end CollatzConjecture.ReferenceData

/-!
# Minimize once across every height, then vary the tail

All that remains in the sufficient condition is the supply of small
positive residues satisfying one terminal congruence and a price budget.
There is no earlier-clock or all-height exclusion left to check on them.
-/

namespace CollatzConjecture.ReferenceConstruct
open ReferenceData ReferenceBest ReferenceMinimum ReferenceShared
open RiseShadow SparseCylinderFitsCount

theorem record_height {w : List Bool} (hw : Valid w) : w.count true ≤ 3*w.count false := by
  by_cases h : w = []
  · simp [h]
  by_contra! bad
  have lt := RiseCode.dist_sharp hw rfl bad.le
  have pos : (1:ℝ) ≤ RiseShadow.dist w := by exact_mod_cast hw.positive h
  rw [pow_mul,←mul_pow] at lt
  have le : ((5/2 : ℝ)*(2/3)^3)^w.count false ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  exact (lt.trans_le le).not_ge pos

def Success (N I u : ℕ) (w t : List Bool) : Prop :=
  0 < u ∧ u < 3^(N+5) ∧ ∃ s : List Bool, (t++s).count true = I ∧
    Hit N u w (t++s) ∧ 5308443 * 2^(w.count false + (t++s).length) ≤ 4*3^I

def Many (N L I R : ℕ) : Prop :=
  ∃ e, L < e ∧ e ≤ I ∧ ∃ V : Finset ℕ, R ≤ V.card ∧
    ∀ k ∈ V, Fits N k ∧ k % 3^11=1 ∧ First N k e

theorem at_level {N L I R r : ℕ} {w t : List Bool} {z : ℕ} {U : Finset ℕ}
    (hw : Valid w) (run : Run (ref w) t z) (cnt : t.count true = r)
    (minimum : w.count false + t.count false = best r)
    (depth : 16 ≤ r) (small : best r ≤ L) (height : 3*L ≤ 4*N+102)
    (limit : 2*L ≤ 3*(N+5)) (expensive : 4*3^L < 5308443*2^(L+best r))
    (gap : L < I) (size : (I-L)*R ≤ U.card)
    (hits : ∀ u ∈ U, Success N I u w t) : Many N L I R := by
  apply ReferenceFamilies.share (lower r) limit expensive gap size
  intro u hu
  obtain ⟨pos,lt,s,odd,hit,fee⟩ := hits u hu
  obtain ⟨k,fit,addr,rep,same⟩ := address pos lt (by omega) hw run hit
  have bound := record_height hw
  rw [cnt] at same
  rw [← odd] at fee
  exact ⟨k,fit,addr,rep,same,odd ▸ visit pos rep hw (by omega) hit fee⟩

theorem choose {N L I : ℕ} (large : 200 ≤ L) (height : 3*L ≤ 4*N+102)
    (limit : 2*L ≤ 3*(N+5)) (gap : L < I) :
    ∃ (r : ℕ) (w t : List Bool) (z : ℕ), 16 ≤ r ∧ r ≤ L ∧
      Valid w ∧ Run (ref w) t z ∧ t.count true = r ∧
      w.count false+t.count false = best r ∧
      4*3^L < 5308443*2^(L+best r) ∧ 5308443*2^(L+best r) ≤ 8*(4*3^L) ∧
      (∀ i < r, 5308443*2^(L+best i) ≤ 4*3^L) ∧
      ∀ R (U : Finset ℕ), (I-L)*R ≤ U.card →
        (∀ u ∈ U, Success N I u w t) → Many N L I R := by
  obtain ⟨r,lo,hi,small,expensive,cost,prev⟩ := ReferenceThreshold.threshold_large large
  obtain ⟨w,t,z,hw,run,cnt,dbl⟩ := realized r
  exact ⟨r,w,t,z,lo,hi,hw,run,cnt,dbl,expensive,cost,prev,
    fun _ _ => at_level hw run cnt dbl lo small height limit expensive gap⟩

#print axioms record_height
#print axioms at_level
#print axioms choose
end CollatzConjecture.ReferenceConstruct

/-!
# Spare steps and payment past the reference threshold

The overshoot controls the minimum double count. A lower bound on its
excess over the logarithmic slope then gives room for J more odd steps.
Separately, fourteen extra steps pay for a factor eight and five doubles.
-/

namespace CollatzConjecture.ReferenceSpare

open CrossLog ReferenceBest

variable {M L I r J : ℕ} {X : ℝ}

theorem slope : beta < 24 * lam / 61 := by
  have hl : lam < 1.6 := by
    rw [lam, div_lt_iff₀ (Real.log_pos (by norm_num))]
    linarith only [Real.log_three_lt_d9, Real.log_two_gt_d9]
  unfold beta
  linarith only [hl]

theorem minimum_le (overshoot : 5308443 * 2^(L + best r) ≤ 8 * (4 * 3^L)) :
    (best r:ℝ) ≤ beta * L := by
  have small : (2:ℕ)^(L + best r) ≤ 3^L := by omega
  have real : (2:ℝ)^(L + best r) ≤ 3^L := by exact_mod_cast small
  have h := Real.log_le_log (by positivity) real
  rw [Real.log_pow, Real.log_pow, Nat.cast_add] at h
  have lim : (L:ℝ) + best r ≤ lam * L := by
    rw [lam, div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num))]
    linarith only [h]
  unfold beta
  linarith only [lim]

theorem spare (overshoot : 5308443 * 2^(L + best r) ≤ 8 * (4 * 3^L))
    (hLI : L ≤ I) (size : 24 * lam * (J:ℝ) ≤ X)
    (drift : X / 61 < (best r:ℝ) - beta * r) : r + J ≤ I := by
  have hb : 0 < beta := by
    rw [beta, lam, sub_pos, one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have bias := mul_le_mul_of_nonneg_right slope.le (Nat.cast_nonneg (α := ℝ) J)
  have strict : beta * ((r + J:ℕ):ℝ) < beta * L := by
    rw [Nat.cast_add]
    linarith only [bias, size, drift, minimum_le overshoot]
  have room : r + J < L := by exact_mod_cast (lt_of_mul_lt_mul_left strict hb.le)
  exact room.le.trans hLI

theorem gain_of_gap (gap : L + 14 ≤ I)
    (overshoot : 5308443 * 2^(L + best r) ≤ 8 * (4 * 3^L)) :
    5308443 * 2^(I + best r + 5) ≤ 4 * 3^I := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le gap
  calc
    _ = (5308443 * 2^(L + best r)) * 2^(14+5) * 2^d := by
      rw [show L+14+d+best r+5 = L+best r+(14+5)+d by omega,
        pow_add _ _ d, pow_add _ _ (14+5)]
      ring
    _ ≤ (8 * (4 * 3^L)) * 2^(14+5) * 3^d :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ overshoot) (Nat.pow_le_pow_left (by decide) d)
    _ = (4 * 3^L) * (8 * 2^(14+5)) * 3^d := by ring
    _ ≤ (4 * 3^L) * 3^14 * 3^d := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by decide))
    _ = _ := by rw [pow_add _ (L+14) d, pow_add _ L 14]; ring

theorem gain (large : 1000 ≤ J) (hL : L = M + 50*J/1000) (hI : I = M + 97*J/1000)
    (overshoot : 5308443 * 2^(L + best r) ≤ 8 * (4 * 3^L)) :
    5308443 * 2^(I + best r + 5) ≤ 4 * 3^I :=
  gain_of_gap (by omega) overshoot

#print axioms slope
#print axioms spare
#print axioms gain

end CollatzConjecture.ReferenceSpare

/-!
# How many levels can share a reference threshold?

For fixed r, the ratio of the reference price to the budget falls by
a factor of 2/3 per level. Six steps reduce it by more than a factor
of eight, so one exceptional index can affect at most six levels.
-/

namespace CollatzConjecture.ReferenceWidths

open ReferenceBest Finset

def Window (L r : ℕ) : Prop :=
  4*3^L < 5308443*2^(L+best r) ∧ 5308443*2^(L+best r) ≤ 8*(4*3^L)

theorem width {L L' r : ℕ} (a : Window L r) (b : Window L' r) : L' ≤ L+5 := by
  by_contra! tooFar
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show L+6 ≤ L' by omega)
  apply b.1.not_ge
  calc
    _ = 5308443*2^(L+best r)*(2^6*2^d) := by
      rw [← pow_add, mul_assoc 5308443, ← pow_add,
        show L+6+d+best r = L+best r+(6+d) by omega]
    _ ≤ 8*(4*3^L)*(2^6*2^d) := Nat.mul_le_mul_right _ a.2
    _ = 4*3^L*((8*2^6)*2^d) := by ring
    _ ≤ 4*3^L*(3^6*3^d) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) d))
    _ = _ := by rw [pow_add _ _ d, pow_add _ _ 6]; ring

/-- A fixed shift in L leaves the width unchanged. In particular,
the set of levels may be any subset of an interval starting at X. -/
theorem six {J r : ℕ} {S : Finset ℕ}
    (h : ∀ N ∈ S, Window (N+5+50*J/1000) r) : S.card ≤ 6 := by
  rw [← card_range 6]
  apply card_le_card_of_injOn (fun N => N % 6)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro N hN M hM eq
    have le := width (h N hN) (h M hM)
    have ge := width (h M hM) (h N hN)
    change N % 6 = M % 6 at eq
    omega

/-- Each level may choose any exceptional index in its window. -/
theorem bad_levels {J : ℕ} {S bad : Finset ℕ}
    (h : ∀ N ∈ S, ∃ r ∈ bad, Window (N+5+50*J/1000) r) : S.card ≤ 6*bad.card := by
  classical
  let levels (r : ℕ) := S.filter fun N => Window (N+5+50*J/1000) r
  have cover : S ⊆ bad.biUnion levels := by
    intro N hN
    obtain ⟨r, hr, hw⟩ := h N hN
    exact mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hN, hw⟩⟩
  calc
    _ ≤ (bad.biUnion levels).card := card_le_card cover
    _ ≤ ∑ r ∈ bad, (levels r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ bad, 6 := sum_le_sum fun r _ =>
      six (J := J) (r := r) fun _ hN => (mem_filter.mp hN).2
    _ = _ := by simp [mul_comm]

#print axioms width
#print axioms six
#print axioms bad_levels

end CollatzConjecture.ReferenceWidths

/-!
# The remaining budget after a minimum reference tail

The threshold overshoots by at most three doubles. Rounding the final
budget down costs at most one more.
-/
namespace CollatzConjecture.ReferenceBudget
open CrossLog

/-- For e ≥ 100 this is the largest payable number of doubles. -/
def total (e : ℕ) : ℕ := Nat.log 2 (4*3^e / (5308443*2^e))

private theorem base {e : ℕ} (h : 100 ≤ e) : 5308443*2^e ≤ 4*3^e := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) d)

theorem fee {e : ℕ} (h : 100 ≤ e) : 5308443*2^(e+total e) ≤ 4*3^e := by
  have q := Nat.div_pos (base h) (by positivity)
  rw [pow_add, ← mul_assoc, mul_comm, ← Nat.le_div_iff_mul_le (by positivity)]
  exact Nat.pow_log_le_self 2 q.ne'

theorem strict_next (e : ℕ) : 4*3^e < 5308443*2^(e+(total e+1)) := by
  rw [pow_add _ e, ← mul_assoc, mul_comm (5308443*2^e),
    ← Nat.div_lt_iff_lt_mul (by positivity)]
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem le_total {e b : ℕ} (h : 5308443*2^(e+b) ≤ 4*3^e) : b ≤ total e := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, mul_assoc, ← pow_add]
  exact h

private theorem powers {L d B T : ℕ}
    (t : 4*3^L < 5308443*2^(L+B)) (s : 5308443*2^(L+B) ≤ 8*(4*3^L))
    (paid : 5308443*2^(L+d+T) ≤ 4*3^(L+d))
    (unpaid : 4*3^(L+d) < 5308443*2^(L+d+(T+1))) :
    2^B * 3^d ≤ 2^(d+T+4) ∧ 2^(d+T) ≤ 2^B * 3^d := by
  have pos : 0 < 5308443*2^L := by positivity
  constructor
  · have bound : 5308443*2^L * (2^B * 3^d) ≤ 5308443*2^L * 2^(d+T+4) := by
      calc
        _ = 5308443*2^(L+B) * 3^d := by rw [pow_add]; ring
        _ ≤ 8*(4*3^L) * 3^d := Nat.mul_le_mul_right _ s
        _ = 8*(4*3^(L+d)) := by rw [pow_add]; ring
        _ ≤ 8*(5308443*2^(L+d+(T+1))) := Nat.mul_le_mul_left _ unpaid.le
        _ = _ := by simp only [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left bound pos
  · have bound : 5308443*2^L * 2^(d+T) ≤ 5308443*2^L * (2^B * 3^d) := by
      calc
        _ = 5308443*2^(L+d+T) := by simp only [pow_add]; ring
        _ ≤ 4*3^(L+d) := paid
        _ = 4*3^L * 3^d := by rw [pow_add, mul_assoc]
        _ ≤ 5308443*2^(L+B) * 3^d := Nat.mul_le_mul_right _ t.le
        _ = _ := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left bound pos

private theorem logarithms {d B T : ℕ}
    (low : 2^B * 3^d ≤ 2^(d+T+4)) (high : 2^(d+T) ≤ 2^B * 3^d) :
    beta*d-4 ≤ (T:ℝ)-B ∧ (T:ℝ)-B ≤ beta*d := by
  have lo : (2:ℝ)^B * 3^d ≤ 2^(d+T+4) := by exact_mod_cast low
  have hi : (2:ℝ)^(d+T) ≤ 2^B * 3^d := by exact_mod_cast high
  have a := Real.log_le_log (by positivity) lo
  have b := Real.log_le_log (by positivity) hi
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at a b
  push_cast at a b
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have eq : beta * d * Real.log 2 = (Real.log 3 - Real.log 2)*d := by
    rw [mul_right_comm, beta, lam, sub_mul, div_mul_cancel₀ _ pos.ne', one_mul]
  constructor
  · apply (mul_le_mul_iff_left₀ pos).mp
    linarith only [a, eq]
  · apply (mul_le_mul_iff_left₀ pos).mp
    linarith only [b, eq]

/-- Apply with B equal to the minimum at the first reference threshold. -/
theorem slack {L I B : ℕ}
    (t : 4*3^L < 5308443*2^(L+B)) (s : 5308443*2^(L+B) ≤ 8*(4*3^L))
    (hI : 100 ≤ I) (gap : L ≤ I) :
    beta*((I:ℝ)-L)-4 ≤ (total I:ℝ)-B ∧ (total I:ℝ)-B ≤ beta*((I:ℝ)-L) := by
  have paid := fee hI
  have unpaid := strict_next I
  have eq := Nat.add_sub_of_le gap
  have p := powers (d := I-L) (T := total I) t s (by rw [eq]; exact paid)
    (by rw [eq]; exact unpaid)
  simpa only [Nat.cast_sub gap] using logarithms p.1 p.2

#print axioms fee
#print axioms strict_next
#print axioms le_total
#print axioms slack

end CollatzConjecture.ReferenceBudget

/-!
# Demand on a block between consecutive powers of 3^24

The upper endpoint absorbs both the rounded demand and the choice of J
positions. The lower endpoint gives the logarithmic scale for spare steps.
-/

namespace CollatzConjecture.ReferenceDemand

open Real

private theorem rounded {X J : ℕ} (upper : X < 3^(24*(J+1))) :
    (⌈(X:ℝ)^(0.00025:ℝ)⌉₊:ℝ) ≤ 2 * (3:ℝ)^(0.006*((J:ℝ)+1)) := by
  have hu : (X:ℝ) ≤ 3^(24*(J+1)) := by exact_mod_cast upper.le
  have power : (X:ℝ)^(0.00025:ℝ) ≤ (3:ℝ)^(0.006*((J:ℝ)+1)) := by
    refine (rpow_le_rpow (by positivity) hu (by norm_num : (0:ℝ) ≤ 0.00025)).trans_eq ?_
    rw [← rpow_natCast_mul (by norm_num)]
    push_cast
    congr 1
    ring
  have one : 1 ≤ (3:ℝ)^(0.006*((J:ℝ)+1)) := one_le_rpow (by norm_num) (by positivity)
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  linarith only [power, one]

/-- A tangent to log at 3^10 bounds the factor 2J with spare exponent. -/
private theorem absorb {J : ℕ} (large : 1000000 ≤ J) :
    2 * (J:ℝ) * (3:ℝ)^(0.006*((J:ℝ)+1)) ≤ (3:ℝ)^(0.0061*(J:ℝ)) := by
  have hj : 1000000 ≤ (J:ℝ) := by exact_mod_cast large
  have pos : 0 < (J:ℝ) := by linarith only [hj]
  have tangent := log_le_sub_one_of_pos (show 0 < 2*(J:ℝ)/3^10 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow] at tangent
  norm_num at tangent
  have room : 2*(J:ℝ)/3^10 - 1 ≤ (0.0001*(J:ℝ) - 10.006) * log 3 := by
    refine le_trans ?_ (le_mul_of_one_le_right (by linarith only [hj])
      (show 1 ≤ log 3 by linarith only [log_three_gt_d9]))
    linarith only [hj]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_rpow (by norm_num), log_rpow (by norm_num)]
  linarith only [tangent, room]

theorem demand {X J : ℕ} (large : 1000000 ≤ J) (upper : X < 3^(24*(J+1))) :
    ((J * ⌈(X:ℝ)^(0.00025:ℝ)⌉₊ : ℕ):ℝ) ≤ (3:ℝ)^(0.0061*(J:ℝ)) := by
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (rounded upper) (Nat.cast_nonneg J)).trans ?_
  rw [← mul_assoc, mul_comm (J:ℝ) 2]
  exact absorb large

theorem logsize {X J : ℕ} (low : 3^(24*J) ≤ X) :
    24 * CrossLog.lam * (J:ℝ) ≤ Real.log (X:ℝ) / Real.log 2 := by
  have hl : (3:ℝ)^(24*J) ≤ X := by exact_mod_cast low
  have h := log_le_log (by positivity) hl
  rw [log_pow] at h
  push_cast at h
  rw [CrossLog.lam, ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (log_pos (by norm_num))]
  linarith only [h]

#print axioms demand
#print axioms logsize

end CollatzConjecture.ReferenceDemand

/-!
# Transfer to a dyadic block of levels

An exceptional threshold index costs at most six levels. The second
input is a supply of residues for the allowed suffix budgets. Both
exceptions are counted explicitly. No uniformity in a chosen reference
prefix is imposed on the success witnesses across different levels.
-/
namespace CollatzConjecture.ReferenceBlock
open ReferenceBest ReferenceMinimum ReferenceBudget ReferenceWidths
open ReferenceConstruct ReferenceData RiseShadow CrossLog Finset

def low (N J : ℕ) := N+5+50*J/1000
def high (N J : ℕ) := N+5+97*J/1000

noncomputable def wanted (X : ℕ) : ℕ := ⌈(X:ℝ)^(0.00025:ℝ)⌉₊

def Drift (X r : ℕ) : Prop := Real.log (X:ℝ)/Real.log 2/61 < (best r:ℝ)-beta*r

/-- Only the residue count is needed from the translation argument. -/
def Supply (N J : ℕ) : Prop :=
  ∀ (r : ℕ) (w t : List Bool) (z : ℕ), 16 ≤ r → r ≤ low N J →
    Valid w → Run (ref w) t z → t.count true = r →
    w.count false+t.count false = best r → Window (low N J) r →
    r+J ≤ high N J → best r+5 ≤ total (high N J) →
    ∃ U : Finset ℕ, (3:ℝ)^(0.0061*(J:ℝ)) ≤ U.card ∧ ∀ u ∈ U,
      0 < u ∧ u < 3^(N+5) ∧ ∃ s : List Bool,
        s.count true = high N J-r ∧ s.count false = total (high N J)-best r ∧
        Hit N u w (t++s)

theorem transferred {X J N : ℕ} (large : 1000000 ≤ J) (level : J ≤ N)
    (lo : 3^(24*J) ≤ X) (hi : X < 3^(24*(J+1))) (supply : Supply N J)
    (slack : ∀ r ≤ low N J, Window (low N J) r → Drift X r) :
    Many N (low N J) (high N J) (wanted X) := by
  have depth : 200 ≤ low N J := by unfold low;omega
  have size : 3*low N J ≤ 4*N+102 := by unfold low;omega
  have lim : 2*low N J ≤ 3*(N+5) := by unfold low;omega
  have gap : low N J < high N J := by unfold low high;omega
  obtain ⟨r,w,t,z,hr,hr',hw,run,cnt,dbl,first,overB,_,finish⟩ :=
    ReferenceConstruct.choose depth size lim gap
  have window : Window (low N J) r := ⟨first,overB⟩
  have space := ReferenceSpare.spare overB gap.le (ReferenceDemand.logsize lo) (slack r hr' window)
  have money : best r+5 ≤ total (high N J) := by
    apply ReferenceBudget.le_total
    rw [← Nat.add_assoc]
    exact ReferenceSpare.gain (M := N+5) (J := J) (by omega) rfl rfl overB
  obtain ⟨U,big,hits⟩ := supply r w t z hr hr' hw run cnt dbl window space money
  apply finish _ U
  · have need := (ReferenceDemand.demand large hi).trans big
    have enough : J * wanted X ≤ U.card := by unfold wanted; exact_mod_cast need
    exact le_trans (Nat.mul_le_mul_right _ (show high N J-low N J ≤ J by unfold high low;omega)) enough
  · intro u hu
    obtain ⟨pos,small,s,one,two,hit⟩ := hits u hu
    have odds : (t++s).count true = high N J := by rw [List.count_append];omega
    refine ⟨pos,small,s,odds,hit,?_⟩
    rw [show w.count false+(t++s).length = high N J+total (high N J) by
      have := List.count_true_add_count_false s
      have := List.count_true_add_count_false t
      rw [List.length_append]
      omega]
    exact fee (by omega)

/-- Quantitative union over a block, with the two failure sets
left explicit for separate estimation. -/
theorem failures {X J : ℕ} {S bad missing : Finset ℕ}
    (large : 1000000 ≤ J) (lo : 3^(24*J) ≤ X) (hi : X < 3^(24*(J+1)))
    (block : ∀ n ∈ S, X ≤ n ∧ n < 2*X)
    (fail : ∀ n ∈ S, ¬ Many n (low n J) (high n J) (wanted X))
    (mass : ∀ n ∈ S, n ∉ missing → Supply n J)
    (gap : ∀ r ≤ 3*X, r ∉ bad → Drift X r) :
    S.card ≤ missing.card + 6*bad.card := by
  classical
  have base : J ≤ X := by
    have b := Nat.lt_two_pow_self (n := 24*J)
    have p : 2^(24*J) ≤ X := (Nat.pow_le_pow_left (by decide) _).trans lo
    omega
  have marked : ∀ n ∈ S \ missing, ∃ r ∈ bad, Window (low n J) r := by
    intro n hn
    obtain ⟨mem,good⟩ := mem_sdiff.mp hn
    obtain ⟨a,b⟩ := block n mem
    by_contra! no
    apply fail n mem (transferred large (by omega) lo hi (mass n mem good) ?_)
    intro r bound w
    exact gap r (by unfold low at bound;omega) (fun h => no r h w)
  have loss := bad_levels (J := J) (bad := bad) marked
  have sub : S ⊆ missing ∪ (S \ missing) := by
    intro n hn
    by_cases inM : n ∈ missing
    · exact mem_union_left _ inM
    exact mem_union_right _ (mem_sdiff.mpr ⟨hn,inM⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left loss _))

#print axioms transferred
#print axioms failures
end CollatzConjecture.ReferenceBlock

/-!
# Ballot words with a three-to-one constraint on every suffix

Prepending a bit gives two disjoint families. Keeping the binomial
identity additive allows the induction to include the first empty
boundary L + 1 = 3k.
-/

namespace CollatzConjecture.MarksBallot
open Finset

def Safe : List Bool → Prop
  | [] => True
  | a::w => 3*(a::w).count false ≤ (a::w).count true ∧ Safe w

@[simp] theorem safe_cons (a : Bool) (w : List Bool) :
    Safe (a::w) ↔ 3*(a::w).count false ≤ (a::w).count true ∧ Safe w := Iff.rfl

theorem Safe.bound {w : List Bool} (h : Safe w) : 3*w.count false ≤ w.count true := by
  cases w with
  | nil => simp
  | cons a w => exact (safe_cons a w).mp h |>.1

def words : ℕ → ℕ → Finset (List Bool)
  | L, 0 => {List.replicate L true}
  | 0, _+1 => ∅
  | L+1, k+1 =>
    if 3*(k+1) ≤ L+1 then
      (words L (k+1)).image (true :: ·) ∪ (words (L+1) k).image (false :: ·)
    else ∅
termination_by L k => L+k

variable {L k : ℕ} {w : List Bool}

private theorem pure (L : ℕ) : Safe (List.replicate L true) := by
  induction L with
  | zero => simp [Safe]
  | succ L ih => simp [List.replicate_succ, List.count_replicate, ih]

theorem mem (hw : w ∈ words L k) :
    Safe w ∧ w.count true = L ∧ w.count false = k := by
  induction L generalizing k w with
  | zero =>
    cases k with
    | zero =>
      simp [words] at hw
      simp [hw,Safe]
    | succ k => simp [words] at hw
  | succ L ihL =>
    induction k generalizing w with
    | zero =>
      rw [words,mem_singleton] at hw
      rw [hw]
      exact ⟨pure _,by simp,by simp [List.count_replicate]⟩
    | succ k ihk =>
      rw [words] at hw
      split at hw
      · rename_i good
        rcases mem_union.mp hw with left | right
        · obtain ⟨v,hv,rfl⟩ := mem_image.mp left
          obtain ⟨hs,ht,hf⟩ := ihL hv
          simp [ht,hf,hs,good]
        · obtain ⟨v,hv,rfl⟩ := mem_image.mp right
          obtain ⟨hs,ht,hf⟩ := ihk hv
          simp [ht,hf,hs,good]
      · simp at hw

@[simp] theorem card_zero (L : ℕ) : (words L 0).card = 1 := by simp [words]

private theorem step (good : 3*(k+1) ≤ L+1) :
    (words (L+1) (k+1)).card = (words L (k+1)).card + (words (L+1) k).card := by
  have sep : Disjoint ((words L (k+1)).image (true :: ·))
      ((words (L+1) k).image (false :: ·)) := by
    rw [disjoint_left]
    simp
  have inj (a : Bool) : Function.Injective (fun v : List Bool => a :: v) :=
    fun _ _ h => (List.cons.inj h).2
  rw [words]
  simp only [good, ↓reduceIte]
  rw [card_union_of_disjoint sep, card_image_of_injective _ (inj true),
    card_image_of_injective _ (inj false)]

def penalty (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 3*n.choose k

private theorem penalty_step (n k : ℕ) :
    penalty (n+1) (k+1) = penalty n k + penalty n (k+1) := by
  cases k with
  | zero => simp [penalty]
  | succ k => simp only [penalty, Nat.choose_succ_succ', mul_add]

theorem card_add (h : 3*k ≤ L+1) :
    (words L k).card + penalty (L+k) k = (L+k).choose k := by
  induction L generalizing k with
  | zero =>
    have eq : k = 0 := by omega
    simp [eq,penalty]
  | succ L ihL =>
    induction k with
    | zero => simp [penalty]
    | succ k ihk =>
      by_cases good : 3*(k+1) ≤ L+1
      · have first := ihL good
        have second := ihk (by omega)
        rw [show L+1+k = L+(k+1) by omega] at second
        rw [step good, show L+1+(k+1) = L+(k+1)+1 by omega, penalty_step,
          Nat.choose_succ_succ']
        omega
      · rw [words]
        simp only [good, ↓reduceIte, card_empty, zero_add, penalty]
        symm
        apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
        rw [Nat.choose_succ_right_eq, show L+1+(k+1)-k = 3*(k+1) by omega, Nat.succ_eq_add_one k]
        ring

theorem card (h : 3*k ≤ L) (hk : 0 < k) :
    (words L k).card = (L+k).choose k - 3*(L+k).choose (k-1) := by
  cases k with
  | zero => omega
  | succ k =>
    have eq := card_add (L := L) (k := k+1) (by omega)
    rw [penalty] at eq
    rw [Nat.add_sub_cancel]
    omega

theorem exists_words (h : 3*k ≤ L) :
    ∃ F : Finset (List Bool), (∀ v ∈ F, Safe v ∧ v.count true = L ∧ v.count false = k) ∧
      F.card = if k = 0 then 1 else (L+k).choose k - 3*(L+k).choose (k-1) := by
  refine ⟨words L k, fun _ hw => mem hw, ?_⟩
  split
  · subst k
    exact card_zero _
  · exact card h (by omega)

#print axioms mem
#print axioms card
#print axioms exists_words
end CollatzConjecture.MarksBallot

/-!
# A lower bound for the number of safe words

In the expansion of (k+L)^(L+k), the term with exponent k on the first
factor is maximal. All comparisons use multiplication, so the bound
also holds when one or both counts vanish.
-/

namespace CollatzConjecture.MarksEntropy
open Finset MarksBallot

def term (L k j : ℕ) := k^j * L^(L+k-j) * (L+k).choose j

variable {L k j : ℕ}

private theorem ratio (h : j < L+k) :
    ((j+1)*L) * term L k (j+1) = ((L+k-j)*k) * term L k j := by
  have lift : L^(L+k-j) = L^(L+k-(j+1))*L := by
    rw [← pow_succ, show L+k-(j+1)+1 = L+k-j by omega]
  unfold term
  rw [pow_succ k j, lift]
  calc
    _ = k^j*k * (L^(L+k-(j+1))*L) * ((L+k).choose (j+1) * (j+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

private theorem up (h : j < k) : term L k j ≤ term L k (j+1) := by
  have lt : j < L+k := by omega
  have coeff : (j+1)*L ≤ (L+k-j)*k := by
    rw [Nat.mul_comm (j+1)]
    exact Nat.mul_le_mul (by omega) h
  have pos : 0 < (L+k-j)*k := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← ratio lt]
  exact Nat.mul_le_mul_right _ coeff

private theorem down (lo : k ≤ j) (hi : j < L+k) :
    term L k (j+1) ≤ term L k j := by
  have coeff : (L+k-j)*k ≤ (j+1)*L := by
    rw [Nat.mul_comm (j+1)]
    exact Nat.mul_le_mul (by omega) (by omega)
  have pos : 0 < (j+1)*L := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [ratio hi]
  exact Nat.mul_le_mul_right _ coeff

theorem peak (h : j ≤ L+k) : term L k j ≤ term L k k := by
  rcases le_total j k with hj | hj
  · exact Nat.decreasingInduction (motive := fun i _ => term L k i ≤ term L k k)
      (fun _ hi ih => (up hi).trans ih) le_rfl hj
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (down hi h).trans (ih (by omega))

theorem binomial (L k : ℕ) :
    (L+k)^(L+k) ≤ (L+k+1) * (L+k).choose k * L^L * k^k := by
  calc
    _ = (k+L)^(L+k) := by rw [Nat.add_comm k L]
    _ = ∑ j ∈ range (L+k+1), term L k j := by rw [add_pow]; simp [term]
    _ ≤ (range (L+k+1)).card • term L k k :=
      sum_le_card_nsmul _ _ _ fun _ hj => peak (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by rw [card_range, smul_eq_mul, term, Nat.add_sub_cancel]; ring

theorem half (h : 6*k ≤ L) (hk : 1 ≤ k) :
    (L+k).choose k ≤ 2*(words L k).card := by
  cases k with
  | zero => omega
  | succ k =>
    have small : 6*(L+(k+1)).choose k ≤ (L+(k+1)).choose (k+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [Nat.choose_succ_right_eq, Nat.mul_comm 6, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [MarksBallot.card (by omega) hk, Nat.add_sub_cancel]
    omega

theorem lower (h : 6*k ≤ L) (hk : 1 ≤ k) :
    (L+k)^(L+k) ≤ (L+k+1) * (2*(words L k).card) * L^L * k^k :=
  (binomial L k).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (half h hk))))

#print axioms binomial
#print axioms half
#print axioms lower
end CollatzConjecture.MarksEntropy

/-!
# Quantitative supply and exceptional fraction for four shifts

The entropy bound uses separate lower bounds on the ratios (L+k)/L and
(L+k)/k. Both logarithm estimates follow from integer powers.
-/

namespace CollatzConjecture.MarksRate
open Real MarksBallot

private theorem ratio {a b n r : ℕ} {x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (pow : 3^r * b^n ≤ a^n)
    (cmp : (a:ℝ)*x ≤ (b:ℝ)*y) :
    (r:ℝ)*log 3 ≤ (n:ℝ)*(log y - log x) := by
  have p : (3:ℝ)^r * (b:ℝ)^n ≤ (a:ℝ)^n := by exact_mod_cast pow
  have h := log_le_log (by positivity) p
  have e := log_le_log (by positivity) cmp
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at e
  linarith only [h, mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)]

private theorem costs {L k J : ℝ} (hj : 0 < J)
    (lo : 0.61198*J ≤ L) (hi : L ≤ 0.612*J)
    (low : 0.027484*J ≤ k) (high : k ≤ 0.027495*J) :
    0.10318*J*log 3 ≤ (L+k)*log (L+k) - L*log L - k*log k := by
  have hl : 0 < L := by linarith only [lo, hj]
  have hk : 0 < k := by linarith only [low, hj]
  have p := ratio (a:=159871) (b:=153000) (n:=1501) (r:=60) (y:=L+k)
    (by decide) (by decide) hl (by positivity) (by decide +kernel)
    (by push_cast; linarith only [hi, low])
  have t := ratio (a:=127895) (b:=5499) (n:=81) (r:=232) (y:=L+k)
    (by decide) (by decide) hk (by positivity) (by decide +kernel)
    (by push_cast; linarith only [lo, high])
  push_cast at p t
  have h3 : 0 < log 3 := log_pos (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left p hl.le, mul_le_mul_of_nonneg_left t hk.le,
    mul_le_mul_of_nonneg_right lo h3.le, mul_le_mul_of_nonneg_right low h3.le,
    mul_pos hj h3]

/-- The factor 8J covers the ballot and binomial losses and the constant
in the exceptional fraction. -/
private theorem overhead {J : ℝ} (hj : 1000000 ≤ J) :
    log (8*J) ≤ 0.000015*J*log 3 := by
  have pos : 0 < J := by linarith
  have h := log_le_sub_one_of_pos (show 0 < 8*J/3^15 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow] at h
  norm_num at h
  have room : 8*J/3^15 - 1 ≤ (0.000015*J-15)*log 3 := by
    refine le_trans ?_ (le_mul_of_one_le_right (by linarith only [hj])
      (show 1 ≤ log 3 by linarith only [log_three_gt_d9]))
    linarith only [hj]
  linarith only [h, room]

variable {J h q L k : ℕ}

/-- A lower bound on the logarithm, retaining a factor of four. -/
theorem count (large : 1000000 ≤ J)
    (lo : 0.61198*(J:ℝ) ≤ L) (hi : (L:ℝ) ≤ 0.612*J)
    (low : 0.027484*(J:ℝ) ≤ k) (high : (k:ℝ) ≤ 0.027495*J) :
    0 < ((words L k).card:ℝ) ∧
      log 4 + 0.103165*(J:ℝ)*log 3 ≤ log ((words L k).card:ℝ) := by
  have hj : 1000000 ≤ (J:ℝ) := by exact_mod_cast large
  have hl : 0 < (L:ℝ) := by linarith only [lo, hj]
  have hk : 0 < (k:ℝ) := by linarith only [low, hj]
  have six : 6*k ≤ L := by
    exact_mod_cast (show 6*(k:ℝ) ≤ L by linarith only [lo, high, hj])
  have one : 1 ≤ k := by
    exact_mod_cast (show 1 ≤ (k:ℝ) by linarith only [low, hj])
  let Z : ℝ := (words L k).card
  have lower : ((L:ℝ)+k)^(L+k) ≤ ((L:ℝ)+k+1) * (2*Z) * (L:ℝ)^L * (k:ℝ)^k := by
    unfold Z
    exact_mod_cast MarksEntropy.lower six one
  have hz : 0 < Z := by
    have hp : 0 < ((L:ℝ)+k+1) * (2*Z) * (L:ℝ)^L * (k:ℝ)^k :=
      lt_of_lt_of_le (by positivity) lower
    by_contra! nonpos
    have z : Z = 0 := le_antisymm nonpos (Nat.cast_nonneg _)
    simp [z] at hp
  refine ⟨hz, ?_⟩
  change log 4 + 0.103165*(J:ℝ)*log 3 ≤ log Z
  have amount := log_le_log (by positivity) lower
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), Nat.cast_add] at amount
  have fees := (log_le_log (by positivity)
    (show 4*(((L:ℝ)+k+1)*2) ≤ 8*J by linarith only [hi, high, hj])).trans (overhead hj)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at fees
  linarith only [amount, fees, costs (by linarith only [hj]) lo hi low high]

private theorem finish {Z : ℝ} (hj : 1000000 ≤ (J:ℝ))
    (digits : (q:ℝ) ≤ 0.097*J+2)
    (hz : 0 < Z) (amount : log 4 + 0.103165*(J:ℝ)*log 3 ≤ log Z) :
    (3:ℝ)^(0.0061*(J:ℝ)) ≤ Z/(2*3^q) ∧
      4*((3:ℝ)^q)^(1+(1:ℝ)/16)/Z ≤ (3:ℝ)^(-0.0001*(J:ℝ)) := by
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have room := mul_le_mul_of_nonneg_right hj h3.le
  have used := mul_le_mul_of_nonneg_right digits h3.le
  constructor
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow (by norm_num), log_div hz.ne' (by positivity),
      log_mul (by positivity) (by positivity), log_pow]
    linarith only [room, used, amount, h3,
      log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 4)]
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_div (by positivity) hz.ne', log_mul (by positivity) (by positivity),
      log_rpow (by positivity), log_pow, log_rpow (by norm_num)]
    linarith only [room, used, amount, h3]

/-- For Q = 3^q and Z the cardinality of the ballot family, these are the
lower bound on Z/(2Q) and upper bound on 4 Q^(17/16)/Z. -/
theorem rate (large : 1000000 ≤ J) (hh : h = 97*J/1000) (hq : q = h+2)
    (hL : L = J-4*(q+1))
    (low : 0.027484*(J:ℝ) ≤ k) (high : (k:ℝ) ≤ 0.027495*J) :
    (3:ℝ)^(0.0061*(J:ℝ)) ≤ ((words L k).card:ℝ)/(2*3^q) ∧
      4*((3:ℝ)^q)^(1+(1:ℝ)/16)/((words L k).card:ℝ) ≤ (3:ℝ)^(-0.0001*(J:ℝ)) := by
  have ll : 61198*(J:ℝ) ≤ 100000*L := by
    exact_mod_cast (show 61198*J ≤ 100000*L by omega)
  have lu : 1000*(L:ℝ) ≤ 612*J := by
    exact_mod_cast (show 1000*L ≤ 612*J by omega)
  have qu : 1000*(q:ℝ) ≤ 97*J+2000 := by
    exact_mod_cast (show 1000*q ≤ 97*J+2000 by omega)
  obtain ⟨hz, size⟩ := count (L := L) large (by linarith only [ll]) (by linarith only [lu]) low high
  exact finish (by exact_mod_cast large) (by linarith only [qu]) hz size

#print axioms count
#print axioms rate
end CollatzConjecture.MarksRate

/-!
# The five possible budgets for a fixed logarithmic block

The interval of allowable double counts depends on J alone. Four
doubles are reserved for the binary shifts. Every candidate in the
interval satisfies the same quantitative ballot estimate.
-/

namespace CollatzConjecture.MarksBudget
open MarksBallot ReferenceBlock ReferenceBudget ReferenceBest ReferenceWidths CrossLog

def h (J : ℕ) := 97*J/1000
def q (J : ℕ) := h J + 2
def L (J : ℕ) := J - 4*(q J+1)
noncomputable def k (N J r : ℕ) := total (high N J) - best r - 4

private def gap (J : ℕ) := h J - 50*J/1000
private noncomputable def center (J : ℕ) : ℝ := beta * gap J

noncomputable def K (J : ℕ) : Finset ℕ :=
  (Finset.range (J+1)).filter fun u => center J - 8 ≤ (u:ℝ) ∧ (u:ℝ) ≤ center J - 4

variable {N J r u : ℕ}

/-- Reduction modulo five separates all integers in a closed interval
of length four. -/
theorem card (J : ℕ) : (K J).card ≤ 5 := by
  have dist (x y : ℕ) (hx : x ∈ K J) (hy : y ∈ K J) : x ≤ y+4 := by
    have upper := (Finset.mem_filter.mp hx).2.2
    have lower := (Finset.mem_filter.mp hy).2.1
    exact_mod_cast (show (x:ℝ) ≤ y+4 by linarith only [upper, lower])
  rw [← Finset.card_range 5]
  apply Finset.card_le_card_of_injOn (fun x => x%5)
  · intro x _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro x hx y hy eq
    have xy := dist x y hx hy
    have yx := dist y x hy hx
    change x%5 = y%5 at eq
    omega

theorem dimensions (large : 1000000 ≤ J) :
    1 ≤ q J ∧ q J ≤ L J ∧ L J + 4*(q J+1) = J := by
  unfold L q h
  omega

private theorem center_bounds (large : 1000000 ≤ J) :
    0.027484*(J:ℝ) ≤ center J-8 ∧ center J-4 ≤ 0.027495*(J:ℝ) := by
  have hj : 1000000 ≤ (J:ℝ) := by exact_mod_cast large
  have lower : 47*(J:ℝ) ≤ 1000*gap J + 1000 := by
    exact_mod_cast (show 47*J ≤ 1000*gap J + 1000 by unfold gap h; omega)
  have upper : 1000*(gap J:ℝ) ≤ 47*J + 1000 := by
    exact_mod_cast (show 1000*gap J ≤ 47*J + 1000 by unfold gap h; omega)
  have lam' : 1.584962 ≤ lam ∧ lam ≤ 1.584963 := CrossNumerics.lam_bounds
  have bl : 0.58496 ≤ beta := by unfold beta; linarith only [lam'.1]
  have bu : beta ≤ 0.585 := by unfold beta; linarith only [lam'.2]
  have nn := Nat.cast_nonneg (α := ℝ) (gap J)
  unfold center
  constructor
  · linarith only [mul_le_mul_of_nonneg_right bl nn, lower, hj]
  · linarith only [mul_le_mul_of_nonneg_right bu nn, upper]

/-- The budget subtraction never truncates in this window. -/
theorem budget (large : 1000000 ≤ J) (window : Window (low N J) r) :
    best r + 4 + k N J r = total (high N J) ∧ k N J r ∈ K J := by
  have hg : (high N J:ℝ) - low N J = gap J := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (show high N J = gap J + low N J by unfold high low gap h; omega)
  have hs := ReferenceBudget.slack window.1 window.2
    (show 100 ≤ high N J by unfold high; omega) (by unfold high low; omega)
  rw [hg] at hs
  change center J - 4 ≤ (total (high N J):ℝ) - best r ∧
    (total (high N J):ℝ) - best r ≤ center J at hs
  obtain ⟨cl, cu⟩ := center_bounds large
  have enough : best r + 4 ≤ total (high N J) := by
    exact_mod_cast (show (best r:ℝ) + 4 ≤ total (high N J) by
      linarith only [hs.1, cl, Nat.cast_nonneg (α := ℝ) J])
  have eq : best r + 4 + k N J r = total (high N J) := by unfold k; omega
  have realEq : (best r:ℝ) + 4 + k N J r = total (high N J) := by exact_mod_cast eq
  have small : k N J r ≤ J := by
    exact_mod_cast (show (k N J r:ℝ) ≤ J by
      linarith only [realEq, hs.2, cu, Nat.cast_nonneg (α := ℝ) J])
  refine ⟨eq, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le small), ?_⟩⟩
  constructor <;> linarith only [realEq, hs.1, hs.2]

theorem mem (large : 1000000 ≤ J) (window : Window (low N J) r) :
    k N J r ∈ K J := (budget large window).2

theorem bounds_of_mem (large : 1000000 ≤ J) (member : u ∈ K J) :
    0.027484*(J:ℝ) ≤ u ∧ (u:ℝ) ≤ 0.027495*J ∧ 1 ≤ u ∧ 6*u ≤ L J := by
  obtain ⟨cl, cu⟩ := center_bounds large
  obtain ⟨a, b⟩ := (Finset.mem_filter.mp member).2
  have hj : 1000000 ≤ (J:ℝ) := by exact_mod_cast large
  have ll : 61198*(J:ℝ) ≤ 100000*L J := by
    exact_mod_cast (show 61198*J ≤ 100000*L J by unfold L q h; omega)
  refine ⟨cl.trans a, b.trans cu, ?_, ?_⟩
  · exact_mod_cast (show 1 ≤ (u:ℝ) by linarith only [cl, a, hj])
  · exact_mod_cast (show 6*(u:ℝ) ≤ L J by linarith only [b, cu, ll, hj])

theorem bounds (large : 1000000 ≤ J) (window : Window (low N J) r) :
    0.027484*(J:ℝ) ≤ k N J r ∧ (k N J r:ℝ) ≤ 0.027495*J ∧
    1 ≤ k N J r ∧ 6*k N J r ≤ L J :=
  bounds_of_mem large (mem large window)

theorem rate_of_mem (large : 1000000 ≤ J) (member : u ∈ K J) :
    (3:ℝ)^(0.0061*(J:ℝ)) ≤ ((words (L J) u).card:ℝ)/(2*3^(q J)) ∧
      4*((3:ℝ)^(q J))^(1+(1:ℝ)/16)/((words (L J) u).card:ℝ) ≤
        (3:ℝ)^(-0.0001*(J:ℝ)) := by
  obtain ⟨lo, hi, _⟩ := bounds_of_mem large member
  exact MarksRate.rate (h := h J) large rfl rfl rfl lo hi

theorem rate (large : 1000000 ≤ J) (window : Window (low N J) r) :
    (3:ℝ)^(0.0061*(J:ℝ)) ≤ ((words (L J) (k N J r)).card:ℝ)/(2*3^(q J)) ∧
      4*((3:ℝ)^(q J))^(1+(1:ℝ)/16)/((words (L J) (k N J r)).card:ℝ) ≤
        (3:ℝ)^(-0.0001*(J:ℝ)) :=
  rate_of_mem large (mem large window)

#print axioms card
#print axioms dimensions
#print axioms budget
#print axioms bounds
#print axioms rate
end CollatzConjecture.MarksBudget

/-!
# Exponents on a block of levels

At fixed J the exponent is strictly increasing, even across jumps in
the integer payment budget. The image of the block fits in [0,20X).
-/

namespace CollatzConjecture.MarksBlock
open ReferenceBlock ReferenceBudget ReferenceConstruct
open Filter Asymptotics
open scoped Topology

def E (J N : ℕ) : ℕ := 4*N+102+high N J+total (high N J)

theorem total_mono : Monotone total := by
  intro i j hij
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  unfold total
  apply Nat.log_mono_right
  rw [pow_add 3 i d, pow_add 2 i d, ← Nat.mul_assoc 4, ← Nat.mul_assoc 5308443]
  calc
    _ = (4*3^i*2^d)/(5308443*2^i*2^d) :=
      (Nat.mul_div_mul_right _ _ (by positivity)).symm
    _ ≤ _ := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d))

theorem total_le (i : ℕ) : total i ≤ i := by
  have small : 4*3^i/(5308443*2^i) ≤ 2^i := by
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ 5308443*(2*2)^i := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
      _ = _ := by rw [mul_pow, Nat.mul_assoc]
  exact (Nat.log_mono_right small).trans_eq (Nat.log_pow (by decide : 1 < 2) i)

theorem strict (J : ℕ) : StrictMono (E J) := by
  intro a b ab
  have h : high a J < high b J := by unfold high; omega
  have monotone := total_mono h.le
  unfold E
  omega

variable {X J N : ℕ}

theorem base (lo : 3^(24*J) ≤ X) : J ≤ X := by
  have b := Nat.lt_two_pow_self (n := 24*J)
  have p : 2^(24*J) ≤ X := (Nat.pow_le_pow_left (by decide) _).trans lo
  omega

theorem small (large : 1000000 ≤ J) (lo : 3^(24*J) ≤ X) (hn : N < 2*X) :
    E J N < 20*X := by
  have hj := base lo
  have budget := total_le (high N J)
  have top : high N J ≤ N+5+J := by unfold high; omega
  unfold E
  omega

theorem period (large : 1000000 ≤ J) (lo : 3^(24*J) ≤ X) :
    2*3^(J-1) ≤ X := by
  calc
    _ ≤ 3*3^(J-1) := Nat.mul_le_mul_right _ (by decide)
    _ = 3^J := by rw [← pow_succ', show J-1+1 = J by omega]
    _ ≤ 3^(24*J) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ X := lo

theorem depth (lo : 3^(24*J) ≤ X) (hn : X ≤ N) : J ≤ high N J := by
  have hj := base lo
  unfold high
  omega

/-- The contribution from the missing supply is explicit. A bad threshold
index contributes at most six levels. -/
theorem real_failures {S bad missing : Finset ℕ}
    (large : 1000000 ≤ J) (lo : 3^(24*J) ≤ X) (hi : X < 3^(24*(J+1)))
    (block : ∀ n ∈ S, X ≤ n ∧ n < 2*X)
    (fail : ∀ n ∈ S, ¬ Many n (low n J) (high n J) (wanted X))
    (mass : ∀ n ∈ S, n ∉ missing → Supply n J)
    (gap : ∀ r ≤ 3*X, r ∉ bad → Drift X r)
    (loss : (missing.card:ℝ) ≤ 105*X*(3:ℝ)^(-0.0001*(J:ℝ))) :
    (S.card:ℝ) ≤ 105*X*(3:ℝ)^(-0.0001*(J:ℝ)) + 6*bad.card := by
  have bound : (S.card:ℝ) ≤ missing.card + 6*(bad.card:ℝ) := by
    exact_mod_cast ReferenceBlock.failures large lo hi block fail mass gap
  exact bound.trans (add_le_add_left loss _)

variable {j : ℕ → ℕ} {S bad missing : ℕ → Finset ℕ}

/-- A canonical depth for which the two block inequalities are automatic. -/
def index (X : ℕ) : ℕ := Nat.log (3^24) X

theorem index_scale : ∀ᶠ X in atTop, 3^(24*index X) ≤ X ∧ X < 3^(24*(index X+1)) := by
  filter_upwards [eventually_ge_atTop 1] with X hx
  rw [pow_mul, pow_mul]
  exact ⟨Nat.pow_log_le_self _ (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩

theorem growth (hi : ∀ᶠ X in atTop, X < 3^(24*(j X+1))) :
    Tendsto j atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hi, eventually_ge_atTop (3^(24*b))] with X upper size
  by_contra! less
  have cmp : (3:ℕ)^(24*(j X+1)) ≤ 3^(24*b) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact upper.not_ge (cmp.trans size)

theorem decay (rise : Tendsto j atTop atTop) :
    Tendsto (fun X => (3:ℝ)^(-0.0001*(j X:ℝ))) atTop (𝓝 0) := by
  have lt : (3:ℝ)^(-0.0001:ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) lt
  simpa only [Function.comp_def, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    using t.comp rise

/-- A real bound on the two losses suffices for a sublinear exceptional
count. The depth may be any function tending to infinity. -/
theorem sublinear (rise : Tendsto j atTop atTop)
    (estimate : ∀ᶠ X in atTop,
      ((S X).card:ℝ) ≤ 105*X*(3:ℝ)^(-0.0001*(j X:ℝ)) + 6*(bad X).card)
    (sparse : (fun X => ((bad X).card:ℝ)) =o[atTop] fun X => (X:ℝ)) :
    (fun X => ((S X).card:ℝ)) =o[atTop] fun X => (X:ℝ) := by
  apply isLittleO_iff.mpr
  intro c hc
  have tiny := (decay rise).eventually (gt_mem_nhds (show 0 < c/210 by positivity))
  filter_upwards [estimate, tiny, sparse.bound (show 0 < c/12 by positivity)]
    with X loss smallTerm rare
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at rare ⊢
  change (3:ℝ)^(-0.0001*(j X:ℝ)) < c/210 at smallTerm
  linarith only [loss, rare, mul_le_mul_of_nonneg_left smallTerm.le (Nat.cast_nonneg (α := ℝ) X)]

/-- Apply the block estimate along every sufficiently large scale.
The upper bound on X already forces the logarithmic depth to diverge. -/
theorem failures_sublinear
    (scale : ∀ᶠ X in atTop, 3^(24*j X) ≤ X ∧ X < 3^(24*(j X+1)))
    (block : ∀ᶠ X in atTop, ∀ n ∈ S X, X ≤ n ∧ n < 2*X)
    (fail : ∀ᶠ X in atTop, ∀ n ∈ S X, ¬ Many n (low n (j X)) (high n (j X)) (wanted X))
    (mass : ∀ᶠ X in atTop, ∀ n ∈ S X, n ∉ missing X → Supply n (j X))
    (gap : ∀ᶠ X in atTop, ∀ r ≤ 3*X, r ∉ bad X → Drift X r)
    (loss : ∀ᶠ X in atTop, ((missing X).card:ℝ) ≤ 105*X*(3:ℝ)^(-0.0001*(j X:ℝ)))
    (sparse : (fun X => ((bad X).card:ℝ)) =o[atTop] fun X => (X:ℝ)) :
    (fun X => ((S X).card:ℝ)) =o[atTop] fun X => (X:ℝ) := by
  have rise := growth (j := j) (scale.mono fun _ h => h.2)
  refine sublinear rise ?_ sparse
  filter_upwards [rise.eventually (eventually_ge_atTop 1000000),
    scale, block, fail, mass, gap, loss] with X big size range miss supply slack count
  exact real_failures big size.1 size.2 range miss supply slack count

#print axioms strict
#print axioms small
#print axioms period
#print axioms depth
#print axioms real_failures
#print axioms failures_sublinear
end CollatzConjecture.MarksBlock

/-!
# One set of exceptional levels for every eligible budget

Take the union of at most five exceptional sets of units first.
Transferring that union once keeps a single set of levels even when
the budget is chosen after the level.
-/
namespace CollatzConjecture.MarksTransfer
open BinDigits Finset MarksBudget

variable {J X : ℕ}

theorem combine (hJ : 1 ≤ J) {δ : ℝ} (hd : 0 ≤ δ) (P : ℕ → U J → Prop)
    (each : ∀ k ∈ K J, ∃ bad : Finset (U J),
      (bad.card:ℝ) / Fintype.card (U J) ≤ δ ∧ ∀ u ∉ bad, P k u) :
    ∃ B : Finset (U J), (B.card:ℝ) / Fintype.card (U J) ≤ 5*δ ∧
      ∀ u ∉ B, ∀ k ∈ K J, P k u := by
  classical
  choose! bad size good using each
  let _ : Nonempty (U J) := BinDigits.nonempty hJ
  have pos : 0 < (Fintype.card (U J):ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨(K J).biUnion bad, ?_, ?_⟩
  · apply (div_le_iff₀ pos).mpr
    calc
      _ ≤ ∑ k ∈ K J, ((bad k).card:ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _k ∈ K J, δ * (Fintype.card (U J):ℝ) :=
        sum_le_sum fun k hk => (div_le_iff₀ pos).mp (size k hk)
      _ = ((K J).card:ℝ) * (δ * Fintype.card (U J)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_assoc (5:ℝ)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast MarksBudget.card J) (by positivity)
  · intro u hu k hk
    exact good k hk u (fun h => hu (mem_biUnion.mpr ⟨k,hk,h⟩))

theorem transfer (large : 1000000 ≤ J) (room : 2*3^(J-1) ≤ X)
    (S : Finset ℕ) (E : ℕ → ℕ) (inj : Set.InjOn E ↑S) (small : ∀ n ∈ S, E n < 20*X)
    (P : ℕ → U J → Prop)
    (each : ∀ k ∈ K J, ∃ bad : Finset (U J),
      (bad.card:ℝ) / Fintype.card (U J) ≤ (3:ℝ)^(-0.0001*(J:ℝ)) ∧ ∀ u ∉ bad, P k u) :
    ∃ missing : Finset ℕ, (missing.card:ℝ) ≤ 105*X*(3:ℝ)^(-0.0001*(J:ℝ)) ∧
      ∀ n ∈ S, n ∉ missing → ∀ k ∈ K J, P k (UnitTransfer.inverse (by omega : 1 ≤ J) (E n)) := by
  have hJ : 1 ≤ J := by omega
  let _ : Nonempty (U J) := BinDigits.nonempty hJ
  have pos : 0 < (Fintype.card (U J):ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨B,size,good⟩ := combine hJ (by positivity : 0 ≤ (3:ℝ)^(-0.0001*(J:ℝ))) P each
  let V := fun n => UnitTransfer.inverse hJ (E n)
  let missing := S.filter fun n => V n ∈ B
  have sub : missing ⊆ S := filter_subset _ _
  have h := UnitTransfer.transfer hJ room missing E V B
    (fun _ hi _ hj => inj (sub hi) (sub hj)) (fun n hn => small n (sub hn))
    (fun n _ => UnitTransfer.inverse_spec hJ (E n)) (fun _ hn => (mem_filter.mp hn).2)
  refine ⟨missing, ?_, ?_⟩
  · calc
      _ ≤ 21*(X:ℝ)*B.card / Fintype.card (U J) := by
        apply (le_div_iff₀ pos).mpr
        exact_mod_cast h
      _ = 21*(X:ℝ)*((B.card:ℝ) / Fintype.card (U J)) := mul_div_assoc _ _ _
      _ ≤ 21*(X:ℝ)*(5*(3:ℝ)^(-0.0001*(J:ℝ))) :=
        mul_le_mul_of_nonneg_left size (by positivity)
      _ = _ := by ring
  · intro n hn outside
    exact good (V n) (fun h => outside (mem_filter.mpr ⟨hn,h⟩))

#print axioms combine
#print axioms transfer
end CollatzConjecture.MarksTransfer

/-!
# The last transfer to the actual set of failing levels

One predicate on units is used both for the estimate at a fixed budget
and for the deterministic construction of a supply of lifts. The only
other loss counts threshold indices failing the drift inequality.
-/

namespace CollatzConjecture.MarksFinish
open ReferenceBlock ReferenceConstruct MarksBlock Filter Asymptotics Finset

open Classical in
noncomputable def failing (X : ℕ) : Finset ℕ :=
  (Ico X (2*X)).filter fun N =>
    ¬ Many N (low N (index X)) (high N (index X)) (wanted X)

open Classical in
noncomputable def driftBad (X : ℕ) : Finset ℕ :=
  (range (3*X+1)).filter fun r => ¬ Drift X r

theorem mem_failing {N X : ℕ} :
    N ∈ failing X ↔ (X ≤ N ∧ N < 2*X) ∧
      ¬ Many N (low N (index X)) (high N (index X)) (wanted X) := by
  simp only [failing, mem_filter, mem_Ico]

theorem mem_driftBad {X r : ℕ} :
    r ∈ driftBad X ↔ r ≤ 3*X ∧ ¬ Drift X r := by
  simp only [driftBad, mem_filter, mem_range, Nat.lt_succ_iff]

variable {P : ∀ J, ℕ → BinDigits.U J → Prop}
  (mass : ∀ N J, ∀ (_large : 1000000 ≤ J), J ≤ high N J →
    (∀ k ∈ MarksBudget.K J,
      P J k (UnitTransfer.inverse (by omega : 1 ≤ J) (E J N))) → Supply N J)
  (each : ∀ J, 1000000 ≤ J → ∀ k ∈ MarksBudget.K J,
    ∃ bad : Finset (BinDigits.U J),
      (bad.card:ℝ) / Fintype.card (BinDigits.U J) ≤ (3:ℝ)^(-0.0001*(J:ℝ)) ∧
        ∀ u ∉ bad, P J k u)

include mass each

/-- All levels outside one exceptional set have a supply, even when the
threshold and the reference word vary with the level. -/
theorem supplies {X J : ℕ} (large : 1000000 ≤ J) (lo : 3^(24*J) ≤ X) :
    ∃ missing : Finset ℕ, (missing.card:ℝ) ≤ 105*X*(3:ℝ)^(-0.0001*(J:ℝ)) ∧
      ∀ N ∈ Ico X (2*X), N ∉ missing → Supply N J := by
  obtain ⟨missing, loss, good⟩ := MarksTransfer.transfer large (period large lo)
    (Ico X (2*X)) (E J) (strict J).injective.injOn
    (fun _ hn => small large lo (mem_Ico.mp hn).2) (P J) (each J large)
  exact ⟨missing, loss, fun N hn outside =>
    mass N J large (depth lo (mem_Ico.mp hn).1) (good N hn outside)⟩

/-- Every failure in [X,2X) costs either a missing supply or one of at
most six levels charged to a single bad threshold. -/
theorem quantitative {X : ℕ} (large : 1000000 ≤ index X) :
    ((failing X).card:ℝ) ≤
      105*X*(3:ℝ)^(-0.0001*(index X:ℝ)) + 6*(driftBad X).card := by
  have hx : X ≠ 0 := by
    rintro rfl
    simp [index] at large
  have lo : 3^(24*index X) ≤ X := by
    rw [pow_mul]
    exact Nat.pow_log_le_self _ hx
  have hi : X < 3^(24*(index X+1)) := by
    rw [pow_mul]
    exact Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨missing, loss, good⟩ := supplies mass each large lo
  refine real_failures (missing := missing) large lo hi
    (fun _ hn => (mem_failing.mp hn).1) (fun _ hn => (mem_failing.mp hn).2)
    (fun N hn => good N (mem_Ico.mpr (mem_failing.mp hn).1)) ?_ loss
  intro r hr outside
  by_contra bad
  exact outside (mem_driftBad.mpr ⟨hr, bad⟩)

/-- The remaining asymptotic hypothesis concerns the drift indices. -/
theorem sublinear
    (sparse : (fun X => ((driftBad X).card:ℝ)) =o[atTop] fun X => (X:ℝ)) :
    (fun X => ((failing X).card:ℝ)) =o[atTop] fun X => (X:ℝ) := by
  have rise := growth (j := index) (index_scale.mono fun _ h => h.2)
  refine MarksBlock.sublinear rise ?_ sparse
  filter_upwards [rise.eventually (eventually_ge_atTop 1000000)] with X big
  exact quantitative mass each big

#print axioms supplies
#print axioms quantitative
#print axioms sublinear
end CollatzConjecture.MarksFinish

/-!
# Suffix ballot words give distinct residues

The restriction that every suffix has at least three I per D keeps
the shift divided by 3^L below 8/11. The last letter of a word is
then recovered by parity from the integer shift.
-/
namespace CollatzConjecture.MarkSize

open FitsShiftedInverse MarksBallot

private theorem size {L k n : ℕ} (balance : 3*(k+1) ≤ L) (len : n=L+k) :
    27^(k+1)*2^n ≤ 8*16^k*3^L := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le balance
  have x : n = 4*k+3+a := by omega
  rw [x, show 3*(k+1)+a=3*k+3+a by omega, pow_add _ _ a, pow_add (3:ℕ) _ a]
  rw [pow_add _ _ 3, pow_add (3:ℕ) _ 3, pow_mul, pow_mul, pow_succ]
  calc
    _ = 8*16^k*(27^k*27*2^a) := by ring
    _ ≤ 8*16^k*(27^k*27*3^a) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) a))

theorem step {L k n x : ℕ} (balance : 3*(k+1) ≤ L) (len : n=L+k)
    (hyp : 11*27^k*x+8*16^k*3^L ≤ 8*27^k*3^L) :
    11*27^(k+1)*(2^n+x)+8*16^(k+1)*3^L ≤ 8*27^(k+1)*3^L := by
  have u := size balance len
  rw [pow_succ, pow_succ]
  rw [pow_succ] at u
  linarith only [u,hyp]

theorem len (w : List Bool) : w.length = w.count true + w.count false := by
  exact (List.count_true_add_count_false w).symm

theorem invariant {w : List Bool} (h : Safe w) :
    11*27^(w.count false)*shift w+8*16^(w.count false)*3^(w.count true)
      ≤ 8*27^(w.count false)*3^(w.count true) := by
  induction w with
  | nil => norm_num [shift]
  | cons b w ih =>
    obtain ⟨hb,hw⟩ := (safe_cons b w).mp h
    specialize ih hw
    cases b with
    | false =>
      simp [shift] at hb ⊢
      exact step hb (len w) ih
    | true =>
      simp [shift, pow_succ]
      linarith only [ih]

theorem small {w : List Bool} (h : Safe w) : shift w < 3^(w.count true) := by
  have a := invariant h
  by_contra! bad
  have b := Nat.mul_le_mul_left (11*27^(w.count false)) bad
  have z : 0 < 27^(w.count false)*3^(w.count true) := by positivity
  have g : 0 ≤ 8*16^(w.count false)*3^(w.count true) := Nat.zero_le _
  linarith only [a,b,z,g]

theorem inject {w v : List Bool} {L k : ℕ} (tw : w.count true = L) (tv : v.count true = L)
    (fw : w.count false = k) (fv : v.count false = k)
    (sw : shift w < 3^L) (sv : shift v < 3^L) (he : shift w ≡ shift v [MOD 3^L]) : w=v := by
  apply FitsSlot.shift_unique
  · rw [len w, len v, tw,tv,fw,fv]
  · rw [tw,tv]
  · exact (Nat.mod_eq_of_lt sw).symm.trans (Eq.trans he (Nat.mod_eq_of_lt sv))

theorem distinct {L k : ℕ} :
    Set.InjOn (fun w => shift w % 3^L) ↑(words L k) := by
  intro w hw v hv same
  obtain ⟨a,b,c⟩ := mem hw
  obtain ⟨d,e,f⟩ := mem hv
  exact inject b e c f (b ▸ small a) (e ▸ small d) same

#print axioms distinct
#print axioms small
#print axioms step
#print axioms inject
end CollatzConjecture.MarkSize

/-!
# Placement of the extra doubles before a base word

A block contains q+1 odds and one double. Building blocks from the
right ensures that every position has a fixed number of later steps.
-/
namespace CollatzConjecture.MarkPlacement
open FitsShiftedInverse ReferenceData

def front (q : ℕ) (p : Bool) := if p then 0 else q
def back (q : ℕ) (p : Bool) := 1+(if p then q else 0)

theorem split (q : ℕ) (p : Bool) : front q p + back q p = q+1 := by
  cases p <;> simp [front,back]
  omega

def grow (q : ℕ) (p : Bool) (w : List Bool) :=
  List.replicate (front q p) true ++ false :: (List.replicate (back q p) true ++ w)

theorem copies (a : ℕ) (w : List Bool) :
    shift (List.replicate a true ++ w) = 3^a*shift w := by
  induction a with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, shift, ih, pow_succ];ring

theorem more (q : ℕ) (p : Bool) (w : List Bool) :
    (grow q p w).count true = w.count true + (q+1) ∧
    (grow q p w).count false = w.count false + 1 := by
  have := split q p
  simp [grow,List.count_replicate]
  omega

theorem plus (q : ℕ) (p : Bool) (w : List Bool) :
    shift (grow q p w) =
    3^(q+1)*shift w + 3^(front q p)*2^(back q p+w.length) := by
  unfold grow
  rw [copies, shift, copies, List.length_append, List.length_replicate,
    mul_add, ← mul_assoc, ← pow_add, split, add_comm]

def chain (q : ℕ) (p : ℕ → Bool) (w : List Bool) : ℕ → List Bool
  | 0 => w
  | n+1 => grow q (p n) (chain q p w n)

theorem counts (q : ℕ) (p : ℕ → Bool) (w : List Bool) (n : ℕ) :
    (chain q p w n).count true = w.count true+n*(q+1) ∧
    (chain q p w n).count false = w.count false+n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, (more _ _ _).1, (more _ _ _).2, ih.1, ih.2, Nat.succ_mul]
    omega

noncomputable def norm (u : ℕ) (w : List Bool) : ℝ :=
  u*(shift w:ℝ)/3^(w.count true)

noncomputable def term (u s c : ℕ) : ℝ := u*(2:ℝ)^(s+c)/3^s

theorem shifted (u q : ℕ) (p : Bool) (w : List Bool) :
    norm u (grow q p w) = norm u w +
    term u (w.count true + back q p) (w.count false) := by
  unfold norm term
  rw [plus, (more q p w).1, MarkSize.len, ← split q p]
  push_cast
  simp only [pow_add]
  field_simp

theorem value (u q : ℕ) (p : ℕ → Bool) (w : List Bool) (n : ℕ) :
    norm u (chain q p w n) = norm u w +
    ∑ j ∈ Finset.range n, term u (w.count true+j*(q+1)+back q (p j)) (w.count false+j) := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, shifted, (counts q p w n).1, (counts q p w n).2,
        ih, Finset.sum_range_succ, add_assoc]

def suffix (a q : ℕ) (p : ℕ → Bool) (w : List Bool) (n : ℕ) :=
  List.replicate a true ++ chain q p w n

theorem tail (u a q : ℕ) (p : ℕ → Bool) (w : List Bool) (n : ℕ) :
    norm u (suffix a q p w n) = norm u (chain q p w n) := by
  unfold suffix norm
  rw [copies, List.count_append, List.count_replicate]
  simp only [beq_self_eq_true, ite_true,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp

theorem prepend (u : ℕ) (w t s : List Bool) :
    u*(adjust w (t++s):ℝ)/3^((t++s).count true) =
    u*(2:ℝ)^s.length*adjust w t/3^((t++s).count true) + norm u s := by
  unfold adjust norm
  rw [shift_append, List.length_append,List.count_append]
  push_cast
  simp only [pow_add]
  field_simp
  ring

#print axioms prepend
#print axioms value
#print axioms tail
end CollatzConjecture.MarkPlacement

/-!
# From a small open arc to integer lifts

The height and all choices before the last word are fixed while we
vary the word. Common factors cancel before decoding it by parity.
-/
namespace CollatzConjecture.MarkLift
open FitsShiftedInverse ReferenceData MarksBallot MarkPlacement

theorem integer {M h v A : ℕ} {m : ℤ}
    (lo : 0 < (v:ℝ)*A/3^(M+h)+m)
    (hi : (v:ℝ)*A/3^(M+h)+m < 9/3^(h+2)) :
    ∃ a : ℕ, 0 < a ∧ a < 3^M ∧ a ≡ v*A [MOD 3^(M+h)] := by
  let z := (v:ℤ)*A+m*3^(M+h)
  have hlo : (0:ℤ) < z := by
    have u : -(m:ℝ) < (v:ℝ)*A/3^(M+h) := by linarith only [lo]
    have x := (lt_div_iff₀ (by positivity)).mp u
    have y : (0:ℝ) < (v:ℝ)*A+m*3^(M+h) := by linarith only [x]
    exact_mod_cast y
  have hhi : z < 3^M := by
    have x := (div_lt_iff₀ (by positivity)).mp (lt_sub_iff_add_lt.mpr hi)
    have eq : (9/(3:ℝ)^(h+2))*3^(M+h)=3^M := by
      rw [pow_add,pow_add]
      field_simp
      ring
    rw [sub_mul,eq] at x
    have y : (v:ℝ)*A+m*3^(M+h) < 3^M := by linarith only [x]
    exact_mod_cast y
  refine ⟨z.toNat, by omega, ?_, ?_⟩
  · exact_mod_cast (show (z.toNat:ℤ) < 3^M by rw [Int.toNat_of_nonneg hlo.le];exact hhi)
  · apply Nat.modEq_iff_dvd.mpr
    rw [Int.toNat_of_nonneg hlo.le]
    refine ⟨-m, ?_⟩
    unfold z
    push_cast
    ring

theorem hit {M h v E A : ℕ} {m : ℤ}
    (inv : 2^E*v ≡ 1 [MOD 3^(M+h)])
    (lo : 0 < (v:ℝ)*A/3^(M+h)+m)
    (hi : (v:ℝ)*A/3^(M+h)+m < 9/3^(h+2)) :
    ∃ a : ℕ, 0 < a ∧ a < 3^M ∧ 2^E*a ≡ A [MOD 3^(M+h)] := by
  obtain ⟨a,pos,small,r⟩ := integer lo hi
  refine ⟨a,pos,small,(r.mul_left _).trans ?_⟩
  rw [← mul_assoc]
  simpa only [one_mul] using inv.mul_right A

theorem unique {w t x y : List Bool} {L k N a : ℕ}
    (hx : x ∈ words L k) (hy : y ∈ words L k)
    (one : Hit N a w (t++x)) (two : Hit N a w (t++y)) : x=y := by
  obtain ⟨sx,tx,fx⟩ := mem hx
  obtain ⟨sy,ty,fy⟩ := mem hy
  unfold Hit adjust at one two
  rw [List.length_append,List.count_append,tx,shift_append,MarkSize.len x,tx,fx,
      pow_add (3:ℕ) (t.count true) L] at one
  rw [List.length_append,List.count_append,ty,shift_append,MarkSize.len y,ty,fy,
      pow_add (3:ℕ) (t.count true) L] at two
  have eq := Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_left_cancel' _ (one.symm.trans two))
  exact MarkSize.inject tx ty fx fy (tx ▸ MarkSize.small sx) (ty ▸ MarkSize.small sy)
    (Nat.ModEq.mul_left_cancel' (by positivity) eq)

theorem factor (a q : ℕ) (p : ℕ → Bool) (x : List Bool) (n : ℕ) :
    suffix a q p x n = suffix a q p [] n ++ x := by
  have split : chain q p x n = chain q p [] n ++ x := by
    induction n with
    | zero => simp [chain]
    | succ n ih => simp [chain, grow, ih]
  unfold suffix
  rw [split,List.append_assoc]

#print axioms hit
#print axioms unique
#print axioms factor
end CollatzConjecture.MarkLift

/-!
# Connection of the ballot words and binary shifts to integer lifts

The same exceptional set works for every translation. Thus a different
minimizer can be used at every level, without conditioning on its digits.
-/
namespace CollatzConjecture.MarkJoin
open FitsShiftedInverse ReferenceData MarksBallot MarkPlacement
open BinDigits BinCoverage MarksBudget ReferenceBlock ReferenceBudget
open Finset

abbrev Family (d b : ℕ) := ↥(words d b)

def mark (d b : ℕ) (i : Family d b) : ℕ := shift i.val

def P (J b : ℕ) (u : U J) : Prop := Good (L J) (q J) b (mark (L J) b) u

theorem each (J : ℕ) (large : 1000000 ≤ J) (b : ℕ) (member : b ∈ K J) :
    ∃ bad : Finset (U J), (bad.card:ℝ) / Fintype.card (U J) ≤
      (3:ℝ)^(-0.0001*(J:ℝ)) ∧ ∀ u ∉ bad, P J b u := by
  obtain ⟨hq,ql,dim⟩ := dimensions large
  obtain ⟨lower,upper⟩ := rate_of_mem large member
  have pos : (0:ℝ) < ((words (L J) b).card:ℝ) / (2*3^(q J)) :=
    lt_of_lt_of_le (by positivity) lower
  have non : 0 < (words (L J) b).card := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at pos
    simp at pos
  let _ : Nonempty (Family (L J) b) := (card_pos.mp non).to_subtype
  have sm : ∀ i, mark (L J) b i < 3^(L J) := by
    intro i
    obtain ⟨sw,tw,_⟩ := MarksBallot.mem i.property
    exact (MarkSize.small sw).trans_eq (congrArg (fun t => (3:ℕ)^t) tw)
  have inj : Function.Injective (mark (L J) b) := by
    intro x y eq
    exact Subtype.ext (MarkSize.distinct x.property y.property
      (congrArg (fun z => z%3^(L J)) eq))
  obtain ⟨bad,bound,good⟩ := coverage hq ql dim b _ sm inj
  rw [Fintype.card_coe] at bound
  exact ⟨bad,bound.trans upper,good⟩

def extend (p : Fin 4 → Bool) (i : ℕ) := if h : i < 4 then p ⟨i,h⟩ else false

theorem translated {d b : ℕ} (x : Family d b) (p : Fin 4 → Bool) (a q v : ℕ) :
    MarkPlacement.norm v (suffix a q (extend p) x.val 4) =
      moved d q b v (mark d b x) p := by
  obtain ⟨_,tx,fx⟩ := MarksBallot.mem x.property
  rw [tail,value,MarkPlacement.norm,tx,fx,moved, ← Fin.sum_univ_eq_sum_range]
  unfold mark
  congr 1
  refine sum_congr rfl ?_
  intro j _
  simp [term,back,BinArc.depth,extend,add_assoc]

theorem stats {d b : ℕ} (x : Family d b) (p : Fin 4 → Bool) (a q : ℕ) :
    let s := suffix a q (extend p) x.val 4
    s.count true = a + (d+4*(q+1)) ∧ s.count false = b+4 := by
  obtain ⟨_,tx,fx⟩ := MarksBallot.mem x.property
  obtain ⟨c,e⟩ := counts q (extend p) x.val 4
  simp [suffix,List.count_replicate,c,e,tx,fx]

theorem compatible {J I v E : ℕ} (hj : 1 ≤ J) (hi : J ≤ I) (inv : 2^E*v ≡ 1 [MOD 3^I]) :
    v%3^J = (UnitTransfer.inverse hj E).val.val := by
  have other := UnitTransfer.inverse_spec hj E
  have same := Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left J).pow_right E)
    ((inv.of_dvd (pow_dvd_pow (3:ℕ) hi)).trans other.symm)
  exact Eq.trans same (Nat.mod_eq_of_lt (UnitTransfer.inverse hj E).val.isLt)

#print axioms each
#print axioms translated
#print axioms compatible
end CollatzConjecture.MarkJoin

/-!
# The growing window for first affordable contact over all heights

All arithmetic of the four binary shifts, price and size is internal.
The remaining asymptotic input is a count of reference indices with
small drift. The quantitative inequality does not assume that input.
-/
namespace CollatzConjecture.MarkMass
open ReferenceData ReferenceBlock ReferenceBest ReferenceBudget
open MarksBudget MarksBlock MarkJoin MarkPlacement BinCoverage
open Finset Filter Asymptotics

theorem mass (N J : ℕ) (large : 1000000 ≤ J) (deep : J ≤ high N J)
    (good : ∀ b ∈ K J, P J b (UnitTransfer.inverse (by omega : 1 ≤ J) (E J N))) :
    Supply N J := by
  classical
  intro r w t z _ _ _ _ ht dbl window space _
  let b := k N J r
  have hj : 1 ≤ J := by omega
  have hi : 1 ≤ high N J := by omega
  obtain ⟨money,member⟩ := budget large window
  change best r+4+b=total (high N J) at money
  let v := (UnitTransfer.inverse hi (E J N)).val.val
  have inv : 2^(E J N)*v ≡ 1 [MOD 3^(high N J)] := UnitTransfer.inverse_spec hi _
  let a := high N J-r-J
  let y := (v:ℝ)*2^((high N J-r)+(b+4))*adjust w t/3^(high N J)
  obtain ⟨p,S,many,hit⟩ := good b member v (compatible hj deep inv) y
  let s (i : Family (L J) b) := suffix a (q J) (extend p) i.val 4
  have scount : ∀ i, (s i).count true = high N J-r ∧ (s i).count false = b+4 := by
    intro i
    obtain ⟨od,db⟩ := stats i p a (q J)
    rw [(dimensions large).2.2] at od
    exact ⟨od.trans (by unfold a;omega),db⟩
  have exists_hit : ∀ i ∈ S, ∃ u : ℕ, 0 < u ∧ u < 3^(N+5) ∧ Hit N u w (t++s i) := by
    intro i hiS
    obtain ⟨m,lo,up⟩ := hit i hiS
    obtain ⟨ct,cf⟩ := scount i
    have odds : (t++s i).count true = high N J := by
      rw [List.count_append,ht,ct];omega
    have len : (s i).length = high N J-r+(b+4) := by rw [MarkSize.len,ct,cf]
    have ex : 4*N+102+(w.count false+(t++s i).length) = E J N := by
      rw [List.length_append,len,MarkSize.len t,ht]
      unfold E
      omega
    have changeVal : (v:ℝ)*adjust w (t++s i)/3^(high N J) =
        y + moved (L J) (q J) b v (mark (L J) b i) p := by
      have eq := prepend v w t (s i)
      rw [odds,len,show MarkPlacement.norm v (s i) = _ from translated i p a (q J) v] at eq
      exact eq
    rw [← changeVal] at lo up
    obtain ⟨u,pu,small,hitu⟩ := MarkLift.hit (M := N+5) (h := h J) inv lo up
    refine ⟨u,pu,small,?_⟩
    unfold Hit
    rw [ex,odds]
    exact hitu
  choose! f hf using exists_hit
  have unique : Set.InjOn f ↑S := by
    intro i hi' j hj' same
    have one := (hf i hi').2.2
    have two := (hf j hj').2.2
    rw [same] at one
    unfold s at one two
    rw [MarkLift.factor,← List.append_assoc] at one two
    exact Subtype.ext (MarkLift.unique i.property j.property one two)
  refine ⟨S.image f,?_,?_⟩
  · rw [card_image_of_injOn unique]
    rw [Fintype.card_coe] at many
    refine (rate_of_mem large member).1.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    rw [mul_comm]
    exact_mod_cast many
  · intro u hu
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hu
    obtain ⟨pu,su,hit'⟩ := hf i hi'
    obtain ⟨ct,cf⟩ := scount i
    exact ⟨pu,su,s i,ct,by omega,hit'⟩

open MarksFinish

theorem quantitative {X : ℕ} (large : 1000000 ≤ index X) :
    ((failing X).card:ℝ) ≤
      105*X*(3:ℝ)^(-0.0001*(index X:ℝ)) + 6*(driftBad X).card :=
  MarksFinish.quantitative (P := P) mass each large

theorem growing (sparse : (fun X => ((driftBad X).card:ℝ)) =o[atTop] fun X => (X:ℝ)) :
    (fun X => ((failing X).card:ℝ)) =o[atTop] fun X => (X:ℝ) :=
  MarksFinish.sublinear (P := P) mass each sparse

#print axioms mass
#print axioms quantitative
#print axioms growing
end CollatzConjecture.MarkMass
