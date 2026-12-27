import Collatz.Community.Ledger.IteratedTowerMeetings
import Collatz.Community.Ledger.OriginalMeetingClockShares

/-!
# Independent ordinary clocks on the original two arms after a long common odd run

The original arms approach adjacent crests from a common long odd run.
Their terminal meeting has a positive, small shifted affine remainder.
It cannot occur in the portion of the odd run divisible by the corresponding
power of three. Its size excludes all earlier values before that portion.
This transfers independent-clock optimality back across the entire run,
including when the meeting time exceeds the original parent's bit length.
-/
namespace CollatzConjecture.OriginalRelayClockSeparation

open Function
open TriplingProfile214ThickOriginalS (T even_step odd_run_endpoint worst_halvings)
open TowerClockChart (FirstPair)
open private shifted_digits from Collatz.Community.Ledger.OrdinaryAffineMeetingClocks
open private slopes from Collatz.Community.Ledger.OriginalMeetingClockDichotomy
open private double_bound from Collatz.Community.Ledger.OriginalMeetingClockShares
open private swap_delay from Collatz.Community.Ledger.IteratedTowerMeetings

/-- The two clocks are independent throughout the entire closed square. -/
def Exact (B J : ℕ) := ∀ i j : ℕ, i≤J → j≤J →
    (T^[i] B=T^[j] (9*B-1) ↔ i=J ∧ j=J)

private theorem power_gain {q g : ℕ} (deep : 2*q≤g) : 2^(g+q)≤3^g := by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le deep
  rw [pow_add (2:ℕ) (2*q+a) q,pow_add (2:ℕ) (2*q) a,pow_add (3:ℕ),pow_mul,pow_mul]
  calc _ = (2^2*2)^q*2^a := by rw [mul_pow];ring
       _ ≤ (3^2)^q*3^a := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) q)
         (Nat.pow_le_pow_left (by decide) a)

/-- After any positive number of steps from an odd crest minus one,
the shifted ordinate loses divisibility by the corresponding power of three. -/
theorem terminal_misses {c q z : ℕ} (odd : Odd c) (pos : 0<q) (dvd : 3^q∣c)
    (hit : T^[q] (c-1)=z) : ¬3^q∣z+1 := by
  obtain ⟨b,rfl⟩:=odd
  obtain ⟨h,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  have start : T (2*b+1-1)=b := by rw [Nat.add_sub_cancel,even_step]
  have finish : T^[h] b=z := by simpa only [iterate_succ_apply,start] using hit
  obtain ⟨v,small,digits⟩:=shifted_digits b (i:=h) (m:=h) le_rfl
  simp only [Nat.sub_self,pow_zero,one_mul] at digits
  change 2^h*(T^[h] b+1)=shortcutSlope h b*(b+1)+v at digits
  rw [finish] at digits
  let d:=shortcutSlope h b+2*v
  have dp : 0<d := by have hpos:=shortcutSlope_pos h b;dsimp [d];omega
  have db : d<3^(h+1) := by have cap:=(slopes h b).2;dsimp [d];rw [pow_succ];omega
  have shifted : 2^(h+1)*(z+1)=shortcutSlope h b*(2*b+1)+d := by
    rw [pow_succ,show 2^h*2*(z+1)=2*(2^h*(z+1)) by ring,digits]
    dsimp only [d];ring
  intro wrong
  have all : 3^(h+1)∣shortcutSlope h b*(2*b+1)+d :=
    shifted ▸ wrong.trans (dvd_mul_left _ _)
  have rem : 3^(h+1)∣d := (Nat.dvd_add_iff_right (dvd.trans (dvd_mul_left _ _))).mpr all
  exact (Nat.not_dvd_of_pos_of_lt dp db) rem

private theorem odd_prefix {x g a : ℕ} (ap : 0<a) (ent : T^[16] x=2^g*a-1) (i : ℕ) (le : i≤g) :
    T^[i+16] x+1=3^i*(2^(g-i)*a) := by
  rw [iterate_add_apply,ent,show 2^g*a=2^i*(2^(g-i)*a) by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le],
    odd_run_endpoint i (2^(g-i)*a) (by positivity),Nat.sub_add_cancel
      (show 1≤3^i*(2^(g-i)*a) from Nat.succ_le_of_lt (by positivity))]

private theorem no_previous {B g w q z x a : ℕ} (ap : 0<a)
    (ent : T^[16] x=2^g*a-1) (small : x≤9*B)
    (cash : 2^q*(2^(q+16)*(9*B+1))≤3^(g+2)*w-1)
    (floor : 3^(g+2)*w-1≤2^q*z) (miss : ¬3^q∣z+1)
    (tail : ∀ b<q, T^[b+(g+16)] x≠z) :
    ∀ i<(g+16)+q, T^[i] x≠z := by
  intro i hi eq
  by_cases early : i≤q+16
  · have bound: T^[i] x+1≤2^(q+16)*(9*B+1) :=
      (double_bound i x).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) early) (by omega))
    rw [eq] at bound
    have last:=Nat.le_of_mul_le_mul_left (cash.trans floor) (by positivity : 0<(2:ℕ)^q)
    omega
  by_cases middle : i≤g+16
  · let b:=i-16
    have shape : i=b+16 := by dsimp only [b];omega
    have endpoint := odd_prefix ap ent b (by dsimp only [b];omega)
    rw [←shape,eq] at endpoint
    exact miss (endpoint ▸ (pow_dvd_pow (3:ℕ) (show q≤b by dsimp only [b];omega)).trans
      (dvd_mul_right _ _))
  · let b:=i-(g+16)
    have shape : i=b+(g+16) := by dsimp only [b];omega
    exact tail b (by dsimp only [b];omega) (shape ▸ eq)

private theorem unique_square {x y J z : ℕ} (hit : FirstPair x y J z)
    (nx : ∀ i<J, T^[i] x≠z) (ny : ∀ j<J, T^[j] y≠z) {i j : ℕ} (il : i≤J) (jl : j≤J) :
    T^[i] x=T^[j] y ↔ i=J ∧ j=J := by
  constructor
  · intro meet
    have force {u v a b : ℕ} (lt : a<b) (le : b≤J) (e : T^[a] u=T^[b] v)
        (last : T^[J] v=z) (fresh : ∀ i<J, T^[i] u≠z) : False := by
      apply fresh (J-b+a) (by omega)
      rw [iterate_add_apply,e,←iterate_add_apply,Nat.sub_add_cancel le,last]
    have parity : i=j := by
      rcases lt_trichotomy i j with lt|eq|gt
      · exact (force lt jl meet hit.upper nx).elim
      · exact eq
      · exact (force gt il meet.symm hit.lower ny).elim
    subst j
    have endtime : i=J := by by_contra ne;exact hit.earlier i (by omega) meet
    exact ⟨endtime,endtime⟩
  · rintro ⟨rfl,rfl⟩;exact hit.lower.trans hit.upper.symm

private theorem initial_cash {B g w q : ℕ} (wp : 0<w) (deep : 4*q+64≤g)
    (row : 27*B+7282=2^(16+g)*w) :
    2^q*(2^(q+16)*(9*B+1))≤3^(g+2)*w-1 := by
  have small : 9*B+1≤2^(16+g)*w := by omega
  have powers : 2^q*(2^(q+16)*(2^(16+g)*w))=2^(g+(2*q+32))*w := by
    rw [show g+(2*q+32)=q+((q+16)+(16+g)) by omega,
      pow_add (2:ℕ) q ((q+16)+(16+g)),pow_add (2:ℕ) (q+16) (16+g)]
    ring
  calc _ ≤ 2^q*(2^(q+16)*(2^(16+g)*w)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
       _ = 2^(g+(2*q+32))*w := powers
       _ ≤ 3^g*w := Nat.mul_le_mul_right _ (power_gain (by omega))
       _ ≤ 3^(g+2)*w-1 := by
         have pos : 0<3^g*w := by positivity
         rw [show 3^(g+2)*w=9*(3^g*w) by ring]
         omega

set_option maxHeartbeats 600000 in
/-- A sufficiently long initial odd run transfers the unique least maximum
of the two independent clocks from the terminal tower to the original parent. -/
theorem original {B g w q z : ℕ} (odd : Odd w) (qp : 0<q) (deep : 4*q+64≤g)
    (row : 27*B+7282=2^(16+g)*w)
    (endpair : FirstPair (3^(g+2)*w-1) (3*(3^(g+2)*w)-1) q z) :
    FirstPair B (9*B-1) (g+16+q) z ∧ Exact B (g+16+q) := by
  let c:=3^(g+2)*w
  have wp : 0<w := by obtain ⟨a,h⟩:=odd;omega
  have cp : 0<c := by dsimp only [c];positivity
  have qg : q≤g+2 := by omega
  have cash:=initial_cash wp deep row
  have ent:=SparseRow6138Meeting.arms_at_sixteen (B:=B) (v:=2^g*w) (by
    rw [row,pow_add,Nat.mul_assoc];rfl)
  have entL : T^[16] B=2^g*(27*w)-1 := ent.1.trans (congrArg (·-1) (by ring))
  have entU : T^[16] (9*B-1)=2^g*(9*w)-1 := ent.2.trans (congrArg (·-1) (by ring))
  have through {x a : ℕ} (p : 0<a) (start : T^[16] x=2^g*a-1) :
      T^[g+16] x=3^g*a-1 :=
    (iterate_add_apply T g 16 x).trans ((congrArg (T^[g]) start).trans (odd_run_endpoint g a p))
  have lo : T^[g+16] B=3*c-1 := (through (x:=B) (a:=27*w) (by positivity) entL).trans
    (congrArg (·-1) (show 3^g*(27*w)=3*c by dsimp only [c];ring))
  have up : T^[g+16] (9*B-1)=c-1 := (through (x:=9*B-1) (a:=9*w) (by positivity) entU).trans
    (congrArg (·-1) (show 3^g*(9*w)=c by dsimp only [c];ring))
  have first:=swap_delay (x:=B) (y:=9*B-1) (p:=g+16) (d:=c) qp lo up endpair
  have s : 3^q∣c := (pow_dvd_pow 3 qg).trans (dvd_mul_right _ w)
  have miss:=terminal_misses ((Odd.pow (by decide : Odd (3:ℕ))).mul odd) qp s endpair.lower
  have floor : c-1≤2^q*z := (worst_halvings (c-1) q).trans_eq (congrArg (2^q*·) endpair.lower)
  have big : 3^q≤c := (Nat.pow_le_pow_right (by decide) qg).trans
    (Nat.le_mul_of_pos_right _ wp)
  have unique {a b : ℕ} (la : a≤q) (lb : b≤q) :
      T^[a] (c-1)=T^[b] (3*c-1) ↔ a=q ∧ b=q :=
    OrdinaryAffineMeetingClocks.tower_optimal (by decide : Odd (3:ℕ)) big
      (endpair.lower.trans endpair.upper.symm) endpair.earlier la lb
  have nleft : ∀ j<g+16+q, T^[j] B≠z := by
    apply no_previous (B:=B) (x:=B) (a:=27*w) (by positivity) entL (Nat.le_mul_of_pos_left _ (by decide)) cash floor miss
    intro b bl e
    rw [iterate_add_apply,lo] at e
    have eq:=(unique le_rfl bl.le).mp (endpair.lower.trans e.symm)
    exact bl.ne eq.2
  have nright : ∀ j<g+16+q, T^[j] (9*B-1)≠z := by
    apply no_previous (B:=B) (x:=9*B-1) (a:=9*w) (by positivity) entU (Nat.sub_le _ _) cash floor miss
    intro b bl e
    rw [iterate_add_apply,up] at e
    have eq:=(unique bl.le le_rfl).mp (e.trans endpair.upper.symm)
    exact bl.ne eq.1
  exact ⟨first,fun _ _ il jl => unique_square first nleft nright il jl⟩

#print axioms terminal_misses
#print axioms original
end CollatzConjecture.OriginalRelayClockSeparation
