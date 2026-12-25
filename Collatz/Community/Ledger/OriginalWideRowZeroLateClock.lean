import Collatz.Community.Ledger.TriplingProfile214ThickOriginalS
import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

/-! # Incoming odd steps after the crest of a row-zero source

At the end of an odd tower the shifted value is 3^r times its cofactor.
Subsequent steps lose at most a factor of two each. On the partner's
side each odd step multiplies its shifted value by exactly 3/2 and
each even step weakly decreases it. These estimates apply at arbitrary
partner clocks, for every smaller source of the wide progression.
-/
namespace CollatzConjecture.OriginalWideRowZeroLateClock

open Function
open TriplingPhysicalBitHorizonWords (Route odds itinerary)
open TriplingProfile214ThickOriginalS (odd_run_endpoint worst_halvings)
local notation "T" => shortcutStep
set_option Elab.async false

private theorem gain (j p : ℕ) :
    2^(shortcutOddCount j p)*(T^[j] p+1)≤3^(shortcutOddCount j p)*(p+1) := by
  induction j generalizing p with
  | zero => simp [shortcutOddCount]
  | succ j ih =>
    by_cases even : Even p
    · rw [shortcutOddCount,ite_eq_left even,Nat.add_zero,iterate_succ_apply]
      have small : T p+1≤p+1 := by rw [shortcutStep,ite_eq_left even];omega
      exact (ih (T p)).trans (Nat.mul_le_mul_left _ small)
    · rw [shortcutOddCount,ite_eq_right even,iterate_succ_apply,pow_succ,pow_succ]
      have step : 2*(T p+1)=3*(p+1) := by
        rw [shortcutStep,ite_eq_right even];rw [Nat.even_iff] at even;omega
      calc
        _=2*(2^(shortcutOddCount j (T p))*(T^[j] (T p)+1)) := by ring
        _≤2*(3^(shortcutOddCount j (T p))*(T p+1)) := Nat.mul_le_mul_left 2 (ih (T p))
        _=3^(shortcutOddCount j (T p))*(2*(T p+1)) := by ring
        _=_ := by rw [step];ring

/-- The exact odd-step gain is retained even after arbitrarily many
ordinary steps on either leg of the meeting. -/
theorem tower_scaled {n p h r w t j : ℕ} (wp : 0<w) (entry : T^[h] n=2^r*w-1)
    (small : p+1≤2^r*w) (late : h+r≤t) (hit : T^[j] p=T^[t] n) :
    3^r*2^(shortcutOddCount j p)≤2^(t-h)*3^(shortcutOddCount j p) := by
  let s:=t-(h+r)
  let o:=shortcutOddCount j p
  let z:=T^[t] n
  have crest : T^[r+h] n=3^r*w-1 := by rw [iterate_add_apply,entry,odd_run_endpoint r w wp]
  have top : T^[s] (3^r*w-1)=z := by
    rw [←crest,←iterate_add_apply,show s+(r+h)=t by dsimp [s];omega]
  have down:=worst_halvings (3^r*w-1) s
  rw [top] at down
  have floor : 3^r*w≤2^s*(z+1) := by
    have nonzero : 0<3^r*w := by positivity
    have powpos : 0<(2:ℕ)^s := by positivity
    rw [Nat.mul_add,Nat.mul_one];omega
  have up : 2^o*(z+1)≤3^o*(p+1) := by
    change 2^o*(T^[t] n+1)≤3^o*(p+1)
    rw [←hit];exact gain j p
  apply Nat.le_of_mul_le_mul_right _ wp
  calc
    (3^r*2^o)*w = 2^o*(3^r*w) := by ring
    _ ≤ 2^o*(2^s*(z+1)) := Nat.mul_le_mul_left _ floor
    _ = 2^s*(2^o*(z+1)) := by ring
    _ ≤ 2^s*(3^o*(p+1)) := Nat.mul_le_mul_left _ up
    _ ≤ 2^s*(3^o*(2^r*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
    _ = (2^(t-h)*3^o)*w := by rw [show t-h=s+r by dsimp [s];omega,pow_add];ring

/-- A joint budget on the target clock and the incoming odd count,
with no bound on the length of the incoming orbit. -/
theorem tower {n p h r w t j : ℕ} (wp : 0<w) (entry : T^[h] n=2^r*w-1)
    (small : p+1≤2^r*w) (late : h+r≤t) (hit : T^[j] p=T^[t] n) :
    3^r≤2^(t-h+shortcutOddCount j p) := by
  let o:=shortcutOddCount j p
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(2:ℕ)^o)
  calc
    3^r*2^o ≤ 2^(t-h)*3^o := tower_scaled wp entry small late hit
    _ ≤ 2^(t-h)*4^o := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(t-h+o)*2^o := by rw [pow_add,show (4:ℕ)=2*2 by decide,mul_pow];ring

theorem tower_word {n p h r w t : ℕ} {W : List Bool}
    (wp : 0<w) (entry : T^[h] n=2^r*w-1) (small : p+1≤2^r*w)
    (late : h+r≤t) (hit : Route W p (T^[t] n)) : 3^r≤2^(t-h+odds W) := by
  obtain ⟨physical,num⟩:=itinerary hit
  simpa only [num] using tower wp entry small late physical

theorem wide_entry {k r w : ℕ} (row : 77+2187*k=2^r*w) : T^[7] (39+1152*k)=2^r*w-1 := by
  rw [show 39+1152*k=39+2^7*(9*k) by omega,shortcutIterate_add_pow,show T^[7] 39=76 by decide,
    show shortcutSlope 7 39=243 by decide,←row]
  omega

theorem source_size {m w k : ℕ} (row : 77+2187*k=2^(1000*m)*w) (cap : w<2^(250*m+1)) :
    (39+1152*k).size≤1250*m+1 := by
  apply Nat.size_le.mpr
  calc
    39+1152*k < 2^(1000*m)*w := by omega
    _ < 2^(1000*m)*2^(250*m+1) := Nat.mul_lt_mul_of_pos_left cap (by positivity)
    _ = 2^(1250*m+1) := by rw [←pow_add];congr 1;omega

private theorem inputs {m w k p : ℕ}
    (row : 77+2187*k=2^(1000*m)*w) (small : p<39+1152*k) : 0<w ∧ p+1≤2^(1000*m)*w := by
  exact ⟨Nat.pos_of_ne_zero (fun eq=>by simp [eq] at row),by omega⟩

theorem wide_late {m w k p t j : ℕ} (hm : 1≤ m) (row : 77+2187*k=2^(1000*m)*w)
    (small : p<39+1152*k) (late : 7+1000*m≤t) (hit : T^[j] p=T^[t] (39+1152*k)) :
    1584*m+7<t+shortcutOddCount j p := by
  obtain ⟨wp,sm⟩:=inputs row small
  have power : 2^(1584*m)<3^(1000*m) := by
    rw [pow_mul,pow_mul];exact Nat.pow_lt_pow_left (by decide +kernel) (by omega)
  have exp:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (power.trans_le (tower wp (wide_entry row) sm late hit))
  omega

private theorem monotone_ratio {a b : ℕ} (h : a≤b) : 3^a*2^b≤3^b*2^a := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add]
  calc
    _=(3^a*2^a)*2^d := by ring
    _≤(3^a*2^a)*3^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _=_ := by ring

private theorem raise_budget {r t o b : ℕ} (raw : 3^r*2^o≤2^t*3^o) (small : o≤b) :
    3^r*2^b≤2^t*3^b := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(2:ℕ)^o)
  calc
    (3^r*2^b)*2^o = (3^r*2^o)*2^b := by ring
    _≤(2^t*3^o)*2^b := Nat.mul_le_mul_right _ raw
    _=2^t*(3^o*2^b) := by ring
    _≤2^t*(3^b*2^o) := Nat.mul_le_mul_left _ (monotone_ratio small)
    _=_ := by ring

private theorem gap (m : ℕ) :
    2^(1250*m)*3^(572*m+10)<(3^(1000*m)*2^(572*m+10))*2^6 := by
  have base : 2^(678*m)≤3^(428*m) := by
    rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide +kernel) _
  have gain : 2^(678*m)*3^10<3^(428*m)*2^16 :=
    (Nat.mul_le_mul_right (3^10) base).trans_lt
      (Nat.mul_lt_mul_of_pos_left (by decide : (3:ℕ)^10<2^16) (by positivity))
  have common : 0<2^(572*m)*3^(572*m) := by positivity
  calc
    _=(2^(572*m)*3^(572*m))*(2^(678*m)*3^10) := by
      rw [show 1250*m=572*m+678*m by omega,pow_add (2:ℕ) (572*m) _,pow_add (3:ℕ) (572*m) _];ring
    _<(2^(572*m)*3^(572*m))*(3^(428*m)*2^16) := Nat.mul_lt_mul_of_pos_left gain common
    _=_ := by rw [show 1000*m=572*m+428*m by omega,pow_add (3:ℕ) (572*m) _,pow_add (2:ℕ) (572*m) _];ring

/-- Any smaller source visiting a post-crest target within the parent's
full inclusive size horizon has more than 572m+10 odd steps. -/
theorem wide_horizon {m w k p t j : ℕ} (_hm : 1≤ m) (cap : w<2^(250*m+1))
    (row : 77+2187*k=2^(1000*m)*w) (small : p<39+1152*k)
    (late : 7+1000*m≤t) (clock : t≤(39+1152*k).size) (hit : T^[j] p=T^[t] (39+1152*k)) :
    572*m+10<shortcutOddCount j p := by
  obtain ⟨wp,sm⟩:=inputs row small
  by_contra! low
  have est:=raise_budget (tower_scaled wp (wide_entry row) sm late hit) low
  have capT:=clock.trans (source_size row cap)
  have tail : 2^(t-7+6)≤2^(1250*m) := Nat.pow_le_pow_right (by decide) (by omega)
  apply (gap m).not_ge
  calc
    _≤(2^(t-7)*3^(572*m+10))*2^6 := Nat.mul_le_mul_right _ est
    _=2^(t-7+6)*3^(572*m+10) := by rw [pow_add];ring
    _≤_ := Nat.mul_le_mul_right _ tail

/-- With a smaller odd budget, the required target clock exceeds the
source horizon by the unused part of an explicit linear allowance. -/
theorem beyond_size {m w k p t j : ℕ} (hm : 1≤ m) (cap : w<2^(250*m+1))
    (row : 77+2187*k=2^(1000*m)*w) (small : p<39+1152*k)
    (late : 7+1000*m≤t) (hit : T^[j] p=T^[t] (39+1152*k)) :
    (39+1152*k).size+334*m+6<t+shortcutOddCount j p := by
  have cost:=wide_late hm row small late hit
  have width:=source_size row cap
  omega

#print axioms tower_scaled
#print axioms tower_word
#print axioms wide_late
#print axioms wide_horizon
#print axioms beyond_size
end CollatzConjecture.OriginalWideRowZeroLateClock
