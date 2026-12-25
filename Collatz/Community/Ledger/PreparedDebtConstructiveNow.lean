import Collatz.Ledger.TriplingTwoOddAlternateWord
import Collatz.Community.Ledger.PreparedMersenneClockSync

namespace CollatzConjecture.PreparedDebtConstructiveNow
open Function
open PreparedMersenneClockSync (signedCarry)
set_option maxHeartbeats 5000000

abbrev S := triplingShortcutWordConstant

/-- Reconstruct a proposed constant using its parity, not a search over words. -/
def decode : ℕ → ℕ → ℕ → Option (List Bool)
  | 0, q, s => if q = 0 ∧ s = 0 then some [] else none
  | k+1, q, s =>
    if s % 2 = 0 then (decode k q (s/2)).map (false :: ·)
    else match q with
      | 0 => none
      | q'+1 => if 3^q' ≤ s then
          (decode k q' ((s-3^q')/2)).map (true :: ·)
        else none

private theorem pow_three_odd (q : ℕ) : (3:ℕ)^q % 2 = 1 :=
  Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))

theorem decode_sound {k q s : ℕ} {w : List Bool}
    (hd : decode k q s = some w) :
    w.length = k ∧ w.count true = q ∧ S w = s := by
  induction k generalizing q s w with
  | zero =>
    by_cases h : q = 0 ∧ s = 0
    · simp [decode, h] at hd
      subst w
      rcases h with ⟨rfl,rfl⟩
      simp [S, triplingShortcutWordConstant]
    · simp [decode, h] at hd
  | succ k ih =>
    by_cases hs : s % 2 = 0
    · simp only [decode, if_pos hs] at hd
      cases hv : decode k q (s/2) with
      | none => simp [hv] at hd
      | some v =>
        simp [hv] at hd
        subst w
        obtain ⟨hl,hq,hc⟩ := ih hv
        refine ⟨by simp [hl], by simp [hq], ?_⟩
        change 2*S v=s
        omega
    · cases q with
      | zero => simp [decode,hs] at hd
      | succ q =>
        by_cases hp : 3^q ≤ s
        · simp only [decode,if_neg hs,if_pos hp] at hd
          cases hv : decode k q ((s-3^q)/2) with
          | none => simp [hv] at hd
          | some v =>
            simp [hv] at hd
            subst w
            obtain ⟨hl,hq,hc⟩ := ih hv
            refine ⟨by simp [hl], by simp [hq], ?_⟩
            change 3^v.count true+2*S v=s
            rw [hq]
            have ho := pow_three_odd q
            omega
        · simp [decode,hs,hp] at hd

theorem decode_complete (w : List Bool) :
    decode w.length (w.count true) (S w) = some w := by
  induction w with
  | nil => simp [decode,S,triplingShortcutWordConstant]
  | cons b v ih =>
    cases b
    · have hmod : (2*S v)%2=0 := by omega
      have hdiv : (2*S v)/2=S v := by omega
      rw [show (false::v).count true=v.count true by simp,List.length_cons]
      change decode (v.length+1) (v.count true) (2*S v)=some (false::v)
      simp only [decode,if_pos hmod,hdiv,ih,Option.map_some]
    · let q := v.count true
      have hpow := pow_three_odd q
      have hmod : (3^q+2*S v)%2 ≠ 0 := by omega
      have hdiv : (3^q+2*S v-3^q)/2=S v := by omega
      have hp : (3:ℕ)^q≤3^q+2*S v := by omega
      rw [show (true::v).count true=q+1 by simp [q],List.length_cons]
      change decode (v.length+1) (q+1) (3^q+2*S v)=some (true::v)
      simp only [decode,if_neg hmod,if_pos hp,hdiv]
      change (decode v.length (v.count true) (S v)).map (true :: ·)=some (true::v)
      rw [ih]
      rfl

/-- The greedy decoder is an exact decision procedure, unique per constant and count. -/
theorem decode_iff (k q s : ℕ) (w : List Bool) :
    decode k q s = some w ↔ w.length=k ∧ w.count true=q ∧ S w=s := by
  constructor
  · exact decode_sound
  · rintro ⟨hl,hq,hs⟩
    rw [←hl,←hq,←hs]
    exact decode_complete w

/-- Debt candidates are indexed by a single proposed odd count. -/
def debtWord (k q : ℕ) (A : ℤ) : Option (List Bool) :=
  let z := (3:ℤ)^q-A
  if 0≤z then decode k q z.toNat else none

theorem debtWord_iff (k q : ℕ) (A : ℤ) (w : List Bool) :
    debtWord k q A=some w ↔
      w.length=k ∧ w.count true=q ∧ (3:ℤ)^q-(S w:ℤ)=A := by
  let z := (3:ℤ)^q-A
  change (if 0≤z then decode k q z.toNat else none)=some w ↔ _
  by_cases hz : 0≤z
  · rw [if_pos hz,decode_iff]
    have hc : (z.toNat:ℤ)=z := Int.toNat_of_nonneg hz
    constructor
    · rintro ⟨hl,hq,hs⟩
      refine ⟨hl,hq,?_⟩
      have hcast : (S w:ℤ)=(z.toNat:ℤ) := by exact_mod_cast hs
      rw [hc] at hcast
      dsimp [z] at hcast
      omega
    · rintro ⟨hl,hq,hs⟩
      refine ⟨hl,hq,?_⟩
      have hcast : (S w:ℤ)=(z.toNat:ℤ) := by rw [hc]; dsimp [z]; omega
      exact_mod_cast hcast
  · rw [if_neg hz]
    constructor
    · intro h
      contradiction
    · rintro ⟨_,_,hs⟩
      have hn : (0:ℤ)≤(S w:ℤ) := by positivity
      exfalso
      apply hz
      dsimp [z]
      omega

/-- Every actual finite word satisfies the affine presentation. -/
def actualWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, x => (x%2==1)::actualWord k (shortcutStep x)

theorem actualWord_identity (k x : ℕ) :
    (actualWord k x).length=k ∧ (actualWord k x).count true=shortcutOddCount k x ∧
    3^(actualWord k x).count true*x+S (actualWord k x)=2^k*shortcutStep^[k] x := by
  induction k generalizing x with
  | zero => simp [actualWord,shortcutOddCount,S,triplingShortcutWordConstant]
  | succ k ih =>
    let y := shortcutStep x
    let w := actualWord k y
    obtain ⟨hl,hq,hc⟩ := ih y
    change w.length=k at hl
    change w.count true=shortcutOddCount k y at hq
    change 3^w.count true*y+S w=2^k*shortcutStep^[k] y at hc
    rw [shortcutOddCount_succ_mod,iterate_succ_apply]
    by_cases he : x%2=0
    · have hx : 2*y=x := two_mul_shortcutStep_of_mod_two_eq_zero he
      have hword : actualWord (k+1) x=false::w := by simp [actualWord,he,w,y]
      rw [hword]
      refine ⟨by simp [hl], by simp [hq,he,y], ?_⟩
      change 3^w.count true*x+2*S w=2^(k+1)*shortcutStep^[k] y
      rw [←hx,pow_succ]
      nlinarith only [hc]
    · have he' : x%2=1 := by omega
      have hx : 2*y=3*x+1 := two_mul_shortcutStep_of_mod_two_eq_one he'
      have hword : actualWord (k+1) x=true::w := by simp [actualWord,he',w,y]
      rw [hword]
      refine ⟨by simp [hl], by simp [hq,he',y], ?_⟩
      have hqc : (true::w).count true=w.count true+1 := by simp
      rw [hqc,pow_succ,pow_succ]
      change 3^w.count true*3*x+(3^w.count true+2*S w)=2^k*2*shortcutStep^[k] y
      nlinarith only [hc,congrArg (fun n : ℕ => 3^w.count true*n) hx]

/-- Signed-debt equality realizes the prescribed contact without assuming
a synchronization horizon. -/
theorem realize {p d k h q : ℕ} {w : List Bool}
    (hd : debtWord k q (signedCarry p d k)=some w)
    (hc : h+q=p+shortcutOddCount k (3^p-d)) :
    shortcutStep^[k] (3^p-d)=shortcutStep^[k] (3^h-1) := by
  obtain ⟨hl,hq,hs⟩ := (debtWord_iff _ _ _ _).mp hd
  have hp : 1≤(3:ℕ)^h := by
    have ht : 0<(3:ℕ)^h := by positivity
    omega
  have hx : ((3^h-1:ℕ):ℤ)=(3:ℤ)^h-1 := by rw [Nat.cast_sub hp] <;> push_cast <;> rfl
  have hpow : (3:ℤ)^q*3^h=3^(p+shortcutOddCount k (3^p-d)) := by
    rw [←pow_add, Nat.add_comm q h,hc]
  unfold signedCarry at hs
  have hz : (3:ℤ)^q*((3^h-1:ℕ):ℤ)+(S w:ℤ)=
      (2:ℤ)^k*(shortcutStep^[k] (3^p-d):ℤ) := by
    rw [hx]
    nlinarith only [hs,hpow]
  have hn : 3^w.count true*(3^h-1)+S w=
      2^w.length*shortcutStep^[k] (3^p-d) := by
    rw [hq,hl]
    exact_mod_cast hz
  have hit := shortcutIterate_of_prescribedWord hn
  rw [hl] at hit
  exact hit.symm

/-- Conversely any count-matched contact is recovered by the decoder. -/
theorem recover {p d k h : ℕ}
    (hit : shortcutStep^[k] (3^p-d)=shortcutStep^[k] (3^h-1))
    (hc : h+shortcutOddCount k (3^h-1)=p+shortcutOddCount k (3^p-d)) :
    debtWord k (shortcutOddCount k (3^h-1)) (signedCarry p d k)=
      some (actualWord k (3^h-1)) := by
  let x := (3:ℕ)^h-1
  let w := actualWord k x
  let q := shortcutOddCount k x
  obtain ⟨hl,hq,hs⟩ := actualWord_identity k x
  change w.length=k at hl
  change w.count true=q at hq
  change 3^w.count true*x+S w=2^k*shortcutStep^[k] x at hs
  rw [hq,←hit] at hs
  apply (debtWord_iff _ _ _ _).mpr
  refine ⟨hl,hq,?_⟩
  have hp : 1≤(3:ℕ)^h := by
    have ht : 0<(3:ℕ)^h := by positivity
    omega
  have hx : (x:ℤ)=(3:ℤ)^h-1 := by dsimp [x];rw [Nat.cast_sub hp] <;> push_cast <;> rfl
  have hsz : (3:ℤ)^q*(x:ℤ)+(S w:ℤ)=
      (2:ℤ)^k*(shortcutStep^[k] (3^p-d):ℤ) := by exact_mod_cast hs
  have hpow : (3:ℤ)^q*3^h=3^(p+shortcutOddCount k (3^p-d)) := by
    rw [←pow_add, Nat.add_comm q h]
    exact congrArg (fun n : ℕ => (3:ℤ)^n) hc
  unfold signedCarry
  rw [hx] at hsz
  nlinarith only [hsz,hpow]

#print axioms decode_iff
#print axioms debtWord_iff
#print axioms actualWord_identity
#print axioms realize
#print axioms recover
end CollatzConjecture.PreparedDebtConstructiveNow
