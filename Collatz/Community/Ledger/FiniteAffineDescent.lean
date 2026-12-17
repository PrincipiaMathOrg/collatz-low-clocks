import Collatz.Community.Ledger.FiniteDescentCertificates
import Collatz.Ledger.BasinDensityBridge

/-! Finite affine descent certificates for the ordinary Collatz map.
Standard parity-sieve ideas are reused. Existing shortcut/ordinary transport,
strict descent and strong-induction authors retain credit. The producer is
untrusted: each leaf and the complete range cover are checked in Lean.
This is a reusable finite-range verifier, not a completed F71 certificate.
GPT-6.1-Sol. -/
namespace CollatzConjecture.FiniteAffineDescent
open Function
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure State where
  modulus : ℕ
  residue : ℕ
  slope : ℕ
  offset : ℕ
  lower : ℕ
  upper : ℕ
  deriving DecidableEq

def start (s : State) (q : ℕ) : ℕ := s.modulus*q+s.residue
def current (s : State) (q : ℕ) : ℕ := s.slope*q+s.offset

def nextSlope (a b : ℕ) : ℕ := if Even b then a else 3*a

def left (s : State) : State :=
  ⟨2*s.modulus,s.residue,nextSlope s.slope s.offset,shortcutStep s.offset,
    (s.lower+1)/2,s.upper/2⟩
def right (s : State) : State :=
  ⟨2*s.modulus,s.modulus+s.residue,nextSlope s.slope (s.slope+s.offset),
    shortcutStep (s.slope+s.offset),s.lower/2,(s.upper-1)/2⟩

/-- When the current slope is even, one parity decision is shared by
the entire family and no quotient split is needed. -/
def advance (s : State) : State :=
  ⟨s.modulus,s.residue,nextSlope (s.slope/2) s.offset,shortcutStep s.offset,
    s.lower,s.upper⟩

/-- A positive ordinary iterate of every current state drops below the
corresponding original start, throughout the entire quotient interval. -/
def Good (s : State) : Prop :=
  ∀ q,s.lower ≤ q → q ≤ s.upper → 0 < current s q →
    ∃ k,0 < collatzStep^[k] (current s q) ∧ collatzStep^[k] (current s q) < start s q

inductive Tree where
  | leaf
  | point (clock : ℕ)
  | split (even odd : Tree)
  | step (tail : Tree)
  deriving Inhabited

def check : Tree → State → Bool
  | t,s => 
    if s.upper < s.lower then true else
    match t with
    | .leaf => decide (current s s.lower < start s s.lower ∧ current s s.upper < start s s.upper)
    | .point h => decide (s.lower=s.upper) &&
        FiniteDescentCertificates.dropsWithin h (start s s.lower) (current s s.lower)
    | .split e o => check e (left s) && check o (right s)
    | .step t => decide (Even s.slope) && check t (advance s)

theorem step_affine (a b q : ℕ) :
    shortcutStep (2*a*q+b) = nextSlope a b*q+shortcutStep b := by
  have hs (r t : ℕ) : shortcutStep (r+2*t)=
      shortcutStep r+(if Even r then 1 else 3)*t := by
    have he : Even (r+2*t) ↔ Even r := by
      simp only [Nat.even_iff]
      omega
    simp only [shortcutStep,he]
    split_ifs <;> omega
  rw [show 2*a*q+b=b+2*(a*q) by ring,hs]
  unfold nextSlope
  split_ifs <;> ring

theorem affine_interval {a b m r lo hi q : ℕ}
    (hlo : a*lo+b < m*lo+r) (hhi : a*hi+b < m*hi+r)
    (hlq : lo ≤ q) (hqh : q ≤ hi) : a*q+b < m*q+r := by
  by_cases ham : a ≤ m
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hlq
    rw [hd]
    have hm := Nat.mul_le_mul_right d ham
    nlinarith
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hqh
    rw [hd] at hhi
    have hm := Nat.mul_le_mul_right d (Nat.le_of_lt (Nat.lt_of_not_ge ham))
    nlinarith

theorem empty_good (s : State) (he : s.upper < s.lower) : Good s := by
  intro q hl hh
  omega

theorem leaf_good (s : State)
    (hl : current s s.lower < start s s.lower)
    (hh : current s s.upper < start s s.upper) : Good s := by
  intro q hlq hqh hp
  exact ⟨0,hp,affine_interval hl hh hlq hqh⟩

theorem split_good (s : State) (he : Good (left s)) (ho : Good (right s)) : Good s := by
  intro q hl hh hp
  have hs := exists_collatzIterate_eq_shortcutIterate 1 (current s q)
  obtain ⟨j,hj⟩ := hs
  simp only [iterate_one] at hj
  have hpos : 0 < shortcutStep (current s q) := by
    rw [←hj]
    exact iterate_collatzStep_pos hp j
  by_cases hbit : q%2=0
  · have hq : q=2*(q/2) := by omega
    have hcur : current (left s) (q/2)=shortcutStep (current s q) := by
      dsimp only [current,left]
      calc
        _ = shortcutStep (2*s.slope*(q/2)+s.offset) :=
          (step_affine s.slope s.offset (q/2)).symm
        _ = shortcutStep (s.slope*(2*(q/2))+s.offset) := by congr 1; ring
        _ = _ := by rw [←hq]
    have hstart : start (left s) (q/2)=start s q := by
      dsimp only [start,left]
      calc
        _ = s.modulus*(2*(q/2))+s.residue := by ring
        _ = _ := by rw [←hq]
    obtain ⟨k,hk,hlt⟩ := he (q/2) (by dsimp [left]; omega) (by dsimp [left]; omega)
      (by rw [hcur]; exact hpos)
    refine ⟨k+j,?_,?_⟩
    · simpa only [iterate_add_apply,hj,←hcur] using hk
    · simpa only [iterate_add_apply,hj,←hcur,hstart] using hlt

  · have hq : q=2*(q/2)+1 := by omega
    have hcur : current (right s) (q/2)=shortcutStep (current s q) := by
      dsimp only [current,right]
      calc
        _ = shortcutStep (2*s.slope*(q/2)+(s.slope+s.offset)) :=
          (step_affine s.slope (s.slope+s.offset) (q/2)).symm
        _ = shortcutStep (s.slope*(2*(q/2)+1)+s.offset) := by congr 1; ring
        _ = _ := by rw [←hq]
    have hstart : start (right s) (q/2)=start s q := by
      dsimp only [start,right]
      calc
        _ = s.modulus*(2*(q/2)+1)+s.residue := by ring
        _ = _ := by rw [←hq]
    obtain ⟨k,hk,hlt⟩ := ho (q/2) (by dsimp [right]; omega) (by dsimp [right]; omega)
      (by rw [hcur]; exact hpos)
    refine ⟨k+j,?_,?_⟩
    · simpa only [iterate_add_apply,hj,←hcur] using hk
    · simpa only [iterate_add_apply,hj,←hcur,hstart] using hlt

theorem advance_good (s : State) (ha : Even s.slope) (h : Good (advance s)) : Good s := by
  intro q hl hh hp
  have hslope : 2*(s.slope/2)=s.slope := by rw [Nat.even_iff] at ha; omega
  have hcur : current (advance s) q=shortcutStep (current s q) := by
    dsimp only [current,advance]
    rw [←step_affine,hslope]
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate 1 (current s q)
  simp only [iterate_one] at hj
  have hpos : 0 < current (advance s) q := by
    rw [hcur,←hj]
    exact iterate_collatzStep_pos hp j
  obtain ⟨k,hk,hlt⟩ := h q hl hh hpos
  refine ⟨k+j,?_,?_⟩
  · simpa only [iterate_add_apply,hj,←hcur] using hk
  · simpa only [iterate_add_apply,hj,←hcur,start,advance] using hlt

theorem check_sound (t : Tree) (s : State) (hc : check t s=true) : Good s := by
  induction t generalizing s with
  | leaf => 
    by_cases hempty : s.upper < s.lower
    · exact empty_good s hempty
    · simp only [check,hempty,ite_false,decide_eq_true_eq] at hc
      exact leaf_good s hc.1 hc.2
  | point h => 
    by_cases hempty : s.upper < s.lower
    · exact empty_good s hempty
    · simp only [check,hempty,ite_false,Bool.and_eq_true,decide_eq_true_eq] at hc
      intro q hl hh hp
      have hq : q=s.lower := by omega
      subst q
      obtain ⟨k,_,hk,hlt⟩ := (FiniteDescentCertificates.dropsWithin_spec h _ _).1 hc.2
      exact ⟨k,hk,hlt⟩
  | split e o ihe iho => 
    by_cases hempty : s.upper < s.lower
    · exact empty_good s hempty
    · simp only [check,hempty,ite_false,Bool.and_eq_true] at hc
      exact split_good s (ihe _ hc.1) (iho _ hc.2)
  | step t ih =>
    by_cases hempty : s.upper < s.lower
    · exact empty_good s hempty
    · simp only [check,hempty,ite_false,Bool.and_eq_true,decide_eq_true_eq] at hc
      exact advance_good s hc.1 (ih _ hc.2)

/-- A complete checked affine tree proves convergence on its entire range
by the existing ordinary-map smaller-orbit induction principle. -/
theorem converges_of_good (N : ℕ) (hg : Good ⟨1,0,1,0,2,N⟩) :
    ∀ n,0 < n → n ≤ N → ReachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih => 
    intro hn hN
    by_cases h1 : n=1
    · subst n
      exact ⟨0,rfl⟩
    · obtain ⟨k,hk,hlt⟩ := hg n (by simpa using (by omega : 2 ≤ n)) hN (by simpa [current] using hn)
      simp only [current,start,one_mul,add_zero] at hk hlt
      exact reaches_one_of_meeting (j:=0) (by rfl) (ih _ hlt hk (by omega))

theorem converges_of_checked (N : ℕ) (t : Tree)
    (hc : check t ⟨1,0,1,0,2,N⟩=true) :
    ∀ n,0 < n → n ≤ N → ReachesOne n :=
  converges_of_good N (check_sound t _ hc)

#print axioms check_sound
#print axioms converges_of_checked
end CollatzConjecture.FiniteAffineDescent
