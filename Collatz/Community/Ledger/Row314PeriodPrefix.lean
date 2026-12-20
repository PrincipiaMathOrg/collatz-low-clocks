import Collatz.Community.Ledger.Row314OrbitRank

namespace CollatzConjecture.Row314PeriodPrefix
open Function
open Row314OrbitSource (Orbit)
open Row314UnitSingle (Root)

set_option maxRecDepth 45000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

variable {h n m j k x y v u : ℕ}

/-- Equality of the first h shortcut parities. -/
def Same (h x y : ℕ) :=
  ∀ i < h, shortcutStep^[i] x%2=shortcutStep^[i] y%2

def Period (h j n : ℕ) :=
  ∀ i, j+i < h → shortcutStep^[j+i] n%2=shortcutStep^[i] n%2

theorem step (same : x%2=y%2) :
    x ≡ y [MOD 2^(k+1)] ↔ shortcutStep x ≡ shortcutStep y [MOD 2^k] := by
  have times (a b : ℕ) : a ≡ b [MOD 2^k] ↔ 2*a ≡ 2*b [MOD 2*2^k] :=
    ⟨fun t => t.mul_left' 2,Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ)≠0)⟩
  rw [times (shortcutStep x) (shortcutStep y),pow_succ']
  by_cases even : x%2=0
  · have e (a : ℕ) (p : a%2=0) : 2*shortcutStep a=a := by
      rw [shortcutStep,if_pos (Nat.even_iff.mpr p)]
      omega
    rw [e x even,e y (by omega)]
  have o (a : ℕ) (p : a%2=1) : 2*shortcutStep a=3*a+1 := by
    rw [OneFamilyRetainedSource.step_odd p]
    omega
  rw [o x (by omega),o y (by omega)]
  constructor
  · intro t
    exact (t.mul_left 3).add_right 1
  intro t
  have co : (2*2^k).Coprime 3 := by
    rw [← pow_succ']
    exact (show Nat.Coprime 2 3 by decide).pow_left _
  exact (Nat.ModEq.add_right_cancel' 1 t).cancel_left_of_coprime co

theorem same_iff : Same h x y ↔ x ≡ y [MOD 2^h] := by
  induction h generalizing x y with
  | zero =>
    simp [Same,Nat.ModEq] <;> omega
  | succ h ih =>
    constructor
    · intro eq
      have first : x%2=y%2 := eq 0 (by omega)
      apply (step first).mpr
      apply ih.mp
      intro i l
      simpa only [iterate_succ_apply] using eq (i+1) (by omega)
    intro cmp
    have first : x%2=y%2 := cmp.of_dvd (dvd_pow_self 2 (by omega : h+1≠0))
    intro i l
    cases i with
    | zero => exact first
    | succ i =>
      simpa only [iterate_succ_apply] using (ih.mpr ((step first).mp cmp)) i (by omega)

theorem period_iff : Period h j n ↔ shortcutStep^[j] n ≡ n [MOD 2^(h-j)] := by
  rw [← same_iff]
  constructor
  · intro t i lt
    have q := t i (by omega)
    rw [Nat.add_comm j i,iterate_add_apply] at q
    exact q
  intro t i lt
  rw [Nat.add_comm j i,iterate_add_apply]
  exact t i (by omega)

theorem agree (pos : 0 < j) (a : Period h j x) (b : Period h j y)
    (seed : x ≡ y [MOD 2^j]) : x ≡ y [MOD 2^h] := by
  apply same_iff.mp
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l
    by_cases lt : i < j
    · exact (same_iff.mpr seed) i lt
    have e : j+(i-j)=i := by omega
    have s := a (i-j) (by omega)
    have t := b (i-j) (by omega)
    rw [e] at s t
    exact s.trans ((ih (i-j) (by omega) (by omega)).trans t.symm)

/-- It is enough to evaluate j steps on v, independent of the
number of bits supplied by the cylinder. -/
theorem address (a : Period h j n) (addr : n%2^j=u)
    (test : 0 < j ∧ k ≤ h ∧ v < 2^k ∧ v%2^j=u ∧
      shortcutStep^[j] v % 2^(k-j)=v % 2^(k-j)) :
    ∃ t, n=v+2^k*t := by
  obtain ⟨p,le,lt,b,eq⟩ := test
  have r : Period k j n := fun i l => a i (l.trans_le le)
  have a' : Period k j v := period_iff.mpr eq
  have same : n ≡ v [MOD 2^j] := addr.trans b.symm
  have c : n%2^k=v%2^k := agree p r a' same
  rw [Nat.mod_eq_of_lt lt] at c
  exact ⟨n/2^k,by rw [← c,Nat.mod_add_div]⟩

theorem starts (r : Root n) : n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31 := by
  have a : n%4=3 := by
    rcases Row314UnitSingle.positions r with t|t|t|t|t|t <;> omega
  have no (i z : ℕ) (e : shortcutStep^[i] n=z)
      (p : 0 < z) (lt : z < n) (u : z%3≠0) : False :=
    r.2.2 z p u lt (show Orbit n z from ⟨i,0,e⟩)
  by_cases c : n%16=3
  · have eq : shortcutStep^[4] n=2+9*(n/16) := by
      conv => lhs; rw [show n=3+2^4*(n/16) by norm_num <;> omega]
      rw [shortcutIterate_add_pow,show shortcutStep^[4] 3=2 by decide +kernel,
        show shortcutSlope 4 3=9 by decide +kernel]
    exact (no _ _ eq (by omega) (by omega) (by omega)).elim
  by_cases d : n%32=11
  · have eq : shortcutStep^[5] n=10+27*(n/32) := by
      conv => lhs; rw [show n=11+2^5*(n/32) by norm_num <;> omega]
      rw [shortcutIterate_add_pow,show shortcutStep^[5] 11=10 by decide +kernel,
        show shortcutSlope 5 11=27 by decide +kernel]
    exact (no _ _ eq (by omega) (by omega) (by omega)).elim
  by_cases f : n%32=23
  · have eq : shortcutStep^[5] n=20+27*(n/32) := by
      conv => lhs; rw [show n=23+2^5*(n/32) by norm_num <;> omega]
      rw [shortcutIterate_add_pow,show shortcutStep^[5] 23=20 by decide +kernel,
        show shortcutSlope 5 23=27 by decide +kernel]
    exact (no _ _ eq (by omega) (by omega) (by omega)).elim
  omega

#print axioms step
#print axioms same_iff
#print axioms period_iff
#print axioms agree
#print axioms address
#print axioms starts
end CollatzConjecture.Row314PeriodPrefix
