import Mathlib.Tactic.IntervalCases
namespace CollatzConjecture.WalletActualPoleNineteen

abbrev q : ℕ := 1162261467
def c (f : Bool) := if f then 8 else 6
def base (f : Bool) := if f then 5975 else 665
theorem chart : q=3^19 ∧ 846641625+1+q*11388004532235542098=2^64*717516262 := by decide +kernel

/-- Follow a signed rational -n/q to its first visit to -1. -/
inductive FirstHit : ℕ → ℕ → Prop
| stop : FirstHit q 0
| even {n m} (strict : q<n) (p : n%2=0) (next : FirstHit (n/2) m) : FirstHit n (m+1)
| odd {n m} (strict : q<n) (p : n%2≠0) (next : FirstHit ((3*n-q)/2) m) : FirstHit n m

def reject : ℕ → ℕ → ℕ → Bool
| 0, _, _ => false
| k+1, n, m => if n<q then true else if n=q then decide (m≠0) else
    if n%2=0 then if m=0 then true else reject k (n/2) (m-1)
    else reject k ((3*n-q)/2) m

theorem sound {n m : ℕ} (hit : FirstHit n m) (k : ℕ) : reject k n m=false := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
    cases hit with
    | stop => simp [reject]
    | even strict p next =>
      simp [reject,Nat.not_lt.mpr strict.le,Nat.ne_of_gt strict,p,ih next]
    | odd strict p next =>
      simp [reject,Nat.not_lt.mpr strict.le,Nat.ne_of_gt strict,p,ih next]

def offset (f : Bool) (w m : ℕ) :=
  (q-(2^(64+19+m-(c f+w))*3^w*717516262)%q)%q

def magnitude (f : Bool) (w m j : ℕ) := 3^(c f)*(j*q-offset f w m)-base f*q
def numerator (m w : ℕ) := 2^(19+m)*3^w
def ceiling (f : Bool) (w : ℕ) := 2^(c f+w)*q
def count (f : Bool) (m : ℕ) := (2^m+base f)/3^(c f)+3

def test (f : Bool) (w m : ℕ) : Bool :=
  if numerator m w>ceiling f w then true else
    (List.range (count f m)).all fun j =>
      let n := magnitude f w m j
      if n<q ∨ 2^m*q<n ∨ (numerator m w=ceiling f w ∧ n≤(3^(c f)-base f)*q)
      then true else reject 68 n m

def sheet (f : Bool) : Bool := (List.range 33).all fun w => (List.range 20).all fun m => test f w m
set_option cbv.maxSteps 2500000
set_option maxRecDepth 80000
set_option maxHeartbeats 10000000
set_option cbv.warning false
private theorem ck_false_0 : ((List.range 20).all fun m => test false 0 m)=true := by decide +kernel
private theorem ck_false_1 : ((List.range 20).all fun m => test false 1 m)=true := by decide +kernel
private theorem ck_false_2 : ((List.range 20).all fun m => test false 2 m)=true := by decide +kernel
private theorem ck_false_3 : ((List.range 20).all fun m => test false 3 m)=true := by decide +kernel
private theorem ck_false_4 : ((List.range 20).all fun m => test false 4 m)=true := by decide +kernel
private theorem ck_false_5 : ((List.range 20).all fun m => test false 5 m)=true := by decide +kernel
private theorem ck_false_6 : ((List.range 20).all fun m => test false 6 m)=true := by decide +kernel
private theorem ck_false_7 : ((List.range 20).all fun m => test false 7 m)=true := by decide +kernel
private theorem ck_false_8 : ((List.range 20).all fun m => test false 8 m)=true := by decide +kernel
private theorem ck_false_9 : ((List.range 20).all fun m => test false 9 m)=true := by decide +kernel
private theorem ck_false_10 : ((List.range 20).all fun m => test false 10 m)=true := by decide +kernel
private theorem ck_false_11 : ((List.range 20).all fun m => test false 11 m)=true := by decide +kernel
private theorem ck_false_12 : ((List.range 20).all fun m => test false 12 m)=true := by decide +kernel
private theorem ck_false_13 : ((List.range 20).all fun m => test false 13 m)=true := by decide +kernel
private theorem ck_false_14 : ((List.range 20).all fun m => test false 14 m)=true := by decide +kernel
private theorem ck_false_15 : ((List.range 20).all fun m => test false 15 m)=true := by decide +kernel
private theorem ck_false_16 : ((List.range 20).all fun m => test false 16 m)=true := by decide +kernel
private theorem ck_false_17 : ((List.range 20).all fun m => test false 17 m)=true := by decide +kernel
private theorem ck_false_18 : ((List.range 20).all fun m => test false 18 m)=true := by decide +kernel
private theorem ck_false_19 : ((List.range 20).all fun m => test false 19 m)=true := by decide +kernel
private theorem ck_false_20 : ((List.range 20).all fun m => test false 20 m)=true := by decide +kernel
private theorem ck_false_21 : ((List.range 20).all fun m => test false 21 m)=true := by decide +kernel
private theorem ck_false_22 : ((List.range 20).all fun m => test false 22 m)=true := by decide +kernel
private theorem ck_false_23 : ((List.range 20).all fun m => test false 23 m)=true := by decide +kernel
private theorem ck_false_24 : ((List.range 20).all fun m => test false 24 m)=true := by decide +kernel
private theorem ck_false_25 : ((List.range 20).all fun m => test false 25 m)=true := by decide +kernel
private theorem ck_false_26 : ((List.range 20).all fun m => test false 26 m)=true := by decide +kernel
private theorem ck_false_27 : ((List.range 20).all fun m => test false 27 m)=true := by decide +kernel
private theorem ck_false_28 : ((List.range 20).all fun m => test false 28 m)=true := by decide +kernel
private theorem ck_false_29 : ((List.range 20).all fun m => test false 29 m)=true := by decide +kernel
private theorem ck_false_30 : ((List.range 20).all fun m => test false 30 m)=true := by decide +kernel
private theorem ck_false_31 : ((List.range 20).all fun m => test false 31 m)=true := by decide +kernel
private theorem ck_false_32 : ((List.range 20).all fun m => test false 32 m)=true := by decide +kernel
private theorem ck_true_0 : ((List.range 20).all fun m => test true 0 m)=true := by decide +kernel
private theorem ck_true_1 : ((List.range 20).all fun m => test true 1 m)=true := by decide +kernel
private theorem ck_true_2 : ((List.range 20).all fun m => test true 2 m)=true := by decide +kernel
private theorem ck_true_3 : ((List.range 20).all fun m => test true 3 m)=true := by decide +kernel
private theorem ck_true_4 : ((List.range 20).all fun m => test true 4 m)=true := by decide +kernel
private theorem ck_true_5 : ((List.range 20).all fun m => test true 5 m)=true := by decide +kernel
private theorem ck_true_6 : ((List.range 20).all fun m => test true 6 m)=true := by decide +kernel
private theorem ck_true_7 : ((List.range 20).all fun m => test true 7 m)=true := by decide +kernel
private theorem ck_true_8 : ((List.range 20).all fun m => test true 8 m)=true := by decide +kernel
private theorem ck_true_9 : ((List.range 20).all fun m => test true 9 m)=true := by decide +kernel
private theorem ck_true_10 : ((List.range 20).all fun m => test true 10 m)=true := by decide +kernel
private theorem ck_true_11 : ((List.range 20).all fun m => test true 11 m)=true := by decide +kernel
private theorem ck_true_12 : ((List.range 20).all fun m => test true 12 m)=true := by decide +kernel
private theorem ck_true_13 : ((List.range 20).all fun m => test true 13 m)=true := by decide +kernel
private theorem ck_true_14 : ((List.range 20).all fun m => test true 14 m)=true := by decide +kernel
private theorem ck_true_15 : ((List.range 20).all fun m => test true 15 m)=true := by decide +kernel
private theorem ck_true_16 : ((List.range 20).all fun m => test true 16 m)=true := by decide +kernel
private theorem ck_true_17 : ((List.range 20).all fun m => test true 17 m)=true := by decide +kernel
private theorem ck_true_18 : ((List.range 20).all fun m => test true 18 m)=true := by decide +kernel
private theorem ck_true_19 : ((List.range 20).all fun m => test true 19 m)=true := by decide +kernel
private theorem ck_true_20 : ((List.range 20).all fun m => test true 20 m)=true := by decide +kernel
private theorem ck_true_21 : ((List.range 20).all fun m => test true 21 m)=true := by decide +kernel
private theorem ck_true_22 : ((List.range 20).all fun m => test true 22 m)=true := by decide +kernel
private theorem ck_true_23 : ((List.range 20).all fun m => test true 23 m)=true := by decide +kernel
private theorem ck_true_24 : ((List.range 20).all fun m => test true 24 m)=true := by decide +kernel
private theorem ck_true_25 : ((List.range 20).all fun m => test true 25 m)=true := by decide +kernel
private theorem ck_true_26 : ((List.range 20).all fun m => test true 26 m)=true := by decide +kernel
private theorem ck_true_27 : ((List.range 20).all fun m => test true 27 m)=true := by decide +kernel
private theorem ck_true_28 : ((List.range 20).all fun m => test true 28 m)=true := by decide +kernel
private theorem ck_true_29 : ((List.range 20).all fun m => test true 29 m)=true := by decide +kernel
private theorem ck_true_30 : ((List.range 20).all fun m => test true 30 m)=true := by decide +kernel
private theorem ck_true_31 : ((List.range 20).all fun m => test true 31 m)=true := by decide +kernel
private theorem ck_true_32 : ((List.range 20).all fun m => test true 32 m)=true := by decide +kernel

theorem checked (f : Bool) : sheet f=true := by
  unfold sheet
  apply List.all_eq_true.mpr
  intro w hw
  have h := List.mem_range.mp hw
  cases f
  · interval_cases w
    · exact ck_false_0
    · exact ck_false_1
    · exact ck_false_2
    · exact ck_false_3
    · exact ck_false_4
    · exact ck_false_5
    · exact ck_false_6
    · exact ck_false_7
    · exact ck_false_8
    · exact ck_false_9
    · exact ck_false_10
    · exact ck_false_11
    · exact ck_false_12
    · exact ck_false_13
    · exact ck_false_14
    · exact ck_false_15
    · exact ck_false_16
    · exact ck_false_17
    · exact ck_false_18
    · exact ck_false_19
    · exact ck_false_20
    · exact ck_false_21
    · exact ck_false_22
    · exact ck_false_23
    · exact ck_false_24
    · exact ck_false_25
    · exact ck_false_26
    · exact ck_false_27
    · exact ck_false_28
    · exact ck_false_29
    · exact ck_false_30
    · exact ck_false_31
    · exact ck_false_32
  · interval_cases w
    · exact ck_true_0
    · exact ck_true_1
    · exact ck_true_2
    · exact ck_true_3
    · exact ck_true_4
    · exact ck_true_5
    · exact ck_true_6
    · exact ck_true_7
    · exact ck_true_8
    · exact ck_true_9
    · exact ck_true_10
    · exact ck_true_11
    · exact ck_true_12
    · exact ck_true_13
    · exact ck_true_14
    · exact ck_true_15
    · exact ck_true_16
    · exact ck_true_17
    · exact ck_true_18
    · exact ck_true_19
    · exact ck_true_20
    · exact ck_true_21
    · exact ck_true_22
    · exact ck_true_23
    · exact ck_true_24
    · exact ck_true_25
    · exact ck_true_26
    · exact ck_true_27
    · exact ck_true_28
    · exact ck_true_29
    · exact ck_true_30
    · exact ck_true_31
    · exact ck_true_32

theorem excluded {f : Bool} {w m j : ℕ} (hw : w<33) (hm : m<20) (hj : j<count f m)
    (rate : numerator m w≤ceiling f w) (lo : q≤ magnitude f w m j)
    (hi : magnitude f w m j≤2^m*q)
    (tie : numerator m w=ceiling f w → (3^(c f)-base f)*q < magnitude f w m j) :
    ¬FirstHit (magnitude f w m j) m := by
  intro hit
  have all := checked f
  unfold sheet at all
  have rw0 := List.all_eq_true.mp all w (List.mem_range.mpr hw)
  have rw1 := List.all_eq_true.mp rw0 m (List.mem_range.mpr hm)
  simp only [test,not_lt.mpr rate,ite_false] at rw1
  have live := List.all_eq_true.mp rw1 j (List.mem_range.mpr hj)
  have keep : ¬(magnitude f w m j<q ∨ 2^m*q< magnitude f w m j ∨
      numerator m w=ceiling f w ∧ magnitude f w m j≤(3^(c f)-base f)*q) := by
    rintro (bad|bad|⟨eq,bad⟩)
    · exact (not_lt.mpr lo) bad
    · exact (not_lt.mpr hi) bad
    · exact (Nat.not_le.mpr (tie eq)) bad
  simp only [keep,ite_false] at live
  rw [sound hit] at live
  contradiction
#print axioms checked
#print axioms excluded
end CollatzConjecture.WalletActualPoleNineteen
