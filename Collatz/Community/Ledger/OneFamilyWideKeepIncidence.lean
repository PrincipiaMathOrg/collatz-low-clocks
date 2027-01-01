import Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
import Collatz.Community.Ledger.OneFamilyOwnerKeepTwoStarts
namespace CollatzConjecture.OneFamilyWideKeepIncidence
open OneFamilyRetainedSource
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
private abbrev base : ℕ := 1600671
private abbrev increment : ℕ := 3359232

private def guard (e : Leaf) : Bool :=
  if e = (4490,11,12) ∨ e = (28347,3399,3456) then true else
  match term e with
  | none => true
  | some (b,d) => b % Nat.gcd d increment != base % Nat.gcd d increment

private theorem subtree0 : (leavesOf (1+4*49062) 0 2).all guard=true := by decide +kernel
private theorem subtree1 : (leavesOf (1+4*81758) 1 4).all guard=true := by decide +kernel
private theorem subtree2 : (leavesOf (1+4*89992) 3 24).all guard=true := by decide +kernel
private theorem subtree3 : (leavesOf (1+4*138258) 15 24).all guard=true := by decide +kernel
private theorem subtree4 : (leavesOf (1+4*178724) 7 12).all guard=true := by decide +kernel
private theorem subtree5 : (leavesOf (1+4*16365) 11 12).all guard=true := by decide +kernel

private theorem all_rows : rows.all guard=true := by
  apply List.all_eq_true.mpr
  intro e member
  obtain ⟨p,mem,h⟩ := List.mem_flatMap.mp member
  simp only [topList,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.all_eq_true.mp subtree0 e h
  · exact List.all_eq_true.mp subtree1 e h
  · exact List.all_eq_true.mp subtree2 e h
  · exact List.all_eq_true.mp subtree3 e h
  · exact List.all_eq_true.mp subtree4 e h
  · exact List.all_eq_true.mp subtree5 e h

/-- Only two actual packed rows can end at any integer in this residue class. -/
theorem terminal_contacts (e : Leaf) (he : e ∈ rows) (b d : ℕ) (ht : term e=some (b,d))
    (i n : ℕ) (phase : n%3359232=1600671) (hit : b+d*i=n) :
    e=(4490,11,12) ∨ e=(28347,3399,3456) := by
  have h := List.all_eq_true.mp all_rows e he
  by_contra absent
  have apart : b % Nat.gcd d increment ≠ base % Nat.gcd d increment := by
    simpa [guard,absent,ht] using h
  have hd := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left d increment)
  have hs := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right d increment)
  apply apart
  have form : n=base+increment*(n/increment) := by
    calc
      n = n % increment + increment * (n / increment) := (Nat.mod_add_div n increment).symm
      _ = base + increment * (n / increment) := congrArg (fun a : ℕ => a + increment * (n / increment)) phase
  have eq := congrArg (fun x => x % Nat.gcd d increment) (hit.trans form)
  simpa only [Nat.add_mod,Nat.mul_mod,hd,hs,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,
    Nat.mod_mod] using eq

#print axioms terminal_contacts
end CollatzConjecture.OneFamilyWideKeepIncidence

namespace CollatzConjecture.OneFamilyWideKeepIncidence
open Function OneFamilyRetainedSource
open private Prefix prefix_ge affine_run survives row_term row_member from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private theorem next_pos (a : ℕ) (ha : 0 < a) : 0 < shortcutStep a := by
  unfold shortcutStep
  split
  · rename_i even
    obtain ⟨k,hk⟩ := even
    omega
  · omega

private theorem live_lower (b f a : ℕ) (pos : 0<a)
    (h : TriplingOneFamilySparseRequests.drops b f a=false) :
    ∀ i ≤ f, b ≤ shortcutStep^[i] a := by
  induction f generalizing a with
  | zero =>
    have lo : b≤a := by simpa [TriplingOneFamilySparseRequests.drops,pos] using h
    intro i hi
    have : i=0 := by omega
    simpa [this] using lo
  | succ f ih =>
    have both : b≤a ∧ TriplingOneFamilySparseRequests.drops b f (shortcutStep a)=false := by
      simpa [TriplingOneFamilySparseRequests.drops,pos] using h
    intro i hi
    cases i with
    | zero => exact both.1
    | succ i =>
      rw [iterate_succ_apply]
      exact ih _ (next_pos _ pos) both.2 i (by omega)

private theorem live_nine (k : ℕ)
    (h : live (2401007+5038848*k)) : live (1686303+3538944*k) := by
  let x := 2401007+5038848*k
  let y := 1686303+3538944*k
  have order : y≤x := by dsimp [x,y]; omega
  have size : Nat.size y ≤ Nat.size x := Nat.size_le.mpr (order.trans_lt (Nat.size_le.mp (le_refl _)))
  have initial : Prefix 9 1686303 3538944 := by decide +kernel
  have ninth : shortcutStep^[9] y=x := by
    change shortcutStep^[9] (1686303+3538944*k)=2401007+5038848*k
    rw [affine_run 9 1686303 3538944 k (by decide +kernel)]
    have base : shortcutStep^[9] 1686303=2401007 := by decide +kernel
    have slope : shortcutSlope 9 1686303*(3538944/2^9)=5038848 := by decide +kernel
    rw [base,slope]
  apply survives
  intro i within
  by_cases prefixTime : i≤9
  · exact prefix_ge initial k i prefixTime
  · let j := i-9
    have clock : i=j+9 := by dsimp [j]; omega
    have bound : j≤Nat.size x := (Nat.sub_le i 9).trans (within.trans size)
    have later := live_lower x (Nat.size x) x (by change 0 < 2401007+5038848*k; omega) h j bound
    rw [clock,iterate_add_apply,ninth]
    exact order.trans later

/-- Throughout the residue class, a single physical row-166 test characterizes retention. -/
theorem keep_iff_row166 (k : ℕ) :
    OneFamilyRetainedSource.Keep (1600671+3359232*k) ↔
      OneFamilyRetainedSource.live (1686303+3538944*k) := by
  have term3 : term (4490,11,12)=some (63,32) := by decide +kernel
  have term166 : term (28347,3399,3456)=some (26031,13122) := row_term
  constructor
  · rintro (even | unit | ⟨e,mem,b,d,eq,i,hit,alive,_⟩)
    · omega
    · omega
    · rcases terminal_contacts e mem b d eq i (1600671+3359232*k) (by omega) hit with he|he
      · subst e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (term3.symm.trans eq))
        have time : i=50019+104976*k := by omega
        change live (95+48*i) at alive
        apply live_nine
        rwa [show 95+48*i=2401007+5038848*k by omega] at alive
      · subst e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (term166.symm.trans eq))
        have time : i=120+256*k := by omega
        change live (27423+13824*i) at alive
        rwa [show 27423+13824*i=1686303+3538944*k by omega] at alive
  · intro alive
    have mem : (28347,3399,3456)∈rows := row_member
    refine Or.inr (Or.inr ⟨(28347,3399,3456),mem,26031,13122,term166,120+256*k,?_,?_,?_⟩)
    · omega
    · change live (27423+13824*(120+256*k))
      rwa [show 27423+13824*(120+256*k)=1686303+3538944*k by omega]
    · dsimp [start,stride]; omega

#print axioms keep_iff_row166
end CollatzConjecture.OneFamilyWideKeepIncidence
