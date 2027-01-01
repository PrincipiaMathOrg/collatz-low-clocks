import Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
namespace CollatzConjecture.OneFamilyOwnerKeepIncidence
open OneFamilyRetainedSource
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
private abbrev base : ℕ := 76211539649138025927327
private abbrev increment : ℕ := 86162309624498535530496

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

/-- Only two of the actual 12,188 packed rows can end at any physical source in this family. -/
theorem terminal_contacts (e : Leaf) (he : e ∈ rows) (b d : ℕ) (ht : term e=some (b,d))
    (i m : ℕ) (hit : b+d*i=SparseOwnerReturns.source m) :
    e=(4490,11,12) ∨ e=(28347,3399,3456) := by
  have h := List.all_eq_true.mp all_rows e he
  by_contra absent
  have apart : b % Nat.gcd d increment ≠ base % Nat.gcd d increment := by
    simpa [guard,absent,ht] using h
  have hd := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left d increment)
  have hs := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right d increment)
  apply apart
  change b+d*i=base+increment*m at hit
  have eq := congrArg (fun x => x % Nat.gcd d increment) hit
  simpa only [Nat.add_mod,Nat.mul_mod,hd,hs,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,
    Nat.mod_mod] using eq

#print axioms terminal_contacts
end CollatzConjecture.OneFamilyOwnerKeepIncidence

namespace CollatzConjecture.OneFamilyOwnerKeepSource

/-- The physical start of the row with terminal (63,32). -/
def rowThreeStart (m : ℕ) := 114317309473707038890991+129243464436747803295744*m

/-- The physical start of the row with terminal (26031,13122). -/
def row166Start (m : ℕ) := 80288700206499319495455+90771815900706276114432*m

end CollatzConjecture.OneFamilyOwnerKeepSource

namespace CollatzConjecture.OneFamilyOwnerKeepTwoStarts
open OneFamilyRetainedSource
open OneFamilyOwnerKeepSource
open SparseOwnerReturns (source)
set_option maxRecDepth 150000
set_option maxHeartbeats 4000000

private def three : Leaf := (4490,11,12)
private def other : Leaf := (28347,3399,3456)
private def threeParam (m : ℕ) := 2381610614035563310227+2692572175765579235328*m
private def otherParam (m : ℕ) := 5807921021882184568+6566248256706183168*m

private theorem three_member : three ∈ rows := by
  apply List.mem_flatMap.mpr
  exact ⟨(1+4*16365,11,12),by decide +kernel,by decide +kernel⟩
private theorem other_member : other ∈ rows := by
  apply List.mem_flatMap.mpr
  exact ⟨(1+4*138258,15,24),by decide +kernel,by decide +kernel⟩
private theorem three_term : term three=some (63,32) := by decide +kernel
private theorem other_term : term other=some (26031,13122) := by decide +kernel

/-- Both cofactors are natural for every owner parameter. The first row saturates the cost. -/
private theorem source_arithmetic (m : ℕ) :
    let x := rowThreeStart m
    let y := row166Start m
    let n := source m
    let t := 2381610614035563310227+2692572175765579235328*m
    let u := 5807921021882184568+6566248256706183168*m
    n%2=1 ∧ n%3=0 ∧ 63+32*t=n ∧ 95+48*t=x ∧
    26031+13122*u=n ∧ 27423+13824*u=y ∧
    2*x=3*n+1 ∧ 2*y+(68057218534415438791072+76943297072083054362624*m)=3*n+1 := by
  dsimp [source,rowThreeStart,row166Start]
  omega

/-- Either physical live start supplies an actual admissible witness in the original Keep predicate. -/
private theorem keep_of_live (m : ℕ) :
    (live (rowThreeStart m) → Keep (source m)) ∧ (live (row166Start m) → Keep (source m)) := by
  obtain ⟨_,_,nt,xt,nu,yu,cx,cy⟩ := source_arithmetic m
  constructor
  · intro hx
    refine Or.inr (Or.inr ⟨three,three_member,63,32,three_term,threeParam m,nt,?_,?_⟩)
    · change live (95+48*threeParam m)
      rwa [show 95+48*threeParam m=rowThreeStart m from xt]
    · change 2*(95+48*threeParam m)≤3*source m+1
      rw [show 95+48*threeParam m=rowThreeStart m from xt,cx]
  · intro hy
    refine Or.inr (Or.inr ⟨other,other_member,26031,13122,other_term,otherParam m,nu,?_,?_⟩)
    · change live (27423+13824*otherParam m)
      rwa [show 27423+13824*otherParam m=row166Start m from yu]
    · change 2*(27423+13824*otherParam m)≤3*source m+1
      rw [show 27423+13824*otherParam m=row166Start m from yu]
      omega

/-- Only the terminal-row exclusion is needed from the finite paper data in the converse. -/
private theorem keep_iff_of_terminal_contacts
    (contacts : ∀ e ∈ rows, ∀ b d : ℕ, term e=some (b,d) → ∀ i m : ℕ,
      b+d*i=source m → e=(4490,11,12) ∨ e=(28347,3399,3456)) (m : ℕ) :
    Keep (source m) ↔ live (rowThreeStart m) ∨ live (row166Start m) := by
  constructor
  · intro kept
    obtain ⟨odd,nonunit,nt,xt,nu,yu,_,_⟩ := source_arithmetic m
    rcases kept with even | unit | ⟨e,mem,b,d,terminal,i,hit,alive,_⟩
    · omega
    · exact (unit nonunit).elim
    rcases contacts e mem b d terminal i m hit with he|he
    · change e=three at he
      subst e
      have same : (63,32)=(b,d) := Option.some.inj (three_term.symm.trans terminal)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      change live (95+48*i) at alive
      have hi : i=threeParam m := by change 63+32*threeParam m=source m at nt; omega
      rw [hi,show 95+48*threeParam m=rowThreeStart m from xt] at alive
      exact Or.inl alive
    · change e=other at he
      subst e
      have same : (26031,13122)=(b,d) := Option.some.inj (other_term.symm.trans terminal)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      change live (27423+13824*i) at alive
      have hi : i=otherParam m := by change 26031+13122*otherParam m=source m at nu; omega
      rw [hi,show 27423+13824*otherParam m=row166Start m from yu] at alive
      exact Or.inr alive
  · intro either
    exact either.elim (keep_of_live m).1 (keep_of_live m).2

/-- All original owner parameters and both actual live-start alternatives, at the original cost. -/
theorem keep_iff (m : ℕ) :
    Keep (source m) ↔ live (rowThreeStart m) ∨ live (row166Start m) :=
  keep_iff_of_terminal_contacts OneFamilyOwnerKeepIncidence.terminal_contacts m

#print axioms keep_iff
end CollatzConjecture.OneFamilyOwnerKeepTwoStarts

namespace CollatzConjecture.OneFamilyOwnerKeepTwoStarts
open Function OneFamilyRetainedSource OneFamilyOwnerKeepSource
open private Prefix prefix_ge affine_run survives from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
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

private theorem live_project (m : ℕ) (hx : live (rowThreeStart m)) : live (row166Start m) := by
  have smaller : row166Start m ≤ rowThreeStart m := by dsimp [row166Start,rowThreeStart]; omega
  have size : Nat.size (row166Start m) ≤ Nat.size (rowThreeStart m) :=
    Nat.size_le.mpr (smaller.trans_lt (Nat.size_le.mp (le_refl _)))
  have prefixOK : Prefix 62 80288700206499319495455 90771815900706276114432 := by decide +kernel
  have hit : shortcutStep^[62] (row166Start m) = shortcutStep^[53] (rowThreeStart m) := by
    rw [row166Start,rowThreeStart,
      affine_run 62 _ _ m (by decide +kernel),affine_run 53 _ _ m (by decide +kernel)]
    have base : shortcutStep^[62] 80288700206499319495455 =
        shortcutStep^[53] 114317309473707038890991 := by decide +kernel
    have slope : shortcutSlope 62 80288700206499319495455*(90771815900706276114432/2^62) =
      shortcutSlope 53 114317309473707038890991*(129243464436747803295744/2^53) := by decide +kernel
    rw [base,slope]
  apply survives
  intro i within
  by_cases first : i≤62
  · exact prefix_ge prefixOK m i first
  · let z := i-62
    have split : i=z+62 := by dsimp [z]; omega
    have price : z+53≤Nat.size (rowThreeStart m) := by dsimp [z]; omega
    have safe := live_lower (rowThreeStart m) _ _ (by dsimp [rowThreeStart]; omega) hx (z+53) price
    rw [iterate_add_apply] at safe
    rw [split,iterate_add_apply,hit]
    exact smaller.trans safe

/-- For every original owner parameter, the row-166 live test alone characterizes retention. -/
theorem keep_iff_row166 (m : ℕ) :
    OneFamilyRetainedSource.Keep (SparseOwnerReturns.source m) ↔
      OneFamilyRetainedSource.live (OneFamilyOwnerKeepSource.row166Start m) := by
  rw [keep_iff]
  exact ⟨fun h => h.elim (live_project m) id, Or.inr⟩

#print axioms keep_iff_row166
end CollatzConjecture.OneFamilyOwnerKeepTwoStarts
