import Collatz.Community.Ledger.B09RankThirteen

/-! At most one individual tripling argument per W lies beyond
the smaller common interval. Even there, its fork must be single.
The larger argument is known to us in advance as a function of W. -/
namespace CollatzConjecture.B09RankSeventeen
open AdjacentSmoothTransport B09BottomDescent B09RunRank B09RankInterval
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def band (W : ℕ) := (9*W+32)/32

def Extra (W v : ℕ) :=
  (W%8=6 ∧ 3*v=W+1 ∧ Single (W/2)) ∨
  (W%64=56 ∧ 8*v=3*W ∧ Single ((9*(W/8)-1)/2))

def Point (P : ℕ → Prop) (W : ℕ) :=
  ∀ v, Extra W v → (P (3*v) ↔ P v)

theorem unique {W v w : ℕ} (a : Extra W v) (b : Extra W w) : v=w := by
  unfold Extra at *;omega

theorem size {W v : ℕ} (a : Extra W v) : v%8=5 ∧ v≤B09RankThirteen.limit W := by
  unfold Extra at a;unfold B09RankThirteen.limit;omega

theorem room (j : ℕ) : 17*band (48341+59049*j)<b9 j := by unfold band b9;omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem half {n : ℕ} (ev : n%2=0) : P n ↔ P (n/2) := by
  simpa only [shortcutStep_of_mod_two_eq_zero ev] using inv n

private theorem down {a z : ℕ} (odd : a%2=1) (eq : 4*z=3*a+1) : P a ↔ P z :=
  (odd_label inv (y:=2*z) odd (by omega)).trans (double_label inv _)

/-- This is the 33 mod 64 case, where the right label would
otherwise need a tripling test as high as 3W/8. -/
theorem second {a : ℕ} (o : a%2=1)
    (swap : P (32*a+1) ↔ P (3*(32*a+1)-1)) : P (32*a+1) ↔ P (9*a) := by
  rw [swap,show 3*(32*a+1)-1=2*(48*a+1) by omega,double_label inv,
    down inv (a:=48*a+1) (z:=36*a+1) (by omega) (by omega),
    down inv (a:=36*a+1) (z:=27*a+1) (by omega) (by omega),
    show 27*a+1=2*((27*a+1)/2) by omega,double_label inv]
  exact (odd_label inv (by omega) (by omega)).symm

theorem odd {s : ℕ} (pos : 0<s) (swap : P (8*s+1) ↔ P (3*(8*s+1)-1))
    (t : Through P (band (8*s+1))) : P (8*s+1-1) ↔ P (8*s+1) := by
  unfold band at t
  rw [show 8*s+1-1=2*(2*(2*s)) by omega,double_label inv,double_label inv,double_label inv]
  refine (B09RankInterval.interval inv t pos (Or.inl (by omega))).trans (Iff.symm ?_)
  by_cases o : s%2=1
  · rw [swap,show 3*(8*s+1)-1=2*(12*s+1) by omega,double_label inv,
      down inv (a:=12*s+1) (z:=9*s+1) (by omega) (by omega),
      show 9*s+1=2*((9*s+1)/2) by omega,double_label inv,
      ←odd_label inv (x:=3*s) (y:=(9*s+1)/2) (by omega) (by omega)]
    exact B09RankInterval.interval inv t (by omega) (Or.inl (by omega))
  by_cases h : s%8=4
  · have e := second inv (a:=s/4) (by omega)
    rw [show 32*(s/4)+1=8*s+1 by omega] at e
    exact (e swap).trans (B09RankInterval.interval inv t (by omega) (Or.inl (by omega)))
  rw [down inv (a:=8*s+1) (z:=6*s+1) (by omega) (by omega),
      down inv (a:=6*s+1) (z:=9*(s/2)+1) (by omega) (by omega)]
  by_cases b : s%4=2
  · rw [half inv (by omega : (9*(s/2)+1)%2=0)]
    exact B09RankInterval.interval inv t (by omega) (Or.inl (by omega))
  rw [down inv (a:=9*(s/2)+1) (z:=(27*(s/2)+4)/4) (by omega) (by omega)]
  exact B09RankInterval.interval inv t (by omega) (Or.inr (by omega))

/-- Use an individual tripling test only on the longer fork.
Its own smaller label is settled by the common interval. -/
theorem onFork {W n v : ℕ} (t : Through P (band W)) (pt : Point P W)
    (m : n%4=3) (e : 2*n+1=3*v) (size : 16*n≤9*W)
    (ext : Single n → Extra W v) : P n ↔ P 1 := by
  unfold band at t
  rcases companion inv (show n%2=1 by omega) with a|⟨s,a⟩
  · exact a.trans (B09RankInterval.interval inv t (by omega) (Or.inl (by omega)))
  rw [a,e,pt v (ext s)]
  exact B09RankInterval.interval inv t (by omega) (Or.inl (by omega))

theorem right {W : ℕ} (large : 100≤W) (ev : W%2=0) (tr : W%3=2)
    (t : Through P (band W)) (pt : Point P W) : P W ↔ P 1 := by
  rw [half inv ev]
  by_cases b : W%8=6
  · exact onFork inv t pt (by omega) (v:=(W+1)/3) (by omega) (by omega)
      (fun s => Or.inl ⟨b,by omega,s⟩)
  unfold band at t
  by_cases h : W%4=0
  · rw [half inv (show (W/2)%2=0 by omega)]
    exact B09RankInterval.interval inv t (by omega) (Or.inl (by omega))
  rw [down inv (a:=W/2) (z:=(3*W+2)/8) (by omega) (by omega)]
  exact B09RankInterval.interval inv t (by omega) (Or.inl (by omega))

theorem left {W : ℕ} (large : 100≤W) (ev : W%2=0) (tr : W%3=2)
    (t : Through P (band W)) (pt : Point P W) : P ((W-1)/2) ↔ P 1 := by
  have i := t
  unfold band at i
  by_cases a : W%4=2
  · rw [half inv (show ((W-1)/2)%2=0 by omega)]
    exact B09RankInterval.interval inv i (by omega) (Or.inl (by omega))
  by_cases b : W%8=4
  · rw [down inv (a:=(W-1)/2) (z:=(3*W-4)/8) (by omega) (by omega)]
    exact B09RankInterval.interval inv i (by omega) (Or.inl (by omega))
  by_cases c : W%16=0
  · let v := (W-2)/6
    have e : (W-1)/2=3*v ∧ v%8=5 := by unfold v;omega
    rw [e.1,i v e.2 (by omega)]
    exact B09RankInterval.interval inv i (by omega) (Or.inl (by omega))
  let q := W/8
  have eq : W=8*q ∧ q%2=1 := by unfold q;omega
  rw [show (W-1)/2=2^2*q-1 by omega,shortcutLabel_two_pow_mul_sub_one inv,
      show 3^2*q-1=2*((9*q-1)/2) by omega,double_label inv]
  by_cases z : q%8=7
  · exact onFork inv t pt (by omega) (v:=3*q) (by omega) (by omega)
      (fun s => Or.inr ⟨by omega,by omega,s⟩)
  by_cases l : q%4=1
  · rw [half inv (show ((9*q-1)/2)%2=0 by omega)]
    exact B09RankInterval.interval inv i (by omega) (Or.inl (by omega))
  rw [down inv (a:=(9*q-1)/2) (z:=(27*q-1)/8) (by omega) (by omega)]
  exact B09RankInterval.interval inv i (by omega) (Or.inr (by omega))

theorem roll {W : ℕ} (large : 100≤W) (tr : W%3=2) (swap : P W ↔ P (3*W-1))
    (t : Through P (band W)) (pt : Point P W) : P (W-1) ↔ P W := by
  by_cases ev : W%2=0
  · rcases fork inv (show (W-1)%2=1 by omega) with h|⟨_,h⟩
    case inr =>
      rw [Nat.sub_add_cancel (by omega : 1≤W)] at h
      exact h.trans swap.symm
    exact h.trans ((left inv large ev tr t pt).trans (right inv large ev tr t pt).symm)
  by_cases one : W%8=1
  · obtain ⟨s,rfl⟩ : ∃ s, W=8*s+1 := ⟨W/8,by omega⟩
    exact odd inv (by omega) swap t
  exact B09OddPrice.immediate inv swap (by omega)

theorem b09 {j : ℕ} (paid : Paid P (b9 j))
    (t : Through P (band (48341+59049*j))) (pt : Point P (48341+59049*j)) : Q P (b9 j) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=48341+59049*j-1 by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega]
  exact roll inv (by omega) (by omega) (B09OddPrice.transfer inv paid (by omega) (by unfold b9;omega)) t pt

#print axioms unique
#print axioms size
#print axioms room
#print axioms second
#print axioms odd
#print axioms onFork
#print axioms right
#print axioms left
#print axioms roll
#print axioms b09
end CollatzConjecture.B09RankSeventeen
