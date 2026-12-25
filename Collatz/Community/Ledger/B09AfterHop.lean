import Collatz.Community.Ledger.B09FixedHop
import Collatz.Community.Ledger.B09RankInterval

/-! The congruences excluded by the long fork let a smaller interval
pay for the landing of a charged hop. No earlier Q is assumed. -/
namespace CollatzConjecture.B09AfterHop
open AdjacentSmoothTransport B09BottomDescent B09FixedHop B09RankInterval
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500

def Low (V a : ℕ) :=
  3*a≤4*V ∨ (2*a≤3*V ∧ a%32≠27) ∨ (a≤2*V ∧ a%3=0 ∧ a%8≠3)

def Room (V n : ℕ) :=
  n+9≤9*V ∨ (n%3=0 ∧ n+12≤12*V) ∨ (n%9=1 ∧ 3*n+32≤32*V)

theorem small_exclusion {a : ℕ} (h : flag (6*a+2)=true) : a%8≠3 := by
  intro u
  have k := (flag_spec 2 (12*(a/8)+5) (by omega)).mp (by
    rw [show 2^2*(12*(a/8)+5)=6*a+2 by omega];exact h)
  norm_num at k
  omega

theorem middle_exclusion {a : ℕ} (h : flag (9*a+5)=true) : a%32≠27 := by
  intro u
  have k := (flag_spec 3 (36*(a/32)+31) (by omega)).mp (by
    rw [show 2^3*(36*(a/32)+31)=9*a+5 by omega];exact h)
  norm_num at k
  omega

theorem middle_room {V a : ℕ} (cap : 8*a+15≤12*V) :
    let p := middle a
    if p.2=0 then Room V p.1 else Low V p.1 := by
  unfold middle
  dsimp only
  by_cases ev : (9*a+4)%2=0
  · rw [ite_eq_left ev,ite_eq_left rfl];left;dsimp only;omega
  rw [ite_eq_right ev]
  by_cases o : (9*a+4)%4=1
  · rw [ite_eq_left o,ite_eq_left rfl]
    right;right;dsimp only
    exact ⟨by omega,by omega⟩
  rw [ite_eq_right o]
  by_cases f : flag (9*a+4+1)=true
  · rw [ite_eq_left f,ite_eq_right (by dsimp only;omega)]
    right;left
    exact ⟨by dsimp only;omega,middle_exclusion f⟩
  rw [ite_eq_right f,ite_eq_left rfl];left;dsimp only;omega

private theorem unit_room {n V : ℕ} (cap : Room V n) (bit : n%2=1)
    (one : n%3=1) (f : flag (n+1)=true) : Low V ((n-1)/6) := by
  have ex := small_exclusion (a:=(n-1)/6) (by
    rw [show 6*((n-1)/6)+2=n+1 by omega];exact f)
  rcases cap with h|⟨h,_⟩|⟨h,g⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · omega
  · exact Or.inr (Or.inr ⟨by omega,by omega,ex⟩)

theorem advance {V n : ℕ} (cap : Room V n) :
    if (hop n).2=0 then Room V (hop n).1 else Low V (hop n).1 := by
  have lim : n+12≤12*V := by unfold Room at cap;omega
  unfold hop
  by_cases ev : n%2=0
  · rw [ite_eq_left ev,ite_eq_left rfl]; left;dsimp only;omega
  rw [ite_eq_right ev]
  by_cases o : n%4=1
  · rw [ite_eq_left o,ite_eq_left rfl]; left;dsimp only;omega
  rw [ite_eq_right o]
  by_cases tr : n%3=2
  · rw [ite_eq_left tr,ite_eq_left rfl]; left;dsimp only;omega
  rw [ite_eq_right tr]
  by_cases f : flag (n+1)=true
  · rw [ite_eq_left f]
    by_cases one : n%3=1
    · rw [ite_eq_left one,ite_eq_right (by dsimp only;omega)]
      exact unit_room cap (by omega) one f
    rw [ite_eq_right one]
    by_cases sev : n%8=7
    · rw [ite_eq_left sev,ite_eq_right (by dsimp only;omega)]
      left;dsimp only;omega
    rw [ite_eq_right sev]
    exact middle_room (V:=V) (a:=n/8) (by omega)
  rw [ite_eq_right f,ite_eq_left rfl]; left;dsimp only;omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem half {n : ℕ} (ev : n%2=0) : P n ↔ P (n/2) := by
  simpa only [shortcutStep_of_mod_two_eq_zero ev] using inv n

theorem down {n : ℕ} (m : n%4=1) : P n ↔ P ((3*n+1)/4) :=
  (odd_label inv (y:=2*((3*n+1)/4)) (by omega) (by omega)).trans (double_label inv _)

theorem center (a : ℕ) : P (8*a+3) ↔ P (9*a+4) := by
  rw [odd_label inv (x:=8*a+3) (y:=12*a+5) (by omega) (by omega),
    odd_label inv (x:=12*a+5) (y:=2*(9*a+4)) (by omega) (by omega),double_label inv]

theorem low {V a : ℕ} (t : Through P V) (p : 0<a) (fee : Low V a) : P a ↔ P 1 := by
  have lim : a≤2*V := by unfold Low at fee;omega
  have reg : a%8=3 → 2*a≤3*V ∧ a%32≠27 ∨ 3*a≤4*V := by unfold Low at fee;omega
  have alt : a%3≠0 → 2*a≤3*V := by unfold Low at fee;omega
  clear fee
  by_cases easy : 3*a≤4*V
  · exact B09RankInterval.interval inv t p (by omega)
  by_cases ev : a%2=0
  · exact (half inv ev).trans (B09RankInterval.interval inv t (by omega) (by omega))
  by_cases o : a%4=1
  · exact (down inv o).trans (B09RankInterval.interval inv t (by omega) (by omega))
  by_cases one : a%3=1
  · exact B09RankInterval.interval inv t p (by omega)
  by_cases two : a%3=2
  · have e := odd_label inv (x:=(2*a-1)/3) (y:=a) (by omega) (by omega)
    exact e.symm.trans (B09RankInterval.interval inv t (by omega) (by omega))
  by_cases sev : a%8=7
  · rw [show a=3*(a/3) by omega] -- the right side P 1 is fixed
    exact (t (a/3) (by omega) (by omega)).trans
      (B09RankInterval.interval inv t (by omega) (by omega))
  have s := reg (by omega)
  clear reg alt
  obtain ⟨u,e⟩ : ∃ u, a=8*u+3 := ⟨a/8,by omega⟩
  rw [e,center inv]
  by_cases b : (9*u+4)%2=0
  · exact (half inv b).trans (B09RankInterval.interval inv t (by omega) (by omega))
  exact (down inv (by omega)).trans (B09RankInterval.interval inv t (by omega) (by omega))

#print axioms small_exclusion
#print axioms middle_exclusion
#print axioms middle_room
#print axioms advance
#print axioms half
#print axioms down
#print axioms center
#print axioms low
end CollatzConjecture.B09AfterHop
