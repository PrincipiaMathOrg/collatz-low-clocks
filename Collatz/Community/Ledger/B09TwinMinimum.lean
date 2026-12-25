import Collatz.Community.Ledger.B09OneTest
/-! Failure of one-test reduction forces two disjoint triples of failed
addresses. Each is witnessed on an invariant label satisfying Paid and Through. -/
namespace CollatzConjecture.B09TwinMinimum
open AdjacentSmoothTransport B09BottomDescent B09RankInterval B09OneTest
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def Triple (c v : ℕ) := v=c ∨ v=2*c ∨ v=3*c

structure First (P : ℕ → Prop) (V c : ℕ) : Prop where
  through : Through P V
  lower : V < 3*c
  large : 1 < c
  anchor : ¬P 1
  minimum : P (4*c-1)
  least : ∀ n, 0 < n → P n → 4*c-1 ≤ n
  earlier : ∀ v, 0 < v → v < c → Q P v
  triple : ∀ v, Triple c v → ¬P v ∧ P (9*v-1)

theorem four {P : ℕ → Prop} (inv : Stable P) {v : ℕ} (pos : 0 < v) :
    P (4*v-1) ↔ P (9*v-1) :=
  (odd_label inv (y:=6*v-1) (by omega) (by omega)).trans
    (odd_label inv (by omega) (by omega))

theorem existsFirst {P : ℕ → Prop} (inv : Stable P) {V : ℕ} (tr : Through P V)
    (big : 3 ≤ V) (no : ¬P 1) (ex : ∃ n, 0 < n ∧ P n) : ∃ c, First P V c := by
  classical
  let N := Nat.find ex
  have h : 0 < N ∧ P N := Nat.find_spec ex
  have least (m : ℕ) (p : 0 < m) (y : P m) : N ≤ m := Nat.find_min' ex ⟨p,y⟩
  have floor : 4*(V+1) ≤ 3*N+3 := by
    by_contra! low
    exact no ((interval inv tr h.1 (Or.inl low)).mp h.2)
  have bit : N%4=3 := by
    by_cases e : N%2=0
    · have w : P (N/2) := (double_label inv (N/2)).mp
        (by rw [show 2*(N/2)=N by omega];exact h.2)
      have := least _ (by omega) w
      omega
    by_contra z
    have w := (odd_label inv (x:=N) (y:=2*((3*N+1)/4)) (by omega) (by omega)).mp h.2
    have := least _ (by omega) ((double_label inv _).mp w)
    omega
  let c := (N+1)/4
  have eq : 4*c-1=N := by unfold c;omega
  have lc : 1 < c := by omega
  have high : P (12*c-1) := by
    rcases B09RunRank.fork inv (by omega : N%2=1) with l|⟨_,r⟩
    · have := least _ (by omega) (l.mp h.2)
      omega
    rw [show 12*c-1=3*(N+1)-1 by omega]
    exact r.mp h.2
  have below {m : ℕ} (p : 0 < m) (s : m < N) : ¬P m := fun w => (Nat.not_le.mpr s) (least _ p w)
  refine ⟨c,tr,by omega,lc,no,eq.symm ▸ h.2,by rw [eq];exact least,?_,?_⟩
  · intro v pv sv
    exact iff_of_false (below pv (by omega)) (fun w =>
      below (by omega : 0<4*v-1) (by omega) ((four inv pv).mpr w))
  intro v flag
  constructor
  · unfold Triple at flag;exact below (by omega) (by omega)
  apply (four inv (by unfold Triple at flag;omega : 0 < v)).mp
  rcases flag with f|f|f
  · rw [f,eq];exact h.2
  · rw [f];exact (odd_label inv (y:=12*c-1) (by omega) (by omega)).mpr high
  rw [f,show 4*(3*c)-1=12*c-1 by omega];exact high

theorem separate {H x y n : ℕ} (ne : ¬Path H x y) (a : Path H x n) (b : Path H y n) : False :=
  ne (reach.mpr (fun _ inv paid =>
    (B09OneTest.sound a inv paid).trans (B09OneTest.sound b inv paid).symm))

theorem minimum {H V x : ℕ} (big : 3 ≤ V) (pos : 0 < x) (outside : ¬Known H V x) :
    ∃ c, First (Path H x) V c := by
  have miss (n : ℕ) (k : Known H V n) : ¬Path H x n := by
    intro v
    exact outside (fun _ inv paid tr =>
      (B09OneTest.sound v inv paid).trans (k _ inv paid tr))
  have tr : Through (Path H x) V := by
    intro v h l
    have z := ends H V v h l
    exact iff_of_false (miss _ z.2) (miss _ z.1)
  exact existsFirst (pathStable H x) tr big (miss _ (fun _ _ _ _ => Iff.rfl)) ⟨x,pos,.start⟩

theorem twice {H V x y : ℕ} (big : 3 ≤ V) (xp : 0 < x) (yp : 0 < y)
    (bad : ¬One H V x y) :
    ∃ c d, First (Path H x) V c ∧ First (Path H y) V d ∧
      (∀ v, Triple c v → Triple d v → False) ∧ ¬Path H x y := by
  rw [B09OneTest.exact] at bad
  have ne : ¬Path H x y := fun e => bad (Or.inl e)
  obtain ⟨c,l⟩ := minimum big xp (fun k => bad (Or.inr (Or.inl k)))
  obtain ⟨d,r⟩ := minimum big yp (fun k => bad (Or.inr (Or.inr k)))
  exact ⟨c,d,l,r,fun v a b => separate ne (l.triple v a).2 (r.triple v b).2,ne⟩

#print axioms existsFirst
#print axioms twice
end CollatzConjecture.B09TwinMinimum
