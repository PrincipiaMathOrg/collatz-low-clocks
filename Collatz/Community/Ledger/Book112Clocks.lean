import Collatz.Community.Ledger.KeptPairClock
import Collatz.Community.Ledger.Row314CommonRank

namespace CollatzConjecture.Book112Clocks
open Function KeptPairTile KeptPairLanguage KeptPairClock
open LaneSevenDirect (along)
open Row314CommonRank (Paid parent)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def C (j : ℕ) := 248306482+169869312*j
def A (j : ℕ) := 165537586+113246208*j
def B (j : ℕ) := 1636786+1119744*j
def h (j : ℕ) := 862175+589824*j
def J (u : ℕ) := 40+256*u
def seed (u : ℕ) := 62746607+387420489*u

theorem address (j : ℕ) : parent (h j)=C j := by unfold parent h C;omega

theorem lower (u : ℕ) : shortcutStep^[29] (C (J u))=shortcutStep^[30] (A (J u)) := by
  rw [show C (J u)=C 40+43486543872*u by unfold C J;omega,
    show A (J u)=A 40+28991029248*u by unfold A J;omega,
    along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[29] (C 40)=shortcutStep^[30] (A 40) by decide +kernel,
    show shortcutSlope 29 (C 40)*(43486543872/2^29)=
      shortcutSlope 30 (A 40)*(28991029248/2^30) by decide +kernel]

theorem upper (u : ℕ) :
    shortcutStep^[29] (9*C (J u)-1)=3*seed u+2 ∧
    shortcutStep^[30] (9*A (J u)-1)=seed u := by
  rw [show 9*C (J u)-1=9*C 40-1+391378894848*u by unfold C J;omega,
    show 9*A (J u)-1=9*A 40-1+260919263232*u by unfold A J;omega,
    along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[29] (9*C 40-1)=188239823 by decide +kernel,
    show shortcutStep^[30] (9*A 40-1)=62746607 by decide +kernel,
    show shortcutSlope 29 (9*C 40-1)*(391378894848/2^29)=1162261467 by decide +kernel,
    show shortcutSlope 30 (9*A 40-1)*(260919263232/2^30)=387420489 by decide +kernel]
  unfold seed;omega

theorem disjoint (u : ℕ) :
    shortcutStep^[28] (9*C (J u)-1) ≠ shortcutStep^[29] (9*A (J u)-1) := by
  intro e
  have f : shortcutStep^[29] (9*C (J u)-1) = shortcutStep^[30] (9*A (J u)-1) :=
    by rw [show 29=28+1 by rfl, show 30=29+1 by rfl, iterate_succ_apply', iterate_succ_apply' shortcutStep 29]; exact congrArg shortcutStep e
  rw [(upper u).1,(upper u).2] at f
  omega

def MeetsAt (u d : ℕ) :=
  shortcutStep^[d+29] (9*C (J u)-1)=shortcutStep^[d+30] (9*A (J u)-1)

theorem reduced (u d : ℕ) :
    MeetsAt u d ↔ shortcutStep^[d] (seed u)=shortcutStep^[d] (3*seed u+2) := by
  rw [MeetsAt,iterate_add_apply,iterate_add_apply shortcutStep d 30,(upper u).1,(upper u).2]
  exact eq_comm

theorem short (z : ℕ) : MeetsAt (3+4*z) 2 := by
  rw [reduced]
  rw [show seed (3+4*z)=1225008074+1549681956*z by unfold seed;omega,
      show 3*(1225008074+1549681956*z)+2=3675024224+4649045868*z by omega,
      along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
      show shortcutStep^[2] 1225008074=shortcutStep^[2] 3675024224 by decide +kernel,
      show shortcutSlope 2 1225008074*(1549681956/2^2)=
        shortcutSlope 2 3675024224*(4649045868/2^2) by decide +kernel]

theorem words (k : ℕ) {e w f} (ok : Word e w f) :
    let d:=k+bits (e::(w++[f]))
    ∃ r, r<2^d ∧ ∀ z, MeetsAt (r+2^d*z) d ∧ ∀ i, i<d → ¬MeetsAt (r+2^d*z) i := by
  obtain ⟨r,lt,hits⟩:=realize 62746607 387420489 k (by decide) ok
  refine ⟨r,lt,?_⟩
  intro z
  obtain ⟨_,_,_,_,_,_,path⟩:=outside ok (hits z)
  refine ⟨(reduced _ _).mpr (path.2.1.trans path.2.2.symm),?_⟩
  intro i hi a
  exact (path.1 i hi).1 ((reduced _ _).mp a)

theorem purchase {u d : ℕ} {W : ℕ → ℕ} (paid : W (A (J u))<W (C (J u))) (go : MeetsAt u d) :
    Paid W (h (J u)) := by
  refine .inr (.inr (.inl ?_))
  rw [address]
  exact ⟨A (J u), by unfold A;omega, by unfold A;omega, paid,
    ⟨29,30,lower u⟩,⟨d+29,d+30,go⟩⟩

#print axioms disjoint
#print axioms short
#print axioms words
#print axioms purchase
end CollatzConjecture.Book112Clocks
