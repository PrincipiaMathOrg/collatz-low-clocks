import Collatz.Community.Ledger.B09ShiftReturn
import Collatz.Community.Ledger.B09RankInterval

/-! A single 78-step word for all long initial runs on the sparse arm.
The three earlier comparisons have respective addresses
(64N-172)/9, (19683N-54272)/1024 and 4N-12, with N = 3v+1.
The implication on tripling itself needs no shared interval. -/
namespace CollatzConjecture.B09LongRun
open AdjacentSmoothTransport B09BottomDescent B09RankInterval B09ShiftReturn
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

def permit (c : Form) : Bool :=
  decide ((c.1%144=91 ∧ c.2%144=0 ∨
    (c.1%288=244 ∨ c.1%288=82) ∧ c.2%288=0) ∧
    c.1 ≤ 50388427 ∧ c.2 ≤ 816293376)

def word := unpack 78 512468236893971219518159490509844144631897036804292026667443788087

theorem checked : follow permit (1310719,21233664) word = some (655359,10616832) :=
  by decide +kernel

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem bridge {N H : ℕ} (paid : Paid P H) (b : N%524288=0) (tr : N%81=37)
    (fee : 19683*N < 1024*H + 54272) :
    P (N/2-1) ↔ P (N/4-1) := by
  obtain ⟨i,rfl⟩ : ∃ i, N=2621440+42467328*i := by
    let u := N/524288
    have l : N=524288*u := by unfold u; omega
    have e : 524288*u%81=37 := by rw [←l]; exact tr
    have c : u%81=5 := by
      calc
        u%81 = ((68*524288)%81*u)%81 := by norm_num
        _ = (68*524288*u)%81 := by rw [Nat.mod_mul_mod]
        _ = (68*(524288*u))%81 := by rw [Nat.mul_assoc]
        _ = 5 := by rw [Nat.mul_mod,e]
    refine ⟨u/81,?_⟩
    rw [l]; omega
  have g (c : Form) (pos : 0<value c i) (_ : value c i%9=1)
      (go : permit c=true) : P (value c i) ↔ P (9*value c i-1) := by
    simp only [permit,decide_eq_true_eq] at go
    apply paid _ pos
    · unfold Bottom value
      rcases go.1 with ⟨a,b⟩ | ⟨a|a,b⟩
      · exact Or.inl (test_mod _ _ _ _ _ a b)
      · exact Or.inr (Or.inl (test_mod _ _ _ _ _ a b))
      · exact Or.inr (Or.inr (test_mod _ _ _ _ _ a b))
    have h := Nat.mul_le_mul_right i go.2.2
    unfold value
    omega
  have w := walk_label inv g _ _ _ checked
  change P (1310719+21233664*i) ↔ P (655359+10616832*i) at w
  rwa [show (2621440+42467328*i)/2-1=1310719+21233664*i by omega,
    show (2621440+42467328*i)/4-1=655359+10616832*i by omega]

private theorem quarter {v : ℕ} (bit : v%8=5) : P v ↔ P ((v-1)/4) := by
  have a := odd_label inv (x:=v) (y:=2*((3*v+1)/4)) (by omega) (by omega)
  have b := odd_label inv (x:=(v-1)/4) (y:=(3*v+1)/8) (by omega) (by omega)
  rw [double_label inv,show (3*v+1)/4=2*((3*v+1)/8) by omega,double_label inv] at a
  exact a.trans b.symm

theorem drop {v H : ℕ} (paid : Paid P H) (b : (3*v+1)%524288=0) (tr : v%27=12)
    (fee : 19683*(3*v+1) < 1024*H + 54272) (bad : ¬B09ShiftReturn.K P (3*v)) :
    (P (3*v) ↔ P v) ↔ (P (3*((v-1)/4)) ↔ P ((v-1)/4)) := by
  have r : (3*v+1)%81=37 := by
    clear b fee
    have g : v=27*(v/27)+12 := by omega
    rw [show 3*v+1=37+81*(v/27) by omega];exact test_mod 37 81 _ 81 37 (by decide) (by decide)
  have h := bridge inv paid b r fee
  have bb : (3*v+1)%32=0 := by
    rw [← Nat.mod_mod_of_dvd _ (show 32 ∣ (524288:ℕ) by decide), b]
  clear b r tr fee
  have c : P (3*v) ↔ P (3*((v-1)/4)) := by
    rcases B09RunRank.fork inv (n:=3*v) (by omega) with a|⟨_,a⟩
    · rw [show (3*v+1)/2-1=3*v/2 by omega,show (3*v+1)/4-1=3*((v-1)/4) by omega] at h
      exact a.trans h
    · unfold B09ShiftReturn.K at bad
      rw [show 3*(3*v+1)-1=3*(3*v)+2 by omega] at a
      exact (bad a).elim
  rw [c,quarter inv (v:=v) (by omega)]

def seed (t : ℕ) := 8949+157464*t

theorem sparse {t : ℕ} (paid : Paid P (b9 (32*t+1)))
    (b : t%65536=65092) (bad : ¬Q P (b9 (32*t+1))) :
    (P (3*seed t) ↔ P (seed t)) ↔
      (P (3*((seed t-1)/4)) ↔ P ((seed t-1)/4)) := by
  have rb : (3*seed t+1)%524288=0 := by
    have e : 3*seed t+1=30748966912+30958682112*(t/65536) := by unfold seed;omega
    rw [e]; exact test_mod _ _ _ _ _ (by decide) (by decide)
  clear b
  refine drop inv paid rb (test_mod 8949 157464 t 27 12 (by decide) (by decide))
    (by clear rb;unfold seed b9;omega) ?_
  clear rb
  rw [show 32*t+1=8*(4*t)+1 by ring,B09ShiftReturn.start inv] at bad
  rwa [show 3*seed t=26847+118098*(4*t) by unfold seed;omega]

theorem through {t V : ℕ} (paid : Paid P (b9 (32*t+1)))
    (b : t%65536=65092) (bad : ¬Q P (b9 (32*t+1)))
    (base : Through P V) (cost : (seed t-1)/4 ≤ V) :
    P (3*seed t) ↔ P (seed t) :=
  (sparse inv paid b bad).mpr (base _ (by
    have e : t%4=0 := by
      rw [← Nat.mod_mod_of_dvd _ (show 4 ∣ (65536:ℕ) by decide), b]
    clear b bad cost
    unfold seed
    omega) cost)

#print axioms bridge
#print axioms drop
#print axioms through
end CollatzConjecture.B09LongRun
