import Collatz.Community.Ledger.B09Unified

/-!
Fixed ternary and mixed progressions at unmodified Unified prices.
The direct path for 204 is also in ryansandford's n-1c4052e950.
The seven-link path for 57 uses the same modulus.
-/
namespace CollatzConjecture.B09Ternary
open AdjacentSmoothTransport B09Transfer B09Order
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
variable {P : ℕ → Prop} {W : ℕ → ℕ}
  (inv : ∀ n, P n ↔ P (shortcutStep n))

def Face (W : ℕ → ℕ) := ∀ c, c%288=82 ∨ c%288=244 ∨ c%144=91 → W c=c

private theorem pay {j : ℕ} (face : Face W) (prior : Below W P (b9 j)) (c : ℕ)
    (pos : 0<c) (bot : c%288=82 ∨ c%288=244 ∨ c%144=91)
    (small : c<b9 j) : Q P c := by
  apply prior c pos (by omega)
  rw [face _ bot, face (b9 j) (Or.inl (by unfold b9;omega))]
  exact small

include inv

private theorem normalized (j : ℕ) :
    Q P (b9 j) ↔ (P (48340+59049*j) ↔ P (48341+59049*j)) := by
  rw [nine inv j]
  unfold Near
  rw [← Nat.add_assoc, ← Nat.add_assoc 2]

theorem direct (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (204+243*t))) : Q P (b9 (204+243*t)) := by
  have l0 := shortcutLabel_add_mul_of_eq (k:=22) (r:=31817467) (y:=12094337) (c:=13)
    (β:=37748736) (γ:=14348907) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r0 := shortcutLabel_add_mul_of_eq (k:=22) (r:=286357202) (y:=12094336) (c:=11)
    (β:=339738624) (γ:=14348907) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p0 := pay face prior (31817467+37748736*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p0
  rw [show 9*(31817467+37748736*t)-1=286357202+339738624*t by omega,l0,r0] at p0
  rw [normalized inv,show 48340+59049*(204+243*t)=12094336+14348907*t by omega,
    show 48341+59049*(204+243*t)=12094337+14348907*t by omega]
  exact p0.symm

theorem seven (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (57+243*t))) : Q P (b9 (57+243*t)) := by
  have l0 := shortcutLabel_add_mul_of_eq (k:=22) (r:=8981812) (y:=126451) (c:=10)
    (β:=37748736) (γ:=531441) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r0 := shortcutLabel_add_mul_of_eq (k:=22) (r:=80836307) (y:=3414133) (c:=11)
    (β:=339738624) (γ:=14348907) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p0 := pay face prior (8981812+37748736*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p0
  rw [show 9*(8981812+37748736*t)-1=80836307+339738624*t by omega,l0,r0] at p0
  have l1 := shortcutLabel_add_mul_of_eq (k:=14) (r:=2841931) (y:=126451) (c:=6)
    (β:=11943936) (γ:=531441) (u:=729) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r1 := shortcutLabel_add_mul_of_eq (k:=14) (r:=25577378) (y:=3414170) (c:=7)
    (β:=107495424) (γ:=14348907) (u:=6561) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p1 := pay face prior (2841931+11943936*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p1
  rw [show 9*(2841931+11943936*t)-1=25577378+107495424*t by omega,l1,r1] at p1
  have l2 := shortcutLabel_add_mul_of_eq (k:=15) (r:=631540) (y:=126454) (c:=8)
    (β:=2654208) (γ:=531441) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r2 := shortcutLabel_add_mul_of_eq (k:=15) (r:=5683859) (y:=3414170) (c:=9)
    (β:=23887872) (γ:=14348907) (u:=729) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p2 := pay face prior (631540+2654208*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p2
  rw [show 9*(631540+2654208*t)-1=5683859+23887872*t by omega,l2,r2] at p2
  have l3 := shortcutLabel_add_mul_of_eq (k:=17) (r:=842059) (y:=126454) (c:=9)
    (β:=3538944) (γ:=531441) (u:=27) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r3 := shortcutLabel_add_mul_of_eq (k:=17) (r:=7578530) (y:=126452) (c:=7)
    (β:=31850496) (γ:=531441) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p3 := pay face prior (842059+3538944*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p3
  rw [show 9*(842059+3538944*t)-1=7578530+31850496*t by omega,l3,r3] at p3
  have l4 := shortcutLabel_add_mul_of_eq (k:=22) (r:=8981938) (y:=126452) (c:=10)
    (β:=37748736) (γ:=531441) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r4 := shortcutLabel_add_mul_of_eq (k:=22) (r:=80837441) (y:=4684) (c:=5)
    (β:=339738624) (γ:=19683) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p4 := pay face prior (8981938+37748736*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p4
  rw [show 9*(8981938+37748736*t)-1=80837441+339738624*t by omega,l4,r4] at p4
  have l5 := shortcutLabel_add_mul_of_eq (k:=14) (r:=35083) (y:=4684) (c:=7)
    (β:=147456) (γ:=19683) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r5 := shortcutLabel_add_mul_of_eq (k:=14) (r:=315746) (y:=14050) (c:=6)
    (β:=1327104) (γ:=59049) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p5 := pay face prior (35083+147456*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p5
  rw [show 9*(35083+147456*t)-1=315746+1327104*t by omega,l5,r5] at p5
  have l6 := shortcutLabel_add_mul_of_eq (k:=18) (r:=15156811) (y:=14050) (c:=5)
    (β:=63700992) (γ:=59049) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r6 := shortcutLabel_add_mul_of_eq (k:=18) (r:=136411298) (y:=3414134) (c:=8)
    (β:=573308928) (γ:=14348907) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p6 := pay face prior (15156811+63700992*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p6
  rw [show 9*(15156811+63700992*t)-1=136411298+573308928*t by omega,l6,r6] at p6
  rw [normalized inv,show 48340+59049*(57+243*t)=3414133+14348907*t by omega,
    show 48341+59049*(57+243*t)=3414134+14348907*t by omega]
  exact p0.symm.trans (p1.trans (p2.symm.trans (p3.trans (p4.trans (p5.trans (p6))))))

theorem signed (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (99+144*t))) : Q P (b9 (99+144*t)) := by
  have l0 := shortcutLabel_add_mul_of_eq (k:=20) (r:=6541714) (y:=1516) (c:=5)
    (β:=9437184) (γ:=2187) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r0 := shortcutLabel_add_mul_of_eq (k:=20) (r:=58875425) (y:=29839346) (c:=12)
    (β:=84934656) (γ:=43046721) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p0 := pay face prior (6541714+9437184*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p0
  rw [show 9*(6541714+9437184*t)-1=58875425+84934656*t by omega,l0,r0] at p0
  have l1 := shortcutLabel_add_mul_of_eq (k:=9) (r:=28747) (y:=1516) (c:=3)
    (β:=41472) (γ:=2187) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r1 := shortcutLabel_add_mul_of_eq (k:=9) (r:=258722) (y:=122795) (c:=5)
    (β:=373248) (γ:=177147) (u:=729) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p1 := pay face prior (28747+41472*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p1
  rw [show 9*(28747+41472*t)-1=258722+373248*t by omega,l1,r1] at p1
  have l2 := shortcutLabel_add_mul_of_eq (k:=16) (r:=1226539) (y:=122795) (c:=8)
    (β:=1769472) (γ:=177147) (u:=27) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r2 := shortcutLabel_add_mul_of_eq (k:=16) (r:=11038850) (y:=3315401) (c:=9)
    (β:=15925248) (γ:=4782969) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p2 := pay face prior (1226539+1769472*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p2
  rw [show 9*(1226539+1769472*t)-1=11038850+15925248*t by omega,l2,r2] at p2
  have l3 := shortcutLabel_add_mul_of_eq (k:=18) (r:=14718475) (y:=3315401) (c:=10)
    (β:=21233664) (γ:=4782969) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r3 := shortcutLabel_add_mul_of_eq (k:=18) (r:=132466274) (y:=9946192) (c:=9)
    (β:=191102976) (γ:=14348907) (u:=729) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p3 := pay face prior (14718475+21233664*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p3
  rw [show 9*(14718475+21233664*t)-1=132466274+191102976*t by omega,l3,r3] at p3
  have l4 := shortcutLabel_add_mul_of_eq (k:=19) (r:=3270772) (y:=368387) (c:=10)
    (β:=4718592) (γ:=531441) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r4 := shortcutLabel_add_mul_of_eq (k:=19) (r:=29436947) (y:=9946192) (c:=11)
    (β:=42467328) (γ:=14348907) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p4 := pay face prior (3270772+4718592*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p4
  rw [show 9*(3270772+4718592*t)-1=29436947+42467328*t by omega,l4,r4] at p4
  have lo := shortcutLabel_add_mul_of_eq (k:=4) (r:=5894191) (y:=29839346) (c:=4)
    (β:=8503056) (γ:=43046721) (u:=531441) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=4) (r:=5894192) (y:=368387) (c:=0)
    (β:=8503056) (γ:=531441) (u:=531441) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [normalized inv,show 48340+59049*(99+144*t)=5894191+8503056*t by omega,
    show 48341+59049*(99+144*t)=5894192+8503056*t by omega]
  exact lo.trans (p0.symm.trans (p1.trans (p2.trans (p3.trans (p4.symm.trans (hi.symm))))))

theorem shift (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (3571+3888*t))) : Q P (b9 (3571+3888*t)) := by
  have l0 := shortcutLabel_add_mul_of_eq (k:=25) (r:=277431355) (y:=54247) (c:=8)
    (β:=301989888) (γ:=59049) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r0 := shortcutLabel_add_mul_of_eq (k:=25) (r:=2496882194) (y:=1067743619) (c:=15)
    (β:=2717908992) (γ:=1162261467) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p0 := pay face prior (277431355+301989888*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p0
  rw [show 9*(277431355+301989888*t)-1=2496882194+2717908992*t by omega,l0,r0] at p0
  have l1 := shortcutLabel_add_mul_of_eq (k:=19) (r:=13004587) (y:=54247) (c:=7)
    (β:=14155776) (γ:=59049) (u:=27) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r1 := shortcutLabel_add_mul_of_eq (k:=19) (r:=117041282) (y:=13182020) (c:=10)
    (β:=127401984) (γ:=14348907) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p1 := pay face prior (13004587+14155776*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p1
  rw [show 9*(13004587+14155776*t)-1=117041282+127401984*t by omega,l1,r1] at p1
  have lo := shortcutLabel_add_mul_of_eq (k:=4) (r:=210912319) (y:=1067743619) (c:=4)
    (β:=229582512) (γ:=1162261467) (u:=14348907) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=4) (r:=210912320) (y:=13182020) (c:=0)
    (β:=229582512) (γ:=14348907) (u:=14348907) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [normalized inv,show 48340+59049*(3571+3888*t)=210912319+229582512*t by omega,
    show 48341+59049*(3571+3888*t)=210912320+229582512*t by omega]
  exact lo.trans (p0.symm.trans (p1.trans (hi.symm)))

#print axioms direct
#print axioms seven
#print axioms signed
#print axioms shift
end CollatzConjecture.B09Ternary

namespace CollatzConjecture.B09Ternary
open AdjacentSmoothTransport B09Order WalletUnifiedResidual
theorem unified (J : ℕ → ℕ) : Face (V J) := by
  intro c h
  apply WalletBottomFork.face J c
  rcases h with a|b|d
  · exact Or.inr (Or.inr a)
  · exact Or.inl b
  · exact Or.inr (Or.inl d)

theorem original_price (J : ℕ → ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Step (V J) P (b9 (57+243*t)) ∧ Step (V J) P (b9 (204+243*t)) ∧
    Step (V J) P (b9 (99+144*t)) ∧ Step (V J) P (b9 (3571+3888*t)) :=
  ⟨seven inv (unified J) t, direct inv (unified J) t,
    signed inv (unified J) t, shift inv (unified J) t⟩
#print axioms original_price
end CollatzConjecture.B09Ternary
