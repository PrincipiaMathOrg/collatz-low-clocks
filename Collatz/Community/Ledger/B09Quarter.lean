import Collatz.Community.Ledger.B09Unified

/-!
Four short binary comparisons and a return to the normalized pair.
-/
namespace CollatzConjecture.B09Quarter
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

theorem eight (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (20+128*t))) : Q P (b9 (20+128*t)) := by
  have l0 := shortcutLabel_add_mul_of_eq (k:=17) (r:=5180338) (y:=86437) (c:=7)
    (β:=31850496) (γ:=531441) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r0 := shortcutLabel_add_mul_of_eq (k:=17) (r:=46623041) (y:=259310) (c:=6)
    (β:=286654464) (γ:=1594323) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p0 := pay face prior (5180338+31850496*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p0
  rw [show 9*(5180338+31850496*t)-1=46623041+286654464*t by omega,l0,r0] at p0
  have l1 := shortcutLabel_add_mul_of_eq (k:=17) (r:=5180347) (y:=2333792) (c:=10)
    (β:=31850496) (γ:=14348907) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r1 := shortcutLabel_add_mul_of_eq (k:=17) (r:=46623122) (y:=259310) (c:=6)
    (β:=286654464) (γ:=1594323) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p1 := pay face prior (5180347+31850496*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p1
  rw [show 9*(5180347+31850496*t)-1=46623122+286654464*t by omega,l1,r1] at p1
  have lo := shortcutLabel_add_mul_of_eq (k:=7) (r:=1229320) (y:=86437) (c:=2)
    (β:=7558272) (γ:=531441) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=7) (r:=1229321) (y:=2333792) (c:=5)
    (β:=7558272) (γ:=14348907) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [normalized inv,show 48340+59049*(20+128*t)=1229320+7558272*t by omega,
    show 48341+59049*(20+128*t)=1229321+7558272*t by omega]
  exact lo.trans (p0.trans (p1.symm.trans (hi.symm)))

theorem sixteen (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (220+256*t))) : Q P (b9 (220+256*t)) := by
  have l0 := shortcutLabel_add_mul_of_eq (k:=18) (r:=54946738) (y:=458407) (c:=7)
    (β:=63700992) (γ:=531441) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r0 := shortcutLabel_add_mul_of_eq (k:=18) (r:=494520641) (y:=4125659) (c:=7)
    (β:=573308928) (γ:=4782969) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p0 := pay face prior (54946738+63700992*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p0
  rw [show 9*(54946738+63700992*t)-1=494520641+573308928*t by omega,l0,r0] at p0
  have l1 := shortcutLabel_add_mul_of_eq (k:=16) (r:=13736683) (y:=4125659) (c:=9)
    (β:=15925248) (γ:=4782969) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r1 := shortcutLabel_add_mul_of_eq (k:=16) (r:=123630146) (y:=1375220) (c:=6)
    (β:=143327232) (γ:=1594323) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p1 := pay face prior (13736683+15925248*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p1
  rw [show 9*(13736683+15925248*t)-1=123630146+143327232*t by omega,l1,r1] at p1
  have lo := shortcutLabel_add_mul_of_eq (k:=8) (r:=13039120) (y:=458407) (c:=2)
    (β:=15116544) (γ:=531441) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=8) (r:=13039121) (y:=1375220) (c:=3)
    (β:=15116544) (γ:=1594323) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [normalized inv,show 48340+59049*(220+256*t)=13039120+15116544*t by omega,
    show 48341+59049*(220+256*t)=13039121+15116544*t by omega]
  exact lo.trans (p0.trans (p1.trans (hi.symm)))

theorem oneTwelve (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (60+128*t))) : Q P (b9 (60+128*t)) := by
  have l0 := shortcutLabel_add_mul_of_eq (k:=6) (r:=598546) (y:=757538) (c:=4)
    (β:=1259712) (γ:=1594323) (u:=19683) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r0 := shortcutLabel_add_mul_of_eq (k:=6) (r:=5386913) (y:=6817814) (c:=4)
    (β:=11337408) (γ:=14348907) (u:=177147) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p0 := pay face prior (598546+1259712*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p0
  rw [show 9*(598546+1259712*t)-1=5386913+11337408*t by omega,l0,r0] at p0
  have l1 := shortcutLabel_add_mul_of_eq (k:=13) (r:=8512651) (y:=6817814) (c:=8)
    (β:=17915904) (γ:=14348907) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r1 := shortcutLabel_add_mul_of_eq (k:=13) (r:=76613858) (y:=252512) (c:=3)
    (β:=161243136) (γ:=531441) (u:=19683) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p1 := pay face prior (8512651+17915904*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p1
  rw [show 9*(8512651+17915904*t)-1=76613858+161243136*t by omega,l1,r1] at p1
  have lo := shortcutLabel_add_mul_of_eq (k:=7) (r:=3591280) (y:=757538) (c:=3)
    (β:=7558272) (γ:=1594323) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=7) (r:=3591281) (y:=252512) (c:=2)
    (β:=7558272) (γ:=531441) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [normalized inv,show 48340+59049*(60+128*t)=3591280+7558272*t by omega,
    show 48341+59049*(60+128*t)=3591281+7558272*t by omega]
  exact lo.trans (p0.trans (p1.trans (hi.symm)))

theorem oneSixty (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (236+256*t))) : Q P (b9 (236+256*t)) := by
  have l0 := shortcutLabel_add_mul_of_eq (k:=15) (r:=818443) (y:=54625) (c:=7)
    (β:=884736) (γ:=59049) (u:=27) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r0 := shortcutLabel_add_mul_of_eq (k:=15) (r:=7365986) (y:=163874) (c:=6)
    (β:=7962624) (γ:=177147) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p0 := pay face prior (818443+884736*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p0
  rw [show 9*(818443+884736*t)-1=7365986+7962624*t by omega,l0,r0] at p0
  have l1 := shortcutLabel_add_mul_of_eq (k:=17) (r:=3273778) (y:=54625) (c:=7)
    (β:=3538944) (γ:=59049) (u:=27) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r1 := shortcutLabel_add_mul_of_eq (k:=17) (r:=29464001) (y:=1474865) (c:=8)
    (β:=31850496) (γ:=1594323) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p1 := pay face prior (3273778+3538944*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p1
  rw [show 9*(3273778+3538944*t)-1=29464001+31850496*t by omega,l1,r1] at p1
  have l2 := shortcutLabel_add_mul_of_eq (k:=18) (r:=58928059) (y:=13273787) (c:=10)
    (β:=63700992) (γ:=14348907) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r2 := shortcutLabel_add_mul_of_eq (k:=18) (r:=530352530) (y:=1474865) (c:=6)
    (β:=573308928) (γ:=1594323) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have p2 := pay face prior (58928059+63700992*t) (by omega)
    (by omega) (by unfold b9;omega)
  unfold Q at p2
  rw [show 9*(58928059+63700992*t)-1=530352530+573308928*t by omega,l2,r2] at p2
  have lo := shortcutLabel_add_mul_of_eq (k:=8) (r:=13983904) (y:=163874) (c:=1)
    (β:=15116544) (γ:=177147) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=8) (r:=13983905) (y:=13273787) (c:=5)
    (β:=15116544) (γ:=14348907) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [normalized inv,show 48340+59049*(236+256*t)=13983904+15116544*t by omega,
    show 48341+59049*(236+256*t)=13983905+15116544*t by omega]
  exact lo.trans (p0.symm.trans (p1.trans (p2.symm.trans (hi.symm))))

def index (t : ℕ) := 56113+59049*t

theorem wide (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (60+64*t))) :
    Q P (b9 (60+64*t)) ↔ (P (3*index t + 2) ↔ P (9*index t + 7)) := by
  have al := shortcutLabel_add_mul_of_eq (k:=5) (r:=598546) (y:=505025) (c:=3)
    (β:=629856) (γ:=531441) (u:=19683) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have ar := shortcutLabel_add_mul_of_eq (k:=5) (r:=5386913) (y:=4545209) (c:=3)
    (β:=5668704) (γ:=4782969) (u:=177147) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have a := pay face prior (598546+629856*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at a
  rw [show 9*(598546+629856*t)-1=5386913+5668704*t by omega, al, ar] at a
  have bl := shortcutLabel_add_mul_of_eq (k:=12) (r:=8512651) (y:=4545209) (c:=7)
    (β:=8957952) (γ:=4782969) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have br := shortcutLabel_add_mul_of_eq (k:=12) (r:=76613858) (y:=168341) (c:=2)
    (β:=80621568) (γ:=177147) (u:=19683) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have b := pay face prior (8512651+8957952*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at b
  rw [show 9*(8512651+8957952*t)-1=76613858+80621568*t by omega, bl, br] at b
  have lo := shortcutLabel_add_mul_of_eq (k:=6) (r:=3591280) (y:=505025) (c:=2)
    (β:=3779136) (γ:=531441) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=6) (r:=3591281) (y:=505024) (c:=2)
    (β:=3779136) (γ:=531441) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [normalized inv, show 48340+59049*(60+64*t)=3591280+3779136*t by omega,
      show 48341+59049*(60+64*t)=3591281+3779136*t by omega]
  unfold index
  rw [show 3*(56113+59049*t)+2=168341+177147*t by omega,
      show 9*(56113+59049*t)+7=505024+531441*t by omega]
  exact iff_congr (lo.trans (a.trans b)) hi

theorem returnN (face : Face W) (t u : ℕ)
    (prior : Below W P (b9 (60+64*t))) (even : index t=2*u) :
    Q P (b9 (60+64*t)) ↔ (P (3*u+1) ↔ P (9*(3*u+1)+2)) := by
  rw [wide inv face t prior,even]
  have a := inv (3*(2*u)+2)
  have b := inv (9*(2*u)+7)
  rw [show 3*(2*u)+2=2*(3*u+1) by omega,shortcutStep_two_mul] at a
  rw [show 9*(2*u)+7=2*(9*u+3)+1 by omega,shortcutStep_two_mul_add_one,
    show 3*(9*u+3)+2=9*(3*u+1)+2 by omega] at b
  exact iff_congr (by convert a using 2; omega) (by convert b using 2; omega)

#print axioms wide
#print axioms eight
#print axioms sixteen
#print axioms oneTwelve
#print axioms oneSixty
#print axioms returnN
end CollatzConjecture.B09Quarter

namespace CollatzConjecture.B09Quarter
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
    Step (V J) P (b9 (20+128*t)) ∧ Step (V J) P (b9 (60+128*t)) ∧
    Step (V J) P (b9 (220+256*t)) ∧ Step (V J) P (b9 (236+256*t)) :=
  ⟨eight inv (unified J) t, oneTwelve inv (unified J) t,
    sixteen inv (unified J) t, oneSixty inv (unified J) t⟩
#print axioms original_price
end CollatzConjecture.B09Quarter
