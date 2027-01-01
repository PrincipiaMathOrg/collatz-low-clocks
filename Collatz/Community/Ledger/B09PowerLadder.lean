import Collatz.Community.Ledger.B09DoubleGap

/-!
A forced block of labels on the lower powers of three for B09.
The four-link recurrence advances the odd comparison indices by two.
The block before the last two indices is unconditional under Below.
-/
namespace CollatzConjecture.B09PowerLadder
open AdjacentSmoothTransport B09Transfer B09Order B09DoubleGap
set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 6000
variable {P : ℕ → Prop} {W : ℕ → ℕ}
  (inv : ∀ n, P n ↔ P (shortcutStep n))

private theorem pay {j : ℕ} (face : Face W) (prior : Below W P (b9 j)) (c : ℕ)
    (pos : 0<c) (bot : c%288=82 ∨ c%288=244 ∨ c%144=91)
    (small : c<b9 j) : Q P c := by
  apply prior c pos (by omega)
  rw [face _ bot, face (b9 j) (Or.inl (by unfold b9;omega))]
  exact small

include inv

private theorem arm5 (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (435+512*t))) :
    P (16*(50263+59049*t)-1) ↔ P (512*(50263+59049*t)) := by
  have e0l := shortcutLabel_add_mul_of_eq (k:=12) (r:=2541691) (y:=4071302) (c:=8)
    (β:=2985984) (γ:=4782969) (u:=729) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0r := shortcutLabel_add_mul_of_eq (k:=12) (r:=22875218) (y:=109925045) (c:=9)
    (β:=26873856) (γ:=129140163) (u:=6561) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0 := pay face prior (2541691+2985984*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e0
  rw [show 9*(2541691+2985984*t)-1=22875218+26873856*t by omega, e0l, e0r] at e0
  have e1l := shortcutLabel_add_mul_of_eq (k:=19) (r:=108445483) (y:=109925045) (c:=12)
    (β:=127401984) (γ:=129140163) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1r := shortcutLabel_add_mul_of_eq (k:=19) (r:=976009346) (y:=12213893) (c:=8)
    (β:=1146617856) (γ:=14348907) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1 := pay face prior (108445483+127401984*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e1
  rw [show 9*(108445483+127401984*t)-1=976009346+1146617856*t by omega, e1l, e1r] at e1
  have e2l := shortcutLabel_add_mul_of_eq (k:=23) (r:=64263988) (y:=1357102) (c:=11)
    (β:=75497472) (γ:=1594323) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e2r := shortcutLabel_add_mul_of_eq (k:=23) (r:=578375891) (y:=12213893) (c:=11)
    (β:=679477248) (γ:=14348907) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e2 := pay face prior (64263988+75497472*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e2
  rw [show 9*(64263988+75497472*t)-1=578375891+679477248*t by omega, e2l, e2r] at e2
  have e3l := shortcutLabel_add_mul_of_eq (k:=16) (r:=1506187) (y:=1357102) (c:=10)
    (β:=1769472) (γ:=1594323) (u:=27) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e3r := shortcutLabel_add_mul_of_eq (k:=16) (r:=13555682) (y:=50263) (c:=5)
    (β:=15925248) (γ:=59049) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e3 := pay face prior (1506187+1769472*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e3
  rw [show 9*(1506187+1769472*t)-1=13555682+15925248*t by omega, e3l, e3r] at e3
  have z := shortcutLabel_two_pow_mul_sub_one inv 4 (50263+59049*t)
  rw [show 3^4*(50263+59049*t)-1=4071302+4782969*t by omega] at z
  exact z.trans ((e0.trans (e1.trans (e2.symm.trans (e3)))).trans (shortcutLabel_two_pow_mul inv 9 (50263+59049*t)).symm)

private theorem at5 (face : Face W) (j u : ℕ) (prior : Below W P (b9 j))
    (eq : 48341+59049*j=2^5*u) (div : 64 ∣ u) :
    P (u-1) ↔ P (48341+59049*j) := by
  obtain ⟨z,hz⟩ := div
  have rep : j+512*(47170*j+38617)=512*(1636*z)+435 := by linarith only [eq,hz]
  have rem := congrArg (fun n : ℕ => n%512) rep
  rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left] at rem
  change j%512=435 at rem
  obtain ⟨t,rfl⟩ : ∃ t, j=435+512*t :=
    ⟨j/512,by rw [←rem,Nat.mod_add_div]⟩
  clear rem rep hz
  rw [show u=16*(50263+59049*t) by linarith only [eq],
      show 48341+59049*(435+512*t)=512*(50263+59049*t) by omega]
  exact arm5 inv face t prior

private theorem arm7 (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (179+256*t))) :
    P (2*(41477+59049*t)-1) ↔ P (256*(41477+59049*t)) := by
  have e0l := shortcutLabel_add_mul_of_eq (k:=22) (r:=26515099) (y:=124430) (c:=9)
    (β:=37748736) (γ:=177147) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0r := shortcutLabel_add_mul_of_eq (k:=22) (r:=238635890) (y:=3359609) (c:=10)
    (β:=339738624) (γ:=4782969) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0 := pay face prior (26515099+37748736*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e0
  rw [show 9*(26515099+37748736*t)-1=238635890+339738624*t by omega, e0l, e0r] at e0
  have e1l := shortcutLabel_add_mul_of_eq (k:=18) (r:=44744212) (y:=3359609) (c:=9)
    (β:=63700992) (γ:=4782969) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1r := shortcutLabel_add_mul_of_eq (k:=18) (r:=402697907) (y:=30236449) (c:=9)
    (β:=573308928) (γ:=43046721) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1 := pay face prior (44744212+63700992*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e1
  rw [show 9*(44744212+63700992*t)-1=402697907+573308928*t by omega, e1l, e1r] at e1
  have e2l := shortcutLabel_add_mul_of_eq (k:=19) (r:=3314386) (y:=41477) (c:=8)
    (β:=4718592) (γ:=59049) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e2r := shortcutLabel_add_mul_of_eq (k:=19) (r:=29829473) (y:=30236449) (c:=12)
    (β:=42467328) (γ:=43046721) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e2 := pay face prior (3314386+4718592*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e2
  rw [show 9*(3314386+4718592*t)-1=29829473+42467328*t by omega, e2l, e2r] at e2
  have z := shortcutLabel_two_pow_mul_sub_one inv 1 (41477+59049*t)
  rw [show 3^1*(41477+59049*t)-1=124430+177147*t by omega] at z
  exact z.trans ((e0.trans (e1.trans (e2.symm))).trans (shortcutLabel_two_pow_mul inv 8 (41477+59049*t)).symm)

private theorem at7 (face : Face W) (j u : ℕ) (prior : Below W P (b9 j))
    (eq : 48341+59049*j=2^7*u) (div : 64 ∣ u) :
    P (u-1) ↔ P (48341+59049*j) := by
  obtain ⟨z,hz⟩ := div
  have rep : j+256*(35291*j+28892)=256*(4896*z)+179 := by linarith only [eq,hz]
  have rem := congrArg (fun n : ℕ => n%256) rep
  rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left] at rem
  change j%256=179 at rem
  obtain ⟨t,rfl⟩ : ∃ t, j=179+256*t :=
    ⟨j/256,by rw [←rem,Nat.mod_add_div]⟩
  clear rem rep hz
  rw [show u=2*(41477+59049*t) by linarith only [eq],
      show 48341+59049*(179+256*t)=256*(41477+59049*t) by omega]
  exact arm7 inv face t prior

private theorem arm9 (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (947+2048*t))) :
    P (4*(27328+59049*t)-1) ↔ P (2048*(27328+59049*t)) := by
  have e0l := shortcutLabel_add_mul_of_eq (k:=26) (r:=279521812) (y:=245951) (c:=10)
    (β:=603979776) (γ:=531441) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0r := shortcutLabel_add_mul_of_eq (k:=26) (r:=2515696307) (y:=737855) (c:=9)
    (β:=5435817984) (γ:=1594323) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0 := pay face prior (279521812+603979776*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e0
  rw [show 9*(279521812+603979776*t)-1=2515696307+5435817984*t by omega, e0l, e0r] at e0
  have e1l := shortcutLabel_add_mul_of_eq (k:=19) (r:=19653940) (y:=27328) (c:=6)
    (β:=42467328) (γ:=59049) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1r := shortcutLabel_add_mul_of_eq (k:=19) (r:=176885459) (y:=737855) (c:=7)
    (β:=382205952) (γ:=1594323) (u:=729) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1 := pay face prior (19653940+42467328*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e1
  rw [show 9*(19653940+42467328*t)-1=176885459+382205952*t by omega, e1l, e1r] at e1
  have z := shortcutLabel_two_pow_mul_sub_one inv 2 (27328+59049*t)
  rw [show 3^2*(27328+59049*t)-1=245951+531441*t by omega] at z
  exact z.trans ((e0.trans (e1.symm)).trans (shortcutLabel_two_pow_mul inv 11 (27328+59049*t)).symm)

private theorem at9 (face : Face W) (j u : ℕ) (prior : Below W P (b9 j))
    (eq : 48341+59049*j=2^9*u) (div : 64 ∣ u) :
    P (u-1) ↔ P (48341+59049*j) := by
  obtain ⟨z,hz⟩ := div
  have rep : j+2048*(41317*j+33825)=2048*(22928*z)+947 := by linarith only [eq,hz]
  have rem := congrArg (fun n : ℕ => n%2048) rep
  rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left] at rem
  change j%2048=947 at rem
  obtain ⟨t,rfl⟩ : ∃ t, j=947+2048*t :=
    ⟨j/2048,by rw [←rem,Nat.mod_add_div]⟩
  clear rem rep hz
  rw [show u=4*(27328+59049*t) by linarith only [eq],
      show 48341+59049*(947+2048*t)=2048*(27328+59049*t) by omega]
  exact arm9 inv face t prior

private theorem rung (face : Face W) (j t : ℕ) (prior : Below W P (b9 j))
    (big : 131072*(1+3*t) ≤ 48341+59049*j) :
    P (64*(1+3*t)-1) ↔ P (256*(1+3*t)-1) := by
  have e0l := shortcutLabel_add_mul_of_eq (k:=12) (r:=36811) (y:=728) (c:=4)
    (β:=110592) (γ:=2187) (u:=27) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0r := shortcutLabel_add_mul_of_eq (k:=12) (r:=331298) (y:=58967) (c:=6)
    (β:=995328) (γ:=177147) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0 := pay face prior (36811+110592*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e0
  rw [show 9*(36811+110592*t)-1=331298+995328*t by omega, e0l, e0r] at e0
  have e1l := shortcutLabel_add_mul_of_eq (k:=17) (r:=392626) (y:=58967) (c:=9)
    (β:=1179648) (γ:=177147) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1r := shortcutLabel_add_mul_of_eq (k:=17) (r:=3533633) (y:=19655) (c:=6)
    (β:=10616832) (γ:=59049) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1 := pay face prior (392626+1179648*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e1
  rw [show 9*(392626+1179648*t)-1=3533633+10616832*t by omega, e1l, e1r] at e1
  have e2l := shortcutLabel_add_mul_of_eq (k:=15) (r:=98164) (y:=6554) (c:=7)
    (β:=294912) (γ:=19683) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e2r := shortcutLabel_add_mul_of_eq (k:=15) (r:=883475) (y:=19655) (c:=6)
    (β:=2654208) (γ:=59049) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e2 := pay face prior (98164+294912*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e2
  rw [show 9*(98164+294912*t)-1=883475+2654208*t by omega, e2l, e2r] at e2
  have e3l := shortcutLabel_add_mul_of_eq (k:=16) (r:=196372) (y:=6560) (c:=7)
    (β:=589824) (γ:=19683) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e3r := shortcutLabel_add_mul_of_eq (k:=16) (r:=1767347) (y:=6554) (c:=5)
    (β:=5308416) (γ:=19683) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e3 := pay face prior (196372+589824*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e3
  rw [show 9*(196372+589824*t)-1=1767347+5308416*t by omega, e3l, e3r] at e3
  have l := shortcutLabel_two_pow_mul_sub_one inv 6 (1+3*t)
  have r := shortcutLabel_two_pow_mul_sub_one inv 8 (1+3*t)
  rw [show 3^6*(1+3*t)-1=728+2187*t by omega] at l
  rw [show 3^8*(1+3*t)-1=6560+19683*t by omega] at r
  exact l.trans ((e0.trans (e1.trans (e2.symm.trans (e3.symm)))).trans r.symm)

/-- All odd shifts at once, in the original price order. -/
theorem odd_shift (face : Face W) (j : ℕ) (prior : Below W P (b9 j))
    (k u : ℕ) (eq : 48341+59049*j=2^(2*k+3)*u) (div : 64 ∣ u) :
    P (u-1) ↔ P (48341+59049*j) := by
  induction k generalizing u with
  | zero =>
    change 48341+59049*j=8*u at eq
    have l := lower inv face j prior (by rw [eq]; exact dvd_trans (by decide : 32 ∣ 64) (dvd_mul_of_dvd_right div 8))
    rw [show (48341+59049*j)/8=u by rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<8)]] at l
    exact l
  | succ k ih =>
    by_cases sm : k<3
    · interval_cases k
      · exact at5 inv face j u prior eq div
      · exact at7 inv face j u prior eq div
      · exact at9 inv face j u prior eq div
    have rect : 48341+59049*j=2^(2*k+3)*(4*u) := by
      rw [eq,show 2*(k+1)+3=2*k+3+2 by omega,pow_add]
      ring
    have next := ih (4*u) rect (dvd_mul_of_dvd_right div 4)
    have large : 2048  ≤  (2:ℕ)^(2*(k+1)+3) :=
      Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 11 ≤ 2*(k+1)+3 by omega)
    have big := Nat.mul_le_mul_right u large
    have md : 2^(2*(k+1)+3)%3=2 := by
      rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
      simp
    have odd := congrArg (fun n : ℕ => n%3) eq
    rw [Nat.mul_mod (2^(2*(k+1)+3)),md] at odd
    have residue : u%3=1 := by
      rw [Nat.add_mod, Nat.mul_mod 59049] at odd
      norm_num at odd
      omega
    obtain ⟨t,hu⟩ : ∃ t, u=64*(1+3*t) := by
      clear * - div residue
      obtain ⟨a,rfl⟩ := div
      rw [Nat.mul_mod] at residue
      norm_num at residue
      exact ⟨a/3, by rw [←residue, Nat.mod_add_div]⟩
    have l := rung inv face j t prior (by linarith only [eq,big,hu])
    rw [←hu, show 256*(1+3*t)=4*u by omega] at l
    exact l.trans next

theorem odd_index (face : Face W) (j : ℕ) (prior : Below W P (b9 j))
    (b q i : ℕ) (scale : 48341+59049*j=2^b*q)
    (lo : 6 ≤ i) (hi : i+3 ≤ b) (par : (b-i)%2=1) :
    P (3^i*q-1) ↔ P q := by
  let k := (b-i-3)/2
  have beq : b=2*k+3+i := by dsimp [k];omega
  have eq : 48341+59049*j=2^(2*k+3)*(2^i*q) := by
    rw [scale,beq,pow_add (2:ℕ) (2*k+3) i,Nat.mul_assoc]
  have div : 64 ∣ 2^i*q :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 lo) _
  have l := odd_shift inv face j prior k _ eq div
  rwa [shortcutLabel_two_pow_mul_sub_one inv i q,scale,shortcutLabel_two_pow_mul inv b q] at l

/-- No failure assumption is needed on this interval. -/
theorem block (face : Face W) (j : ℕ) (prior : Below W P (b9 j))
    (b q i : ℕ) (scale : 48341+59049*j=2^b*q)
    (lo : 7 ≤ i) (hi : i+3 ≤ b) :
    P (3^i*q-1) ↔ P q := by
  by_cases odd : (b-i)%2=1
  · exact odd_index inv face j prior b q i scale (by omega) hi odd
  have a := odd_index inv face j prior b q (i-1) scale (by omega) (by omega) (by omega)
  have c := odd_index inv face j prior b q (i+1) scale (by omega) (by omega) (by omega)
  have pos : 0<q := by
    by_contra! h
    rw [show q=0 by omega,Nat.mul_zero] at scale
    omega
  have z := B09Transfer.fork inv (w:=3^(i-1)*q) (by positivity)
  unfold Side at z
  have bet : 3*(3^(i-1)*q)=3^i*q := by
    rw [←Nat.mul_assoc,←pow_succ',show i-1+1=i by omega]
  rw [bet,show 9*(3^(i-1)*q)=3^(i+1)*q by rw [pow_succ', Nat.mul_assoc 3 (3^i) q];omega] at z
  exact z.elim (fun h=>h.trans a) (fun h=>h.trans c)

/-- Under a B09 failure the entire predecessor block is fixed through index b−2. -/
theorem forced (face : Face W) (j : ℕ) (prior : Below W P (b9 j))
    (bad : ¬ Q P (b9 j)) (b q i : ℕ) (scale : 48341+59049*j=2^b*q)
    (odd : q%2=1) (lo : 7 ≤ i) (hi : i+2 ≤ b) :
    P (3^i*q-1) ↔ P q := by
  by_cases h : i+3 ≤ b
  · exact block inv face j prior b q i scale lo h
  rw [show b=i-1+3 by omega] at scale
  obtain ⟨z,hz,ok,_⟩ := double_gap inv face j (i-1) q prior bad scale (by omega) odd
  rw [show i-1+1=i by omega] at hz
  rw [show 3^i*q-1=2^2*z by omega,shortcutLabel_two_pow_mul inv 2 z]
  exact ok

#print axioms forced
#print axioms block
end CollatzConjecture.B09PowerLadder
