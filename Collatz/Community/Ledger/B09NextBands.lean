import Collatz.Community.Ledger.B09UnitReturns

/-! One more odd step after the initial two halvings.
Three families of earlier comparisons, with no exactness assumption
on the length of the subsequent halving run. -/
namespace CollatzConjecture.B09NextBands
open AdjacentSmoothTransport B09BottomDescent B09DoubleGap B09Order B09Transfer
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

private theorem price {u v m b : ℕ} (hi : b ≤ m) (ok : u*3^m < v*2^m) :
    u*3^b < v*2^b := by
  have h := Nat.mul_le_mul_left (u*3^b) (Nat.pow_le_pow_left (by decide : 2≤3) (m-b))
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(m-b))
  apply lt_of_le_of_lt h
  rwa [Nat.mul_assoc, Nat.mul_assoc v, ←pow_add, ←pow_add, Nat.add_sub_of_le hi]

private theorem cost {j b q x s m K : ℕ} (scale : 48341+59049*j=2^b*q)
    (pulse : 3^(b+1)*q+1=2^s*x) (lo : 6≤b) (hi : b ≤ m)
    (ok : 301*K*3^m < 499*2^s*2^m) : K*x<b9 j := by
  have qp : 0<q := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at scale;omega
  have big : 499*(2^b*q)<100*b9 j := by unfold b9;omega
  have pr := Nat.mul_lt_mul_of_pos_right (price hi ok) qp
  have hundred : 100 ≤ 3^b*q := by
    calc
      _ ≤ 3^6 := by decide
      _ ≤ 3^b := Nat.pow_le_pow_right (by decide) lo
      _ ≤ _ := Nat.le_mul_of_pos_right _ qp
  have ep : 100*(2^s*x) ≤ 301*(3^b*q) := by
    rw [← pulse,pow_succ];ring_nf at *;omega
  apply Nat.lt_of_mul_lt_mul_right (a:=100*2^s)
  calc
    _ = K*(100*(2^s*x)) := by ring
    _ ≤ K*(301*(3^b*q)) := Nat.mul_le_mul_left _ ep
    _ = 301*K*3^b*q := by ring
    _ < 499*2^s*2^b*q := pr
    _ = 499*(2^b*q)*2^s := by ring
    _ ≤ 100*b9 j*2^s := Nat.mul_le_mul_right _ big.le
    _ = _ := by ring

private theorem trit {s b q x : ℕ} (pulse : 3^(b+1)*q+1=2^s*x)
    (e x₀ w₀ : ℕ) (ee : e≤b+1)
    (small : x₀<3^e) (seed : 2^s*x₀=3^e*w₀+1) :
    ∃ t, x=x₀+3^e*t := by
  have same : 2^s*x ≡ 2^s*x₀ [MOD 3^e] := by
    rw [←pulse,seed,show 3^(b+1)=3^e*3^(b+1-e) by rw [←pow_add,Nat.add_sub_of_le ee],
        Nat.mul_assoc]
    simp [Nat.ModEq,Nat.add_mod]
  have h := Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left e).pow_right s) same
  have rem : x%3^e=x₀ := by simpa [Nat.ModEq,Nat.mod_eq_of_lt small] using h
  exact ⟨x/3^e,by simpa [rem] using (Nat.mod_add_div x (3^e)).symm⟩

private theorem linear {s b q x k h x₀ w₀ t : ℕ}
    (pulse : 3^(b+1)*q+1=2^s*x) (lo : k≤b)
    (line : x=x₀+3^(k+1+h)*t) (seed : 2^s*x₀=3^(k+1+h)*w₀+1) :
    3^(b-k)*q=3^h*w₀+2^s*3^h*t := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<3^(k+1) by positivity)
  apply Nat.add_right_cancel (m:=1)
  calc
    _ = 3^(b+1)*q+1 := by rw [←Nat.mul_assoc,←pow_add,show k+1+(b-k)=b+1 by omega]
    _ = 2^s*x := pulse
    _ = _ := by
      rw [line,Nat.mul_add,seed,pow_add (3:ℕ) (k+1) h]
      ring

private theorem funding {P : ℕ → Prop} {j : ℕ} (paid : Paid P (b9 j)) :
    ∃ R, Face R ∧ Below R P (b9 j) := by
  let R : ℕ → ℕ := fun c =>
    if c%288=82 ∨ c%288=244 ∨ c%144=91 then c else b9 j
  have face : Face R := by intro c bot; exact ite_eq_left bot
  refine ⟨R,face,?_⟩
  intro c pos _ earlier
  rw [face (b9 j) (Or.inl (by unfold b9;omega))] at earlier
  by_cases hh : c%288=82 ∨ c%288=244 ∨ c%144=91
  · rw [face _ hh] at earlier
    exact paid _ pos (by unfold Bottom;omega) earlier
  · unfold R at earlier
    rw [ite_eq_right hh] at earlier
    omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem close {j b q x s : ℕ}
    (scale : 48341+59049*j=2^b*q) (pulse : 3^(b+1)*q+1=2^(s+3)*x)
    (ok : P x ↔ P q) : Q P (b9 j) := by
  let v := (3^b*q-1)/4
  have pos : 0<3^b*q := by
    have qp : 0<q := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at scale;omega
    positivity
  rw [pow_succ,pow_add (2:ℕ) s 3] at pulse
  have p : 3*(3^b*q)+1=8*(2^s*x) := by
    calc
      _ = 3^b*3*q+1 := by ring
      _ = _ := pulse
      _ = _ := by ring
  have eq : 3^b*q-1=2^2*v := by unfold v;omega
  have reach : P v ↔ P (2^s*x) := odd_label inv (by omega) (by omega)
  rw [nine inv j]
  unfold Near
  rw [show 1+(48339+59049*j)=2^b*q-1 by omega,
      show 2+(48339+59049*j)=2^b*q by omega,shortcutLabel_two_pow_mul_sub_one inv,
      shortcutLabel_two_pow_mul inv,eq,shortcutLabel_two_pow_mul inv 2,
      reach,shortcutLabel_two_pow_mul inv]
  exact ok

private theorem small {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^15 ∣ 3^(b+1)*q+1) (lo : 6≤b) (hi : b≤10) : Q P (b9 j) := by
  obtain ⟨x,pulse⟩ := run
  have fee := cost (K:=911) scale pulse lo hi (by decide)
  obtain ⟨t,line⟩ := trit pulse 2 8 29127 (by omega) (by decide) (by decide)
  apply close inv (s:=12) scale pulse
  have tiny := interval inv paid (n:=3+4*t) (by omega) (by omega)
  have right := B09ArbitraryClock.six_right inv paid (show 64 ∣ 48341+59049*j by
    rw [scale]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 lo) _)
  rw [scale,shortcutLabel_two_pow_mul inv] at right
  have access := shortcutLabel_add_mul_of_eq (k:=2) (r:=3) (y:=8) (c:=2)
    (β:=4) (γ:=9) (u:=1) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [line]
  exact access.symm.trans (tiny.trans right.symm)

/-- After one more odd departure, a halving threshold covering all depths 6 to 18. -/
theorem through18 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^15 ∣ 3^(b+1)*q+1) (lo : 6≤b) (hi : b≤18) : Q P (b9 j) := by
  by_cases low : b≤10
  · exact small inv paid scale ((pow_dvd_pow 2 (by decide : 15≤15)).trans run) lo low
  obtain ⟨x,pulse⟩ := run
  have fee := cost (K:=30) scale pulse lo hi (by decide)
  obtain ⟨t,line⟩ := trit pulse 9 6029 10037 (by omega) (by decide) (by decide)
  have eq := linear (k:=4) (h:=4) (w₀:=10037) pulse (by omega) line (by decide)
  obtain ⟨R,face,prior⟩ := funding paid
  have block := B09PowerLadder.block inv face j prior b q (b-4) scale (by omega) (by omega)
  apply close inv (s:=12) scale pulse
  apply Iff.trans _ block
  rw [line,show 3^(b-4)*q-1=812996+2654208*t by omega]
  have target := shortcutLabel_add_mul_of_eq (k:=15) (r:=812996) (y:=18089) (c:=6)
    (β:=2654208) (γ:=59049) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [target]
  have l0 := shortcutLabel_add_mul_of_eq (k:=11) (r:=152434) (y:=6029) (c:=4)
    (β:=497664) (γ:=19683) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r0 := shortcutLabel_add_mul_of_eq (k:=11) (r:=1371905) (y:=54260) (c:=4)
    (β:=4478976) (γ:=177147) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0 := paid (152434+497664*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(152434+497664*t)-1=1371905+4478976*t by omega, l0, r0] at e0
  have l1 := shortcutLabel_add_mul_of_eq (k:=16) (r:=180658) (y:=18089) (c:=8)
    (β:=589824) (γ:=59049) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r1 := shortcutLabel_add_mul_of_eq (k:=16) (r:=1625921) (y:=54260) (c:=7)
    (β:=5308416) (γ:=177147) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1 := paid (180658+589824*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(180658+589824*t)-1=1625921+5308416*t by omega, l1, r1] at e1
  exact (e0.trans e1.symm)

/-- After one more odd departure, a halving threshold covering all depths 6 to 31. -/
theorem through31 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^21 ∣ 3^(b+1)*q+1) (lo : 6≤b) (hi : b≤31) : Q P (b9 j) := by
  by_cases low : b≤18
  · exact through18 inv paid scale ((pow_dvd_pow 2 (by decide : 15≤21)).trans run) lo low
  obtain ⟨x,pulse⟩ := run
  have fee := cost (K:=9) scale pulse lo hi (by decide)
  obtain ⟨t,line⟩ := trit pulse 13 1570121 2065317 (by omega) (by decide) (by decide)
  have eq := linear (k:=12) (h:=0) (w₀:=2065317) pulse (by omega) line (by decide)
  obtain ⟨R,face,prior⟩ := funding paid
  have block := B09PowerLadder.block inv face j prior b q (b-12) scale (by omega) (by omega)
  apply close inv (s:=18) scale pulse
  apply Iff.trans _ block
  rw [line,show 3^(b-12)*q-1=2065316+2097152*t by omega]
  have target := shortcutLabel_add_mul_of_eq (k:=21) (r:=2065316) (y:=1570130) (c:=13)
    (β:=2097152) (γ:=1594323) (u:=1) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [target]
  have l0 := shortcutLabel_add_mul_of_eq (k:=19) (r:=13940875) (y:=1570121) (c:=10)
    (β:=14155776) (γ:=1594323) (u:=27) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r0 := shortcutLabel_add_mul_of_eq (k:=19) (r:=125467874) (y:=174458) (c:=6)
    (β:=127401984) (γ:=177147) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0 := paid (13940875+14155776*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(13940875+14155776*t)-1=125467874+127401984*t by omega, l0, r0] at e0
  have l1 := shortcutLabel_add_mul_of_eq (k:=17) (r:=1161739) (y:=1570130) (c:=11)
    (β:=1179648) (γ:=1594323) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r1 := shortcutLabel_add_mul_of_eq (k:=17) (r:=10455650) (y:=174458) (c:=7)
    (β:=10616832) (γ:=177147) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1 := paid (1161739+1179648*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(1161739+1179648*t)-1=10455650+10616832*t by omega, l1, r1] at e1
  exact (e0.trans e1.symm)

/-- After one more odd departure, a halving threshold covering all depths 6 to 54. -/
theorem through54 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^35 ∣ 3^(b+1)*q+1) (lo : 6≤b) (hi : b≤54) : Q P (b9 j) := by
  by_cases low : b≤31
  · exact through31 inv paid scale ((pow_dvd_pow 2 (by decide : 21≤35)).trans run) lo low
  obtain ⟨x,pulse⟩ := run
  have fee := cost (K:=17) scale pulse lo hi (by decide)
  obtain ⟨t,line⟩ := trit pulse 19 817565213 24169541549 (by omega) (by decide) (by decide)
  have eq := linear (k:=18) (h:=0) (w₀:=24169541549) pulse (by omega) line (by decide)
  obtain ⟨R,face,prior⟩ := funding paid
  have block := B09PowerLadder.block inv face j prior b q (b-18) scale (by omega) (by omega)
  apply close inv (s:=32) scale pulse
  apply Iff.trans _ block
  rw [line,show 3^(b-18)*q-1=24169541548+34359738368*t by omega]
  have target := shortcutLabel_add_mul_of_eq (k:=35) (r:=24169541548) (y:=272521738) (c:=18)
    (β:=34359738368) (γ:=387420489) (u:=1) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [target]
  have l0 := shortcutLabel_add_mul_of_eq (k:=4) (r:=161494363) (y:=272521739) (c:=3)
    (β:=229582512) (γ:=387420489) (u:=14348907) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r0 := shortcutLabel_add_mul_of_eq (k:=4) (r:=1453449266) (y:=817565213) (c:=2)
    (β:=2066242608) (γ:=1162261467) (u:=129140163) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0 := paid (161494363+229582512*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(161494363+229582512*t)-1=1453449266+2066242608*t by omega, l0, r0] at e0
  have l1 := shortcutLabel_add_mul_of_eq (k:=26) (r:=11471091058) (y:=3364466) (c:=9)
    (β:=16307453952) (γ:=4782969) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r1 := shortcutLabel_add_mul_of_eq (k:=26) (r:=103239819521) (y:=272521739) (c:=11)
    (β:=146767085568) (γ:=387420489) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1 := paid (11471091058+16307453952*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(11471091058+16307453952*t)-1=103239819521+146767085568*t by omega, l1, r1] at e1
  have l2 := shortcutLabel_add_mul_of_eq (k:=23) (r:=12904977547) (y:=2452695673) (c:=13)
    (β:=18345885696) (γ:=3486784401) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r2 := shortcutLabel_add_mul_of_eq (k:=23) (r:=116144797922) (y:=3364466) (c:=5)
    (β:=165112971264) (γ:=4782969) (u:=19683) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e2 := paid (12904977547+18345885696*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(12904977547+18345885696*t)-1=116144797922+165112971264*t by omega, l2, r2] at e2
  have l3 := shortcutLabel_add_mul_of_eq (k:=16) (r:=907381234) (y:=272521745) (c:=9)
    (β:=1289945088) (γ:=387420489) (u:=19683) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r3 := shortcutLabel_add_mul_of_eq (k:=16) (r:=8166431105) (y:=2452695673) (c:=9)
    (β:=11609505792) (γ:=3486784401) (u:=177147) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e3 := paid (907381234+1289945088*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(907381234+1289945088*t)-1=8166431105+11609505792*t by omega, l3, r3] at e3
  have l4 := shortcutLabel_add_mul_of_eq (k:=31) (r:=13595367124) (y:=272521745) (c:=16)
    (β:=19327352832) (γ:=387420489) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r4 := shortcutLabel_add_mul_of_eq (k:=31) (r:=122358304115) (y:=2452695640) (c:=16)
    (β:=173946175488) (γ:=3486784401) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e4 := paid (13595367124+19327352832*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(13595367124+19327352832*t)-1=122358304115+173946175488*t by omega, l4, r4] at e4
  have l5 := shortcutLabel_add_mul_of_eq (k:=21) (r:=3226244347) (y:=272521738) (c:=11)
    (β:=4586471424) (γ:=387420489) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r5 := shortcutLabel_add_mul_of_eq (k:=21) (r:=29036199122) (y:=2452695640) (c:=11)
    (β:=41278242816) (γ:=3486784401) (u:=19683) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e5 := paid (3226244347+4586471424*t) (by omega) (by unfold Bottom;omega) (by omega)
  rw [show 9*(3226244347+4586471424*t)-1=29036199122+41278242816*t by omega, l5, r5] at e5
  exact (((((e0.symm.trans e1.symm).trans e2.symm).trans e3.symm).trans e4).trans e5.symm)

#print axioms through54
end CollatzConjecture.B09NextBands
