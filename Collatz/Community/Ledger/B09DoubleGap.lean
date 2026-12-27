import Collatz.Community.Ledger.B09Unified

/-!
Two consecutive opposite normalized disagreements forced by one B09 failure.
-/
namespace CollatzConjecture.B09DoubleGap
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


private theorem lower_at (face : Face W) (t : ℕ)
    (prior : Below W P (b9 (19+32*t))) :
    P (4*(36571+59049*t)-1) ↔ P (32*(36571+59049*t)) := by
  have e0l := shortcutLabel_add_mul_of_eq (k:=13) (r:=1232875) (y:=2962246) (c:=9)
    (β:=1990656) (γ:=4782969) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0r := shortcutLabel_add_mul_of_eq (k:=13) (r:=11095874) (y:=329138) (c:=5)
    (β:=17915904) (γ:=531441) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e0 := pay face prior (1232875+1990656*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e0
  rw [show 9*(1232875+1990656*t)-1=11095874+17915904*t by omega, e0l, e0r] at e0
  have e1l := shortcutLabel_add_mul_of_eq (k:=15) (r:=4931506) (y:=109714) (c:=6)
    (β:=7962624) (γ:=177147) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1r := shortcutLabel_add_mul_of_eq (k:=15) (r:=44383553) (y:=2962246) (c:=7)
    (β:=71663616) (γ:=4782969) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e1 := pay face prior (4931506+7962624*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e1
  rw [show 9*(4931506+7962624*t)-1=44383553+71663616*t by omega, e1l, e1r] at e1
  have e2l := shortcutLabel_add_mul_of_eq (k:=12) (r:=68491) (y:=109714) (c:=8)
    (β:=110592) (γ:=177147) (u:=27) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e2r := shortcutLabel_add_mul_of_eq (k:=12) (r:=616418) (y:=36571) (c:=5)
    (β:=995328) (γ:=59049) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have e2 := pay face prior (68491+110592*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at e2
  rw [show 9*(68491+110592*t)-1=616418+995328*t by omega, e2l, e2r] at e2
  have l := shortcutLabel_two_pow_mul_sub_one inv 2 (36571+59049*t)
  have r := shortcutLabel_two_pow_mul inv 5 (36571+59049*t)
  rw [show 3^2*(36571+59049*t)-1=329138+531441*t by omega] at l
  exact l.trans (e0.symm.trans (e1.symm.trans (e2.trans r.symm)))

theorem lower (face : Face W) (j : ℕ) (prior : Below W P (b9 j))
    (div : 32 ∣ (48341+59049*j)) :
    P ((48341+59049*j)/8-1) ↔ P (48341+59049*j) := by
  obtain ⟨t,rfl⟩ : ∃ t, j=19+32*t := ⟨j/32,by omega⟩
  rw [show 48341+59049*(19+32*t)=32*(36571+59049*t) by omega,
    show 32*(36571+59049*t)/8 = 4*(36571+59049*t) by omega]
  exact lower_at inv face t prior

private theorem high (face : Face W) (j : ℕ) (prior : Below W P (b9 j)) :
    P (48341+59049*j) ↔ P (3*(48341+59049*j)-1) := by
  have q := pay face prior (g0 j) (by unfold g0;omega)
    (by unfold g0;omega) (by unfold b9 g0;omega)
  rw [show 3*(48341+59049*j)-1=145022+177147*j by omega]
  exact (edge0 inv j).mp q

private theorem neighbor (a : ℕ) (r : a%4=3) :
    P (a-1) ↔ P (3*a-1) := by
  have eq : shortcutStep (shortcutStep (a-1))=shortcutStep (shortcutStep (3*a-1)) := by
    simp only [shortcutStep, Nat.even_iff]
    split_ifs <;> omega
  exact ((inv _).trans (inv _)).trans
    (Iff.trans (iff_of_eq (congrArg P eq)) ((inv _).trans (inv _)).symm)

private theorem transform (a : ℕ) :
    P (108*a+26) ↔ P (81*a+20) := by
  have eq : shortcutStep (shortcutStep (108*a+26))=81*a+20 := by
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  exact ((inv _).trans (inv _)).trans (iff_of_eq (congrArg P eq))

/-- If W=2^(k+3)·q, the middle term of the triple must be the odd one out.
    The parameter z also satisfies 4z+1=3^(k+1)·q. -/
theorem double_gap (face : Face W) (j k q : ℕ)
    (prior : Below W P (b9 j)) (bad : ¬ Q P (b9 j))
    (scale : 48341+59049*j=2^(k+3)*q) (large : 2≤k) (odd : q%2=1) :
    ∃ z, 4*z+1=3^(k+1)*q ∧ (P z ↔ P q) ∧ (P z ↔ P (81*z+20)) ∧
      ¬(P z ↔ P (9*z+2)) ∧ ¬(P (9*z+2) ↔ P (81*z+20)) := by
  have div : 32 ∣ (48341+59049*j) := by
    rw [scale]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 5≤k+3 by omega)) q
  have lo := lower inv face j prior div
  have hi := high inv face j prior
  have mid : ¬ (P (48341+59049*j-1) ↔ P (48341+59049*j)) := by
    simpa only [normalized inv, show 48341+59049*j-1=48340+59049*j by omega] using bad
  have e : 48341+59049*j=8*(2^k*q) := by rw [scale,pow_add]; ring
  rw [e, Nat.mul_div_cancel_left _ (by decide : 0<8),
    shortcutLabel_two_pow_mul_sub_one inv k q] at lo
  rw [←e] at lo
  rw [scale, shortcutLabel_two_pow_mul_sub_one inv (k+3) q,
    pow_add, show 3^k*3^3*q=27*(3^k*q) by ring, ←scale] at mid
  rw [show 3*(48341+59049*j)=2^(k+3)*(3*q) by rw [scale];ring,
    shortcutLabel_two_pow_mul_sub_one inv (k+3) (3*q),
    pow_add, show 3^k*3^3*(3*q)=81*(3^k*q) by ring] at hi
  have po : 3^k%2=1 := by rw [Nat.pow_mod]; simp
  have odd' : (3^k*q)%2=1 := by rw [Nat.mul_mod,po,odd]
  have r : (3^k*q)%4=3 := by
    by_contra h
    exact mid ((neighbor inv (27*(3^k*q)) (by omega)).trans
      ((iff_of_eq (congrArg P (show 3*(27*(3^k*q))-1=81*(3^k*q)-1 by omega))).trans hi.symm))
  let z := (3*(3^k*q)-1)/4
  have zval : 4*z+1=3*(3^k*q) := by unfold z; omega
  have first := neighbor inv (3^k*q) r
  rw [show 3*(3^k*q)-1=2^2*z by omega,shortcutLabel_two_pow_mul inv 2] at first
  have start := first.symm.trans lo
  have stop : P z ↔ P (81*z+20) := by
    rw [show 81*(3^k*q)-1=108*z+26 by omega,transform inv] at hi
    exact start.trans hi
  rw [show 27*(3^k*q)-1=2^2*(9*z+2) by omega,shortcutLabel_two_pow_mul inv 2] at mid
  refine ⟨z,by rw [pow_succ];exact zval.trans (by ring),?_,stop,?_,?_⟩
  · rw [scale,shortcutLabel_two_pow_mul inv (k+3)] at start
    exact start
  · exact fun h => mid (h.symm.trans start)
  · exact fun h => mid (h.trans (stop.symm.trans start))

private theorem match46 (z : ℕ) (test : z%64=46) : P z ↔ P (9*z+2) := by
  obtain ⟨t,rfl⟩ : ∃ t,z=46+64*t := ⟨z/64,by omega⟩
  have l := shortcutLabel_add_mul_of_eq (k:=6) (r:=46) (y:=20) (c:=3)
    (β:=64) (γ:=27) (u:=1) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r := shortcutLabel_add_mul_of_eq (k:=6) (r:=416) (y:=20) (c:=1)
    (β:=576) (γ:=27) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  convert l.trans r.symm using 2 ; omega

private theorem match12 (z : ℕ) (test : z%64=12) : P (9*z+2) ↔ P (81*z+20) := by
  obtain ⟨t,rfl⟩ : ∃ t,z=12+64*t := ⟨z/64,by omega⟩
  have l := shortcutLabel_add_mul_of_eq (k:=6) (r:=110) (y:=47) (c:=3)
    (β:=576) (γ:=243) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r := shortcutLabel_add_mul_of_eq (k:=6) (r:=992) (y:=47) (c:=1)
    (β:=5184) (γ:=243) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  convert l.trans r.symm using 2 <;> omega

private theorem match30 (z : ℕ) (test : z%128=30) : P z ↔ P (9*z+2) := by
  obtain ⟨t,rfl⟩ : ∃ t,z=30+128*t := ⟨z/128,by omega⟩
  have l := shortcutLabel_add_mul_of_eq (k:=7) (r:=30) (y:=20) (c:=4)
    (β:=128) (γ:=81) (u:=1) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r := shortcutLabel_add_mul_of_eq (k:=7) (r:=272) (y:=20) (c:=2)
    (β:=1152) (γ:=81) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  convert l.trans r.symm using 2 ; omega

private theorem match59 (z : ℕ) (test : z%128=59) : P z ↔ P (9*z+2) := by
  obtain ⟨t,rfl⟩ : ∃ t,z=59+128*t := ⟨z/128,by omega⟩
  have l := shortcutLabel_add_mul_of_eq (k:=7) (r:=59) (y:=38) (c:=4)
    (β:=128) (γ:=81) (u:=1) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r := shortcutLabel_add_mul_of_eq (k:=7) (r:=533) (y:=38) (c:=2)
    (β:=1152) (γ:=81) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  convert l.trans r.symm using 2 ; omega

/-- Four closed tests at every depth k.  The first three use the new left arm. -/
theorem close (face : Face W) (j k q : ℕ)
    (prior : Below W P (b9 j)) (scale : 48341+59049*j=2^(k+3)*q)
    (large : 2≤k) (odd : q%2=1)
    (h : (3^(k+1)*q)%256=185 ∨ (3^(k+1)*q)%512=121 ∨
      (3^(k+1)*q)%512=237 ∨ (3^(k+1)*q)%256=49) : Q P (b9 j) := by
  by_contra bad
  obtain ⟨z,val,_,_,l,r⟩ := double_gap inv face j k q prior bad scale large odd
  rcases h with a|a|a|a
  · exact l (match46 inv z (by omega))
  · exact l (match30 inv z (by omega))
  · exact l (match59 inv z (by omega))
  · exact r (match12 inv z (by omega))

#print axioms lower
#print axioms double_gap
#print axioms close
end CollatzConjecture.B09DoubleGap
