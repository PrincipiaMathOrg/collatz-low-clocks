import Collatz.Community.Ledger.B09QuarterRay

/-! C8's odd-output reductions at lengths 9 and 11 (n-50ea5e8bb3).
At both lengths Q at 4z suffices, with 24z below the parent address.
The extra address (W-16)/4 pays 3z-1, yielding another exit at 11
without a bound on the 2-adic valuation of z. The affine lifting and
index lemmas are adapted from C8's B09FiveEven. -/
namespace CollatzConjecture.B09FiveOddArms
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


private theorem transport (t a k m x y u v : ℕ)
    (data : norm k a m = (x,y) ∧ norm k (9*a-1) (9*m) = (u,v))
    (pos : 0<a) :
    Q P (a+2^k*m*t) ↔ (P (x+y*t) ↔ P (u+v*t)) := by
  unfold Q
  rw [show 9*(a+2^k*m*t)-1=9*a-1+2^k*(9*m)*t by
        rw [Nat.mul_add,show 9*(2^k*m*t)=2^k*(9*m)*t by ring]; omega,
      nf inv k a m x y t data.1,nf inv k (9*a-1) (9*m) u v t data.2]

private theorem link {B : ℕ} (paid : Paid P B) (t a k m x y u v : ℕ)
    (data : norm k a m = (x,y) ∧ norm k (9*a-1) (9*m) = (u,v))
    (pos : 0<a) (bot : Bottom (a+2^k*m*t)) (lt : a+2^k*m*t<B) :
    P (x+y*t) ↔ P (u+v*t) :=
  (transport inv t a k m x y u v data pos).mp (paid _ (by omega) bot lt)

omit inv in
private theorem index {A B C D j d : ℕ} (J : ℕ) (eq : A*d+D=B*j+C)
    (cop : Nat.Coprime A B) (res : B*J+C ≡ D [MOD A]) (lt : J<A) :
    ∃ n, j=J+A*n := by
  have h : B*j+C ≡ D [MOD A] := by
    rw [←eq,Nat.add_comm (A*d)]
    exact Nat.add_mul_mod_self_left D A d
  have e : B*j ≡ B*J [MOD A] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl C)
    (h.trans res.symm)
  have he : j ≡ J [MOD A] := Nat.ModEq.cancel_left_of_coprime cop e
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt lt] at he
  exact ⟨j/A,by rw [←he]; exact (Nat.mod_add_div j A).symm⟩

omit inv in
private theorem digits {w t c : ℕ} (out : 8*w+5=c*t) (odd : w%2=1)
    (res : c%16=9) : ∃ d, t=16*d+5 := by
  have e := congrArg (fun x : ℕ => x%16) out
  change (8*w+5)%16=(c*t)%16 at e
  rw [Nat.mul_mod c,res] at e
  exact ⟨t/16,by clear * - odd e;omega⟩


/-- All three equalities refer to the same output z. -/
def Arms (P : ℕ → Prop) (H z : ℕ) :=
  0<z ∧ z%9=7 ∧ 24*z<H ∧ (P z ↔ P 1) ∧
    (P (3*z-1) ↔ P 1) ∧ (P (9*z+2) ↔ P (81*z-1))

theorem nineArms {j q g t z : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=32*q) (run : 729*q+1=8*g)
    (entry : 9*g+25=256*(8^9*t)) (out : 8*(18*z+5)+5=81*(9^9*t)) :
    Arms P (b9 j) z := by
  rw [←Nat.mul_assoc] at out
  obtain ⟨d,hd⟩ := digits out (by clear * - z;omega) (by decide)
  norm_num at entry out
  have eq : 140737488355328*d+43980465111040=387420489*j+317171989 := by
    linarith only [hd,scale,run,entry]
  obtain ⟨n,rfl⟩ := index 17367201127059 eq
    (((show Nat.Coprime 2 3 by decide).pow_left 47).pow_right 18 :
      Nat.Coprime 140737488355328 387420489) (by decide +kernel) (by decide)
  have ez : z=166696974259118350+1350851717672992089*n := by
    linarith only [scale,run,entry,out]
  clear * - paid inv n ez
  unfold b9 at paid ⊢
  have d := link inv paid n 3076547578055265691 47 177147
    1500272768332065152 12157665459056928801 13502454914988586349 109418989131512359209
    (by decide +kernel) (by decide) (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide)))
    (by clear * - n;omega)
  have p := link inv paid n 3076547578055265682 47 177147
    143424676 1162261467 166696974259118350 1350851717672992089
    (by decide +kernel) (by decide) (Or.inr (Or.inr (test_mod _ _ _ _ _ (by decide) (by decide))))
    (by clear * - n;omega)
  have c := paid (256378964837938804+2^45*59049*n) (by positivity)
    (Or.inr (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide)))) (by clear * - n;omega)
  rw [show 9*(256378964837938804+2^45*59049*n)-1=2307410683541449235+2^45*531441*n by
        clear * - n;omega,
      show 256378964837938804+2^45*59049*n=256378964837938804+2^40*1889568*n by ring,
      nf inv 40 256378964837938804 1889568 2439096102556831 19765548681086304 n (by decide +kernel),
      nf inv 45 2307410683541449235 531441 500090922777355049 4052555153018976267 n (by decide +kernel)] at c
  refine ⟨by clear * - ez;omega,by clear * - ez;omega,by clear * - ez;omega,?_,?_,?_⟩
  · rw [ez]
    exact p.symm.trans (interval inv paid (by positivity) (by clear * - n;omega))
  · rw [show 3*z-1=500090922777355049+4052555153018976267*n by clear * - ez;omega]
    exact c.symm.trans (interval inv paid (by positivity) (by clear * - n;omega))
  · rw [show 9*z+2=1500272768332065152+12157665459056928801*n by clear * - ez;omega,
        show 81*z-1=13502454914988586349+109418989131512359209*n by clear * - ez;omega]
    exact d

theorem elevenArms {j q g t z : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=32*q) (run : 729*q+1=8*g)
    (entry : 9*g+25=256*(8^11*t)) (out : 8*(18*z+5)+5=81*(9^11*t)) :
    Arms P (b9 j) z ∧ (P (9*z+2) ↔ P (9*z-1)) := by
  rw [←Nat.mul_assoc] at out
  obtain ⟨d,hd⟩ := digits out (by clear * - z;omega) (by decide)
  norm_num at entry out
  have eq : 9007199254740992*d+2814749767106560=387420489*j+317171989 := by
    linarith only [hd,scale,run,entry]
  obtain ⟨n,rfl⟩ := index 1873342828812947 eq
    (((show Nat.Coprime 2 3 by decide).pow_left 53).pow_right 18 :
      Nat.Coprime 9007199254740992 387420489) (by decide +kernel) (by decide)
  have ez : z=22757271470106372241+109418989131512359209*n := by
    linarith only [scale,run,entry,out]
  clear * - paid inv n ez
  unfold b9 at paid ⊢
  have d := link inv paid n 331857062095727267227 53 177147
    204815443230957350171 984770902183611232881 204815443230957350168 984770902183611232881
    (by decide +kernel) (by decide) (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide)))
    (by clear * - n;omega)
  have f := link inv paid n 265785422901619458043 40 1162261467
    204815443230957350171 984770902183611232881 1843338989078616151520 8862938119652501095929
    (by decide +kernel) (by decide) (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide)))
    (by clear * - n;omega)
  have p := link inv paid n 331857062095727267218 53 177147
    241730434 1162261467 22757271470106372241 109418989131512359209
    (by decide +kernel) (by decide) (Or.inr (Or.inr (test_mod _ _ _ _ _ (by decide) (by decide))))
    (by clear * - n;omega)
  have c := link inv paid n 27654755174643938932 51 59049
    93651322922248447 450283905890997363 68271814410319116722 328256967394537077627
    (by decide +kernel) (by decide) (Or.inr (Or.inl (test_mod _ _ _ _ _ (by decide) (by decide))))
    (by clear * - n;omega)
  refine ⟨⟨by clear * - ez;omega,by clear * - ez;omega,by clear * - ez;omega,?_,?_,?_⟩,?_⟩
  · rw [ez]
    exact p.symm.trans (interval inv paid (by positivity) (by clear * - n;omega))
  · rw [show 3*z-1=68271814410319116722+328256967394537077627*n by clear * - ez;omega]
    exact c.symm.trans (interval inv paid (by positivity) (by clear * - n;omega))
  · rw [show 9*z+2=204815443230957350171+984770902183611232881*n by clear * - ez;omega,
        show 81*z-1=1843338989078616151520+8862938119652501095929*n by clear * - ez;omega]
    exact f
  · rw [show 9*z+2=204815443230957350171+984770902183611232881*n by clear * - ez;omega,
        show 9*z-1=204815443230957350168+984770902183611232881*n by clear * - ez;omega]
    exact d

/-- Under the two known arm labels, agreement at 4z is equivalent
to the remaining neighbor comparison. -/
theorem parent {H z : ℕ} (a : Arms P H z) :
    6*(4*z)<H ∧ (4*z)%9=1 ∧ (Q P (4*z) ↔ (P (9*z+2) ↔ P 1)) := by
  obtain ⟨p,r,lt,base,_,eq⟩ := a
  refine ⟨by omega,by omega,?_⟩
  have s := odd_label inv (x:=9*(4*z)-1) (y:=54*z-1) (by omega) (by omega)
  have f := odd_label inv (x:=54*z-1) (y:=81*z-1) (by omega) (by omega)
  unfold Q
  rw [s,f,show 4*z=2*(2*z) by omega,double_label inv,double_label inv,base,eq]
  exact iff_comm

theorem reduce {j q g h t z : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=32*q) (run : 729*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*(18*z+5)+5=81*(9^h*t))
    (len : h=9 ∨ h=11) :
    0<4*z ∧ 6*(4*z)<b9 j ∧ (4*z)%9=1 ∧ (Q P (4*z) → Q P (b9 j)) := by
  have a : Arms P (b9 j) z := by
    rcases len with rfl | rfl
    · exact nineArms inv paid scale run entry out
    · exact (elevenArms inv paid scale run entry out).1
  obtain ⟨lt,r,e⟩ := parent inv a
  refine ⟨Nat.mul_pos (by decide) a.1,lt,r,fun small => ?_⟩
  apply B09QuarterRay.close inv paid (b:=5) scale run entry out
    (by decide) (by decide) (by clear * - len;omega)
  rw [show 18*z+5-1=2*(9*z+2) by clear * - z;omega,double_label inv]
  exact e.mp small

theorem five {j q g h t z : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=32*q) (run : 729*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*(18*z+5)+5=81*(9^h*t))
    (len : h=9 ∨ h=11) (res : z%8=5) : Q P (b9 j) := by
  obtain ⟨p,lt,r,f⟩ := reduce inv paid scale run entry out len
  exact f (paid _ p (by unfold Bottom;right;left;clear * - res r;omega) (by clear * - lt;omega))

/-- The number of factors of 2 is unrestricted. -/
theorem peel {z k u : ℕ} (ez : z=2^k*u) (res : (3^k*u)%4=1) :
    P (9*z-1) ↔ P (3*z-1) := by
  have t : P (3*(3*(3^k*u))-1) ↔ P (3*(3^k*u)-1) := by
    have eq : shortcutStep (shortcutStep (3*(3*(3^k*u))-1)) =
        shortcutStep (shortcutStep (3*(3^k*u)-1)) := by
      clear * - res
      simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
    exact ((inv _).trans (inv _)).trans
      ((iff_of_eq (congrArg P eq)).trans ((inv _).trans (inv _)).symm)
  rw [ez,show 9*(2^k*u)=2^k*(9*u) by ring,show 3*(2^k*u)=2^k*(3*u) by ring,
      shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul_sub_one inv,
      show 3^k*(9*u)=3*(3*(3^k*u)) by ring,show 3^k*(3*u)=3*(3^k*u) by ring]
  exact t

theorem eleven {j q g t z k u : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=32*q) (run : 729*q+1=8*g)
    (entry : 9*g+25=256*(8^11*t)) (out : 8*(18*z+5)+5=81*(9^11*t))
    (ez : z=2^k*u) (res : (3^k*u)%4=1) : Q P (b9 j) := by
  obtain ⟨a,eq⟩ := elevenArms inv paid scale run entry out
  apply B09QuarterRay.close inv paid (b:=5) scale run entry out
    (by decide) (by decide) (by decide)
  rw [show 18*z+5-1=2*(9*z+2) by clear * - z;omega,double_label inv,eq,peel inv ez res]
  exact a.2.2.2.2.1

#print axioms nineArms
#print axioms elevenArms
#print axioms parent
#print axioms reduce
#print axioms five
#print axioms peel
#print axioms eleven
end CollatzConjecture.B09FiveOddArms
