import Collatz.Community.Ledger.B09Returns
import Collatz.Community.Ledger.B09DescentClock

/-! The negative five cycle provides an inverse route to a smaller argument.
The positive inputs stay positive throughout. The eighty-step bridge uses one
fixed affine identity. Reversing the three-step cycle works at every depth. -/
namespace CollatzConjecture.B09ShortFive
open AdjacentSmoothTransport B09BottomDescent B09DoubleGap B09Order
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

def Resonance (P : ℕ → Prop) (m s : ℕ) :=
  ∀ u : ℕ, 0<u → 2^s ∣ 3^m*u-1 → 5<u ∧ (P (3^m*u-1) ↔ P (u-5))

theorem bridge : Resonance P 51 80 := by
  intro u up run
  have h : 1 ≤ 3^51*u := lt_of_lt_of_le up (Nat.le_mul_of_pos_left u (by positivity))
  have cmp : 3^51*359224172430697173519571 ≡ 3^51*u [MOD 2^80] :=
    (show 3^51*359224172430697173519571 ≡ 1 [MOD 2^80] by decide +kernel).trans
      ((Nat.modEq_iff_dvd' h).mpr run)
  have rem : 359224172430697173519571 ≡ u [MOD 2^80] :=
    Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Coprime 2 3).pow_left 80).pow_right 51) cmp
  norm_num [Nat.ModEq] at rem
  obtain ⟨t,rfl⟩ : ∃ t, u=359224172430697173519571+1208925819614629174706176*t :=
    ⟨u/1208925819614629174706176, by omega⟩
  have join := shortcutLabel_add_mul_of_eq inv (k:=80)
    (r:=359224172430697173519566) (y:=639955668910625102575361) (c:=51)
    (β:=2^80) (γ:=3^51) (u:=1)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  constructor
  · omega
  · rw [show 3^51*(359224172430697173519571+1208925819614629174706176*t)-1=
        2^80*(639955668910625102575361+3^51*t) by norm_num;omega,
      shortcutLabel_two_pow_mul inv,show 359224172430697173519571+1208925819614629174706176*t-5=
        359224172430697173519566+2^80*t by norm_num;omega]
    exact join.symm

private theorem turn (v : ℕ) (pos : 0<v) :
    P (9*v-5) ↔ P (8*v-5) := by
  have h : shortcutStep (shortcutStep (shortcutStep (8*v-5)))=9*v-5 := by
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  exact ((inv _).trans ((inv _).trans ((inv _).trans (iff_of_eq (congrArg P h))))).symm

theorem loops (h u : ℕ) (pos : 0<u) :
    P (3^(2*h)*u-5) ↔ P (2^(3*h)*u-5) := by
  induction h generalizing u with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ,Nat.mul_succ,pow_add,pow_add,Nat.mul_assoc,Nat.mul_assoc]
    refine (ih (3^2*u) (by positivity)).trans ?_
    rw [Nat.mul_left_comm,Nat.mul_left_comm (2^(3*h)) (2^3)]
    exact turn inv _ (by positivity)

theorem reduce {b q h k m s : ℕ} (key : Resonance P m s) (qp : 0<q) (rise : b=m+(2*h+k))
    (run : 2^s ∣ 3^b*q-1) :
    5<3^k*(2^(3*h)*q) ∧ (P (3^b*q-1) ↔ P (3^k*(2^(3*h)*q)-5)) := by
  rw [rise,pow_add,pow_add,Nat.mul_assoc,Nat.mul_assoc] at run ⊢
  obtain ⟨big,label⟩ := key _ (by positivity) run
  constructor
  · by_cases z : h=0
    · simpa [z] using big
    · have a : 2^3 ≤ 2^(3*h) := Nat.pow_le_pow_right (by decide) (by omega)
      have c := Nat.le_mul_of_pos_right (2^(3*h)) qp
      have f := Nat.le_mul_of_pos_left (2^(3*h)*q) (by positivity : 0<3^k)
      omega
  · rw [Nat.mul_left_comm (3^k)]
    exact label.trans (loops inv h _ (by positivity))

/-- One row-224 comparison gives a direct transfer from the negative five
    cycle to an ordinary lower power. Both shortcut times equal 22. -/
theorem one (u : ℕ) (up : 0<u) (test : Q P (37748736*u-44)) :
    P (3^14*u-5) ↔ P (3^18*u-1) := by
  obtain ⟨v,rfl⟩ : ∃ v, u=1+v := ⟨u-1,by omega⟩
  have lo := shortcutLabel_add_mul_of_eq inv (k:=22)
    (r:=37748692) (y:=387420488) (c:=16) (β:=37748736) (γ:=387420489) (u:=9)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) v
  have hi := shortcutLabel_add_mul_of_eq inv (k:=22)
    (r:=339738227) (y:=4782964) (c:=10) (β:=339738624) (γ:=4782969) (u:=81)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) v
  unfold Q at test
  rw [show 37748736*(1+v)-44=37748692+37748736*v by omega,
      show 9*(37748692+37748736*v)-1=339738227+339738624*v by omega,
      lo,hi] at test
  rw [show 3^14*(1+v)-5=4782964+4782969*v by omega,
      show 3^18*(1+v)-1=387420488+387420489*v by omega]
  exact test.symm

omit inv
private theorem wallet {j : ℕ} (paid : Paid P (b9 j)) :
    ∃ R, Face R ∧ Below R P (b9 j) := by
  let R : ℕ → ℕ := fun c =>
    if c%288=82 ∨ c%288=244 ∨ c%144=91 then c else b9 j
  have face : Face R := by intro c bot; exact ite_eq_left bot
  refine ⟨R,face,?_⟩
  intro c pos _ earlier
  rw [face (b9 j) (Or.inl (by unfold b9;omega))] at earlier
  by_cases hh : c%288=82 ∨ c%288=244 ∨ c%144=91
  · rw [face c hh] at earlier
    exact paid _ pos (by unfold Bottom;omega) earlier
  · unfold R at earlier
    rw [ite_eq_right hh] at earlier
    omega

include inv

/-- Every two units of extra rise call for one more turn, at the same
    underlying comparison. The bound on b is the cost condition. -/
theorem middle {j b q m s : ℕ} (key : Resonance P m s)
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (lo : m+14 ≤ b) (hi : b+4 ≤ 3*m) (run : 2^s ∣ 3^b*q-1) : Q P (b9 j) := by
  have qp : 0<q := Nat.pos_of_ne_zero fun x => by rw [x,mul_zero] at scale;omega
  let h := (b-(m+14))/2
  let e := b-(m+14+2*h)
  let d := b-3*h
  have small : e ≤ 1 := by unfold e h;omega
  have rise : b=m+(2*h+(14+e)) := by unfold e h;omega
  have cost : 23+2*e ≤ d := by unfold e d h;omega
  have idx : b=d+3*h := by unfold d h;omega
  let z := 2^(3*h)*q
  let u := 3^e*z
  have pos : 0<u := by unfold u z;positivity
  have eq : 48341+59049*j=2^d*z := by rw [scale,idx,pow_add,Nat.mul_assoc]
  have fee : 37748736*u-44 < b9 j := by
    have coeff : 2*37748736*3^e ≤ 9*2^(23+2*e) := by interval_cases e <;> decide
    have comp : 2*37748736*u ≤ 9*(48341+59049*j) := by
      unfold u
      rw [eq,←Nat.mul_assoc 9,←Nat.mul_assoc (2*37748736)]
      exact Nat.mul_le_mul_right _ (coeff.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cost)))
    unfold b9
    omega
  have oneleg := one inv u pos
    (paid _ (by omega) (Or.inr (Or.inl (by omega))) fee)
  have left := (reduce inv key qp rise run).2
  rw [pow_add (3:ℕ) 14 e, Nat.mul_assoc] at left
  have base : P (3^b*q-1) ↔ P (3^18*u-1) := left.trans oneleg
  obtain ⟨R,face,prior⟩ := wallet paid
  have rung := B09PowerLadder.block inv face j prior b q (18+e+3*h)
    scale (by omega) (by omega)
  have right : P (3^18*u-1) ↔ P q := by
    change P (3^18*(3^e*(2^(3*h)*q))-1) ↔ P q
    rw [←Nat.mul_assoc,←pow_add,Nat.mul_left_comm,shortcutLabel_two_pow_mul_sub_one inv,
      ←Nat.mul_assoc,←pow_add,Nat.add_comm (3*h)]
    exact rung
  rw [nine inv j]
  unfold Near
  rw [show 1+(48339+59049*j)=2^b*q-1 by omega,
      show 2+(48339+59049*j)=2^b*q by omega,
      shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul inv]
  exact base.trans right

omit inv
/-! Near b=3m the exponent difference is invariant under a reversed cycle.
Each reduced comparison is therefore independent of m. -/

private def cheap (d u : ℕ) (c : Form) : Bool :=
  decide ((c.1 % 144 = 91 ∧ c.2 % 144 = 0 ∨
      (c.1 % 288 = 244 ∨ c.1 % 288 = 82) ∧ c.2 % 288 = 0) ∧
    2*c.1 ≤ 9*2^d*u ∧ 2*c.2 ≤ 9*2^d*59049)

private theorem cheap_ok {j d u t : ℕ} (paid : Paid P (b9 j))
    (eq : 48341+59049*j=2^d*(u+59049*t)) (c : Form)
    (pos : 0 < value c t) (_ : value c t%9=1) (ok : cheap d u c=true) :
    P (value c t) ↔ P (9*value c t - 1) := by
  simp only [cheap,decide_eq_true_eq] at ok
  apply paid _ pos
  · unfold Bottom value
    rcases ok.1 with ⟨h,g⟩ | ⟨h|h,g⟩
    · exact Or.inl (test_mod _ _ _ _ _ h g)
    · exact Or.inr (Or.inl (test_mod _ _ _ _ _ h g))
    · exact Or.inr (Or.inr (test_mod _ _ _ _ _ h g))
  · unfold value
    apply Nat.lt_of_mul_lt_mul_left (a:=2)
    calc
      _ = 2*c.1+2*c.2*t := by ring
      _ ≤ 9*2^d*u+9*2^d*59049*t := Nat.add_le_add ok.2.1 (Nat.mul_le_mul_right _ ok.2.2)
      _ = 9*(2^d*(u+59049*t)) := by ring
      _ < _ := by rw [←eq];unfold b9;omega

private structure Join where
  k : ℕ
  d : ℕ
  u : ℕ
  path : ℕ

private def good (i : ℕ) (a : Join) : Bool :=
  decide (a.d ≤ a.k+15 ∧ 3*a.k+153=i+2*a.d ∧
    5<3^a.k*a.u ∧ a.u<59049 ∧ 2^a.d*a.u % 59049 = 48341 ∧
    follow (cheap a.d a.u) (3^a.k*a.u-5,3^a.k*59049) (unpack 512 a.path) =
      some (a.u,59049))

private def row : ℕ → Join
  | 150 => ⟨13, 21, 48004, 0xb753b919bb0f9d9693afec9715cb7c26da29fd38f24ab318aa25fdd21a79cfcb713aedcfb09b5ac039efea93ed9f76a3edf0c76ff⟩
  | 152 => ⟨5, 8, 41477, 0x144d0a1d8b74d2389c95719a6378b7e5d84e085fe8e60b5ba95b45b7c15b6efa333dc1⟩
  | 153 => ⟨12, 18, 29738, 0x8703f33bcc0e0b8191f5d2c41cbcfbf142c222bcbd56ec918a759d7a00d4677⟩
  | 155 => ⟨14, 20, 36959, 0x11a6e7d02935f09a97d10a2d14dd3ceb169c2fbaa644dd93b8f3d95162443053c3a269a878628e36fd52e9ed2⟩
  | 159 => ⟨4, 3, 28186, 0x787727fc2⟩
  | _ => ⟨0,0,0,0⟩

private theorem rows {i : ℕ}
    (valid : i=150 ∨ i=152 ∨ i=153 ∨ i=155 ∨ i=159) :
    good i (row i) = true := by
  rcases valid with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

include inv

theorem edge {j b q m s : ℕ} (key : Resonance P m s) (mm : 15 ≤ m)
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (band : b+3 = 3*m ∨ b+1=3*m ∨ b=3*m ∨ b=3*m+2 ∨ b=3*m+6)
    (run : 2^s ∣ 3^b*q-1) : Q P (b9 j) := by
  let i := b+153-3*m
  have ok : good i (row i) = true := rows (by unfold i;omega)
  generalize row i = a at ok
  simp only [good,decide_eq_true_eq] at ok
  obtain ⟨size,diff,pos,small,ref,path⟩ := ok
  let h := m+a.k-a.d
  have rise : b=m+(2*h+a.k) := by unfold h;unfold i at diff;omega
  have idx : b=a.d+3*h := by unfold h;unfold i at diff;omega
  have qp : 0<q := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at scale;omega
  have label := (reduce inv key qp rise run).2
  let z := 2^(3*h)*q
  have eq : 48341+59049*j=2^a.d*z := by rw [scale,idx,pow_add,Nat.mul_assoc]
  have modu : 2^a.d*z ≡ 2^a.d*a.u [MOD 59049] := by
    rw [Nat.ModEq,←eq,Nat.add_mul_mod_self_left,ref]
  have rest : z ≡ a.u [MOD 59049] :=
    Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 59049 2).pow_right _) modu
  rw [Nat.ModEq,Nat.mod_eq_of_lt small] at rest
  have sum := (Nat.mod_add_div z 59049).symm
  rw [rest] at sum
  let t := z/59049
  have eq2 : 48341+59049*j=2^a.d*(a.u+59049*t) := by
    exact eq.trans (congrArg (2^a.d*·) sum)
  have join := walk_label inv (cheap_ok paid eq2) _ _ _ path
  have clean : P (3^a.k*z-5) ↔ P z := by
    rw [sum]
    dsimp only [value] at join
    rw [Nat.mul_add,←Nat.mul_assoc,show 3^a.k*a.u+3^a.k*59049*t-5=
        3^a.k*a.u-5+3^a.k*59049*t by omega]
    exact join
  rw [nine inv j]
  unfold Near
  rw [show 1+(48339+59049*j)=2^b*q-1 by omega,
      show 2+(48339+59049*j)=2^b*q by omega,
      shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul inv]
  exact label.trans (clean.trans (shortcutLabel_two_pow_mul inv _ _))

/-- The whole eighty-halving band with no interval descent premise. -/
theorem band {j b q : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q)
    (scope : b ≤ 150 ∨ b=152 ∨ b=153 ∨ b=155 ∨ b=159)
    (run : 2^80 ∣ 3^b*q-1) : Q P (b9 j) := by
  by_cases low : b ≤ 22
  · have dp : B09RunLinks.depth b ≤ 80 := by interval_cases b <;> decide +kernel
    exact B09RunLinks.close inv paid scale (by omega) ((pow_dvd_pow 2 dp).trans run)
  by_cases mid : b ≤ 64
  · obtain ⟨R,face,prior⟩ := wallet paid
    exact B09ZeroReturn.close44 inv face j prior b q scale (by omega) (by omega)
      ((pow_dvd_pow 2 (by decide : 44 ≤ 80)).trans run)
  by_cases high : b ≤ 149
  · exact middle inv (bridge inv) paid scale (by omega) (by omega) run
  · exact edge inv (bridge inv) (by decide) paid scale (by omega) run

#print axioms bridge
#print axioms loops
#print axioms one
#print axioms middle
#print axioms edge
#print axioms band
end CollatzConjecture.B09ShortFive


namespace CollatzConjecture.B09UnitReturns
open AdjacentSmoothTransport B09Transfer B09Order B09DoubleGap B09PowerLadder B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

/-- A single affine return at the offset 3^(-k)-1 expressed on naturals. -/
structure Bridge (k L a : ℕ) : Prop where
  low : a < 2^L
  odds : shortcutOddCount L a=k
  value : 2^L*shortcutStep^[L] a+1=3^k*(a+1)+2^L

theorem jump {k L a z y : ℕ} (br : Bridge k L a)
    (eq : 3^k*(z+1)=2^L*y+1) : shortcutStep^[L] z=y+1 := by
  have h₁ : 3^k*(z+1) ≡ 1 [MOD 2^L] := by
    rw [eq, Nat.add_comm]
    simp
  have h₂ : 3^k*(a+1) ≡ 1 [MOD 2^L] := by
    have t : 3^k*(a+1)+2^L ≡ 1+2^L [MOD 2^L] := by
      rw [← br.value,Nat.add_comm _ 1]
      exact Nat.ModEq.add_left 1 ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2^L) _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (2^L))).symm)
    exact Nat.ModEq.add_right_cancel' _ t
  have same := Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 2 3).pow_left L).pow_right k) (h₁.trans h₂.symm))
  have base := ((Nat.mod_modEq z (2^L)).trans same).eq_of_lt_of_lt
    (Nat.mod_lt _ (by positivity)) br.low
  let t:=z/2^L
  have e : z=a+2^L*t := by simpa only [base,t] using (Nat.mod_add_div z (2^L)).symm
  rw [e,shortcutIterate_add_two_pow_mul,br.odds]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^L)
  rw [e] at eq
  have val:=br.value
  rw [Nat.mul_add, Nat.mul_add (2^L) y, Nat.mul_one]
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_left_comm (3^k)] at eq
  rw [Nat.mul_add, Nat.mul_one] at val
  omega

variable {P : ℕ → Prop} {W : ℕ → ℕ}
  (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
theorem four (v : ℕ) (odd : v%2=1) : P (4*v+1) ↔ P v := by
  have e := inv (2*(2*v)+1)
  rw [shortcutStep_two_mul_add_one] at e
  rw [show 4*v+1=2*(2*v)+1 by omega]
  apply e.trans
  rw [show 3*(2*v)+2=2*(3*v+1) by omega,shortcutLabel_two_mul inv]
  exact (shortcutLabel_three_mul_add_one inv odd).symm

theorem close {k L a j b q v : ℕ} (br : Bridge k L a)
    (face : Face W) (prior : Below W P (b9 j))
    (scale : 48341+59049*j=2^b*q) (odd : q%2=1)
    (low : 2≤k) (high : k+7≤b)
    (run : 3^b*q=2^(L+2)*v+1) (endodd : v%2=1) : Q P (b9 j) := by
  by_contra bad
  have paid := forced inv face j prior bad b q (b-k) scale odd (by omega) (by omega)
  have e : 3^k*((3^(b-k)*q-1)+1)=2^L*(4*v)+1 := by
    have qp : 0<q := by omega
    rw [Nat.sub_add_cancel (show 1≤3^(b-k)*q by exact Nat.succ_le_of_lt (by positivity)),
        ←Nat.mul_assoc,←pow_add, Nat.add_sub_of_le (by omega : k≤b),←Nat.mul_assoc]
    rw [pow_add,show (2:ℕ)^2=4 by decide] at run
    exact run
  have pay : P (3^(b-k)*q-1) ↔ P v :=
    (invariantLabel_of_iterate_eq inv (jump br e)).trans (four inv v endodd)
  apply bad
  rw [nine inv j]
  unfold Near
  rw [show 1+(48339+59049*j)=2^b*q-1 by omega,
      show 2+(48339+59049*j)=2^b*q by omega,
      shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul inv,run,
      Nat.add_sub_cancel,shortcutLabel_two_pow_mul inv]
  exact pay.symm.trans paid
omit inv
private theorem funded {j : ℕ} (paid : Paid P (b9 j)) :
    ∃ R, Face R ∧ Below R P (b9 j) := by
  let R : ℕ → ℕ := fun c =>
    if c%288=82 ∨ c%288=244 ∨ c%144=91 then c else b9 j
  have face : Face R := by intro c bot; exact ite_eq_left bot
  refine ⟨R,face,?_⟩
  intro c pos _ earlier
  rw [face (b9 j) (Or.inl (by unfold b9;omega))] at earlier
  by_cases hh : c%288=82 ∨ c%288=244 ∨ c%144=91
  · rw [face c hh] at earlier
    exact paid _ pos (by unfold Bottom;omega) earlier
  · unfold R at earlier
    rw [ite_eq_right hh] at earlier
    omega

include inv


/-- The clock condition is automatic for L≥26 since the odd count is at most L.
For smaller L a bound using the actual k suffices. -/
theorem every {k L a j b q v : ℕ} (br : Bridge k L a)
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (low : 2≤k) (clock : 23*(k+6)+351≤39*(L+2)) (long : 15≤L+2)
    (run : 3^b*q=2^(L+2)*v+1) (endodd : v%2=1) : Q P (b9 j) := by
  have div : 2^(L+2) ∣ 3^b*q-1 := ⟨v,by rw [run,Nat.add_sub_cancel]⟩
  by_cases small : b ≤ 24
  · have dp : B09RunLinks.depth b ≤ 15 := by interval_cases b <;> decide +kernel
    exact B09RunLinks.close inv paid scale small ((pow_dvd_pow 2 (dp.trans long)).trans div)
  by_cases high : k+7 ≤ b
  · obtain ⟨R,face,prior⟩ := funded paid
    have odd : q%2=1 := by
      have h := congrArg (·%2) run
      rw [Nat.mul_mod, Nat.pow_mod 3, show 3%2=1 by decide,one_pow,show (1:ℕ)%2=1 by decide,Nat.one_mul,Nat.mod_mod] at h
      rw [pow_add,show (2:ℕ)^2=4 by decide, Nat.mul_right_comm] at h
      omega
    exact close inv br face prior scale odd low high run endodd
  apply B09ArbitraryClock.six inv (k:=L+2) paid scale (by omega)
  rw [run,Nat.add_sub_cancel,shortcutOddCount_two_pow_mul]
  omega

omit inv
theorem at7k2 : Bridge 2 5 24 := by constructor <;> decide +kernel
theorem at13k4 : Bridge 4 11 176 := by constructor <;> decide +kernel
theorem at17k6 : Bridge 6 15 23912 := by constructor <;> decide +kernel
theorem at21k8 : Bridge 8 19 395872 := by constructor <;> decide +kernel
theorem at31k10 : Bridge 10 29 281877912 := by constructor <;> decide +kernel
theorem at49k22 : Bridge 22 47 110570015482920 := by constructor <;> decide +kernel
theorem at65k24 : Bridge 24 63 2978689951600380704 := by constructor <;> decide +kernel
theorem at91k40 : Bridge 40 89 228534160613026613307218912 := by constructor <;> decide +kernel
theorem at81k44 : Bridge 44 79 425945266233069515640464 := by constructor <;> decide +kernel
theorem at85k46 : Bridge 46 83 8711295625708516809354312 := by constructor <;> decide +kernel
theorem at101k48 : Bridge 48 99 489845889421569921718657538624 := by constructor <;> decide +kernel
theorem at121k52 : Bridge 52 119 604638730941851140623317480411115248 := by constructor <;> decide +kernel
theorem at119k54 : Bridge 54 117 11797581391389743142709981422887336 := by constructor <;> decide +kernel
theorem at187k84 : Bridge 84 185 1062724697103368491545069504844802470902777958886054000 := by constructor <;> decide +kernel
theorem at169k90 : Bridge 90 167 25103636525938716771851076748643942749213746631512 := by constructor <;> decide +kernel
theorem at223k102 : Bridge 102 221 457195541310699689789957272921853035899969722352854315264875656680 := by constructor <;> decide +kernel

#print axioms jump
#print axioms close
#print axioms every
end CollatzConjecture.B09UnitReturns
