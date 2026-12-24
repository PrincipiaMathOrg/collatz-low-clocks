import Collatz.Community.Ledger.B09Returns
import Collatz.Community.Ledger.B09DescentCore

/-! Odd residuals. A single shortcut identity at the normalized intercept
    yields a direct merger. The second source of intercepts is the negative
    seventeen cycle. All actual shortcut arguments are positive integers. -/
namespace CollatzConjecture.B09OddPhases
open AdjacentSmoothTransport B09BottomDescent B09DoubleGap B09Order
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

structure Hit (m s e a : ℕ) : Prop where
  low : a < 2^s
  loc : 3^m*(a+e) ≡ 1 [MOD 2^s]
  odds : shortcutOddCount s a=m+1
  gain : 2^s*shortcutStep^[s] a+3=3^(m+1)*(a+e)+2^s

theorem merge {m s e a z v : ℕ} (key : Hit m s e a)
    (eq : 3^m*(z+e)=2^s*v+1) : shortcutStep^[s] z=3*v+1 := by
  have cmp : 3^m*(z+e) ≡ 1 [MOD 2^s] := by rw [eq,Nat.add_comm];simp
  have same := Nat.ModEq.add_right_cancel' e (Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 2 3).pow_left s).pow_right m) (cmp.trans key.loc.symm))
  have base := ((Nat.mod_modEq z (2^s)).trans same).eq_of_lt_of_lt
    (Nat.mod_lt _ (by positivity)) key.low
  let t := z/2^s
  have dec : z=a+2^s*t := by simpa only [base,t] using (Nat.mod_add_div z (2^s)).symm
  rw [dec,shortcutIterate_add_two_pow_mul,key.odds]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^s)
  have rise : 3^(m+1)*(z+e)=2^s*(3*v)+3 := by
    rw [pow_succ',Nat.mul_assoc,eq]
    ring
  rw [dec,Nat.add_right_comm,Nat.mul_add,Nat.mul_left_comm (3^(m+1)) (2^s)] at rise
  have gain:=key.gain
  rw [Nat.mul_add,Nat.mul_add (2^s) (3*v),Nat.mul_one]
  omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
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

private theorem finish {j b q v s : ℕ}
    (eq : 48341+59049*j=2^b*q) (run : 3^b*q=2^s*v+1)
    (ok : P q ↔ P v) : Q P (b9 j) := by
  rw [nine inv j]
  unfold Near
  rw [show 1+(48339+59049*j)=2^b*q-1 by omega,
      show 2+(48339+59049*j)=2^b*q by omega,
      shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul inv,run,
      Nat.add_sub_cancel,shortcutLabel_two_pow_mul inv]
  exact ok.symm

theorem plain {m s a j b q v : ℕ} (key : Hit m s 1 a)
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (lo : 2 ≤ m) (hi : m+7 ≤ b) (sp : 0<s)
    (run : 3^b*q=2^s*v+1) (odd : v%2=1) : Q P (b9 j) := by
  obtain ⟨R,face,prior⟩ := wallet paid
  have qp : 0<q := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at scale;omega
  have qodd : q%2=1 := by
    by_contra even
    have eq : 2 ∣ q := by omega
    have l := dvd_mul_of_dvd_right eq (3^b)
    have r := dvd_mul_of_dvd_left (dvd_pow_self (2:ℕ) (Nat.ne_of_gt sp)) v
    omega
  by_contra bad
  have label := B09PowerLadder.forced inv face j prior bad b q (b-m) scale qodd
    (by omega) (by omega)
  have eq : 3^m*((3^(b-m)*q-1)+1)=2^s*v+1 := by
    rw [Nat.sub_add_cancel (show 1≤3^(b-m)*q by exact Nat.succ_le_of_lt (by positivity)),
      ←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (by omega : m≤b)]
    exact run
  exact bad (finish inv scale run (label.symm.trans
    ((invariantLabel_of_iterate_eq inv (merge key eq)).trans
      (shortcutLabel_three_mul_add_one inv odd).symm)))

theorem one (u : ℕ) (up : 0<u) (test : Q P (2359296*u-53)) :
    P (3^13*u-34) ↔ P (3^12*u-1) := by
  obtain ⟨v,rfl⟩ : ∃ v, u=1+v := ⟨u-1,by omega⟩
  have lo := shortcutLabel_add_mul_of_eq inv (k:=18)
    (r:=2359243) (y:=531440) (c:=10) (β:=2359296) (γ:=531441) (u:=9)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) v
  have hi := shortcutLabel_add_mul_of_eq inv (k:=18)
    (r:=21233186) (y:=1594289) (c:=9) (β:=21233664) (γ:=1594323) (u:=81)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) v
  unfold Q at test
  rw [show 2359296*(1+v)-53=2359243+2359296*v by omega,
      show 9*(2359243+2359296*v)-1=21233186+21233664*v by omega,
      lo,hi] at test
  rw [show 3^13*(1+v)-34=1594289+1594323*v by omega,
      show 3^12*(1+v)-1=531440+531441*v by omega]
  exact test.symm

private theorem turn (u : ℕ) (up : 0<u) :
    P (3^7*u-34) ↔ P (2^11*u-34) := by
  obtain ⟨v,rfl⟩ : ∃ v, u=1+v := ⟨u-1,by omega⟩
  rw [show 3^7*(1+v)-34=2153+2187*v by omega,
      show 2^11*(1+v)-34=2014+2048*v by omega]
  exact (shortcutLabel_add_mul_of_eq inv (k:=11) (r:=2014) (y:=2153) (c:=7)
    (β:=2048) (γ:=2187) (u:=1)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) v).symm

theorem loops (h u : ℕ) (pos : 0<u) :
    P (3^(7*h)*u-34) ↔ P (2^(11*h)*u-34) := by
  induction h generalizing u with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ,Nat.mul_succ,pow_add,pow_add,Nat.mul_assoc,Nat.mul_assoc]
    refine (ih (3^7*u) (by positivity)).trans ?_
    rw [Nat.mul_left_comm,Nat.mul_left_comm (2^(11*h)) (2^11)]
    exact turn inv _ (by positivity)

theorem cycle {m s a H j b q v : ℕ} (key : Hit m s 34 a) (cap : 4*H+6 ≤ m)
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (lo : m+13 ≤ b) (hi : b ≤ m+13+7*H)
    (run : 3^b*q=2^s*v+1) (odd : v%2=1) : Q P (b9 j) := by
  let h := (b-(m+13))/7
  let l := b-(m+13+7*h)
  have rise : b=m+(7*h+(13+l)) := by unfold l h;omega
  have small : l ≤ 6 := by unfold l h;omega
  have bound : 19+11*h ≤ b := by unfold h;omega
  have power : 3^l ≤ 2^(b-(19+11*h)) := by
    by_cases z : l=0
    · rw [z,pow_zero];exact Nat.succ_le_of_lt (by positivity)
    have cmp : 3^l ≤ 2^(4+l) := by interval_cases l <;> decide
    exact cmp.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have qp : 0<q := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at scale;omega
  let u := 3^l*(2^(11*h)*q)
  have pos : 0<u := by unfold u;positivity
  have fee : 2359296*u-53 < b9 j := by
    have comp : 2*2359296*u ≤ 9*(48341+59049*j) := by
      unfold u
      rw [scale]
      calc
        _ = 9*(2^(19+11*h)*3^l*q) := by rw [pow_add];ring
        _ ≤ 9*(2^(19+11*h)*2^(b-(19+11*h))*q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ power))
        _ = _ := by rw [←pow_add,Nat.add_sub_of_le bound]
    unfold b9
    omega
  have join := one inv u pos (paid _ (by omega) (Or.inl (by omega)) fee)
  obtain ⟨R,face,prior⟩ := wallet paid
  have rung := B09PowerLadder.block inv face j prior b q (12+l+11*h)
    scale (by omega) (by omega)
  have acc : P (3^12*u-1) ↔ P q := by
    unfold u
    rw [←Nat.mul_assoc,←pow_add,Nat.mul_left_comm,shortcutLabel_two_pow_mul_sub_one inv,
      ←Nat.mul_assoc,←pow_add,Nat.add_comm (11*h)]
    exact rung
  let w := 3^(7*h)*(3^(13+l)*q)
  have big : 34 ≤ w := by
    unfold w
    have p : 3^13 ≤ 3^(13+l) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (show 34 ≤ 3^13 by decide).trans (p.trans
      ((Nat.le_mul_of_pos_right _ qp).trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have eq : 3^m*((w-34)+34)=2^s*v+1 := by
    rw [Nat.sub_add_cancel big]
    unfold w
    rw [←Nat.mul_assoc (3^(7*h)),←Nat.mul_assoc,←pow_add (3:ℕ) (7*h),
        ←pow_add,←rise]
    exact run
  have left : P (w-34) ↔ P (3^13*u-34) := by
    unfold w u
    refine (loops inv h (3^(13+l)*q) (by positivity)).trans ?_
    rw [Nat.mul_left_comm (3^l),Nat.mul_left_comm (3^13),←Nat.mul_assoc (3^13),←pow_add]
  have right := (invariantLabel_of_iterate_eq inv (merge key eq)).trans
    (shortcutLabel_three_mul_add_one inv odd).symm
  exact finish inv scale run ((left.trans (join.trans acc)).symm.trans right)

omit inv
theorem hit28 : Hit 12 28 1 180450576 := by constructor <;> decide +kernel
theorem hit70 : Hit 36 70 1 62098535381918700080 := by constructor <;> decide +kernel
theorem hit75 : Hit 42 75 34 17835277938952308097783 := by constructor <;> decide +kernel
theorem hit97 : Hit 54 97 34 32624040697689005725954154887 := by constructor <;> decide +kernel
theorem hit135 : Hit 82 135 34 10238717772239669506307413208393042713559 := by constructor <;> decide +kernel
theorem hit134 : Hit 76 134 34 15924808797217981811760821451985525860335 := by constructor <;> decide +kernel
theorem hit67 : Hit 33 67 34 53346976825364359945 := by constructor <;> decide +kernel

#print axioms plain
#print axioms one
#print axioms loops
#print axioms cycle
#print axioms hit135
end CollatzConjecture.B09OddPhases
