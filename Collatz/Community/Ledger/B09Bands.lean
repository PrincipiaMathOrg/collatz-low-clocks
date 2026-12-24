import Collatz.Community.Ledger.B09UnitReturns

/-! One earlier comparison for whole initial halving thresholds.
The x variable has k powers of three removed. -/
namespace CollatzConjecture.B09Bands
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

private def norm (h a u : ℕ) : ℕ × ℕ :=
  (shortcutStep^[h] a, 3^shortcutOddCount h a * u)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem norm_label (h a u t : ℕ) :
    P (a + (2^h*u)*t) ↔ P ((norm h a u).1 + (norm h a u).2*t) :=
  shortcutLabel_add_mul_of_eq (k:=h) (u:=u) inv rfl rfl rfl rfl t

omit inv in
private theorem funding {j : ℕ} (paid : Paid P (b9 j)) :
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

private theorem band {j b q s m : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^s ∣ 3^b*q-1) (hi : b≤ m)
    (k x a d u v : ℕ) (lo : k+7≤b)
    (row : 3 ≤ k ∧ x < 2^s ∧ 3^k*x = 2^s*v+1 ∧ 0<x ∧ 0<a ∧
      ((a%144=91 ∧ (2^d*u)%144=0) ∨
        ((a%288=244 ∨ a%288=82) ∧ (2^d*u)%288=0)) ∧
      a*2^s ≤ (2^d*u)*x ∧
      (100*(2^d*u))*3^m < (499*2^s*3^k)*2^m ∧
      ((norm d a u = norm s (x-1) 1 ∧ norm d (9*a-1) (9*u) = (v,3^k)) ∨
       (norm d (9*a-1) (9*u) = norm s (x-1) 1 ∧ norm d a u = (v,3^k)))) :
    Q P (b9 j) := by
  obtain ⟨hk,hx,hv,xp,ap,gate,fee,bound,matchers⟩ := row
  let X := 3^(b-k)*q
  have eq : 3^k*X=3^b*q := by
    unfold X
    rw [←Nat.mul_assoc, ←pow_add, Nat.add_sub_of_le (by omega : k≤b)]
  have qp : 0<q := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at scale;omega
  have pp : 0<3^b*q := by positivity
  obtain ⟨y,hy⟩ := run
  have modx : 3^k*X ≡ 3^k*x [MOD 2^s] := by
    rw [eq,hv,show 3^b*q=2^s*y+1 by omega]
    simp [Nat.ModEq,Nat.add_mod]
  have h := Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 2 3).pow_left s).pow_right k) modx
  have rem : X%2^s=x := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hx] using h
  let t := X/2^s
  have line : X=x+2^s*t := by simpa [t,rem] using (Nat.mod_add_div X (2^s)).symm
  let c := a+(2^d*u)*t
  have bot : Bottom c := by
    rcases gate with ⟨g,r⟩|⟨g|g,r⟩
    · exact Or.inl (test_mod _ _ _ _ _ g r)
    · exact Or.inr (Or.inl (test_mod _ _ _ _ _ g r))
    · exact Or.inr (Or.inr (test_mod _ _ _ _ _ g r))
  have cheap : c<b9 j := by
    have pr := Nat.mul_lt_mul_of_pos_right (price hi bound) qp
    have low : c*2^s ≤ (2^d*u)*X := by
      unfold c
      rw [line,Nat.add_mul,Nat.mul_add (2^d*u), Nat.mul_right_comm (2^d*u) t, Nat.mul_assoc (2^d*u)]
      exact Nat.add_le_add_right fee _
    have big : 499*(2^b*q)<100*b9 j := by unfold b9; omega
    apply Nat.lt_of_mul_lt_mul_right (a:=100*2^s*3^k)
    calc
      _ = (c*2^s)*(100*3^k) := by ring
      _ ≤ ((2^d*u)*X)*(100*3^k) := Nat.mul_le_mul_right _ low
      _ = (100*(2^d*u))*3^b*q := by rw [Nat.mul_assoc (100*_ ) (3^b), ←eq]; ring
      _ < (499*2^s*3^k)*2^b*q := pr
      _ = (499*(2^b*q))*(2^s*3^k) := by ring
      _ ≤ (100*b9 j)*(2^s*3^k) := Nat.mul_le_mul_right _ big.le
      _ = _ := by ring
  have purchase := paid c (by unfold c;omega) bot cheap
  have xlab := norm_label inv s (x-1) 1 t
  have clab := norm_label inv d a u t
  have rlab := norm_label inv d (9*a-1) (9*u) t
  have out : P (X-1) ↔ P (v+3^k*t) := by
    rw [show X-1=x-1+(2^s*1)*t by rw [line,mul_one];omega, xlab]
    unfold c at purchase
    rw [show 9*(a+2^d*u*t)-1=9*a-1+2^d*(9*u)*t by
          rw [Nat.mul_add]; have he : 9*(2^d*u*t)=2^d*(9*u)*t := by ring
          omega,clab,rlab] at purchase
    rcases matchers with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at purchase; exact purchase
    · rw [l,r] at purchase; exact purchase.symm
  obtain ⟨R,face,prior⟩ := funding paid
  have lower := B09PowerLadder.block inv face j prior b q (b-k) scale (by omega) (by omega)
  have power : 3^b*q-1=2^s*(v+3^k*t) := by
    rw [←eq,line,Nat.mul_add,hv,Nat.mul_add (2^s),Nat.mul_left_comm (3^k) (2^s)]
    omega
  rw [nine inv j]
  unfold Near
  rw [show 1+(48339+59049*j)=2^b*q-1 by omega,
      show 2+(48339+59049*j)=2^b*q by omega,shortcutLabel_two_pow_mul_sub_one inv,
      shortcutLabel_two_pow_mul inv,power,shortcutLabel_two_pow_mul inv]
  exact out.symm.trans lower

theorem through37 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^18 ∣ 3^b*q-1) (hi : b≤37) : Q P (b9 j) := by
  by_cases low : b≤24
  · have dp : B09RunLinks.depth b ≤ 18 := by interval_cases b <;> decide +kernel
    exact B09RunLinks.close inv paid scale low ((pow_dvd_pow 2 dp).trans run)
  exact band inv paid scale run hi 10 73113 5140 11 9 16469 (by omega) (by decide +kernel)

theorem through51 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^26 ∣ 3^b*q-1) (hi : b≤51) : Q P (b9 j) := by
  by_cases low : b≤37
  · exact through37 inv paid scale ((pow_dvd_pow 2 (by decide : 18≤26)).trans run) low
  exact band inv paid scale run hi 10 13442457 3115 6 243 11828 (by omega) (by decide +kernel)

theorem through80 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^44 ∣ 3^b*q-1) (hi : b≤80) : Q P (b9 j) := by
  by_cases low : b≤51
  · exact through51 inv paid scale ((pow_dvd_pow 2 (by decide : 26≤44)).trans run) low
  exact band inv paid scale run hi 16 15737017579713 27044884 9 59049 38507267 (by omega) (by decide +kernel)

theorem through86 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^54 ∣ 3^b*q-1) (hi : b≤86) : Q P (b9 j) := by
  by_cases low : b≤80
  · exact through80 inv paid scale ((pow_dvd_pow 2 (by decide : 44≤54)).trans run) low
  exact band inv paid scale run hi 28 10085952227932625 718843889857492 28 4782969 12808323059336 (by omega) (by decide +kernel)

theorem through88 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^55 ∣ 3^b*q-1) (hi : b≤88) : Q P (b9 j) := by
  by_cases low : b≤86
  · exact through86 inv paid scale ((pow_dvd_pow 2 (by decide : 54≤55)).trans run) low
  exact band inv paid scale run hi 26 18715976013465689 62527553930674 23 14348907 1320429873010 (by omega) (by decide +kernel)

theorem through94 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^61 ∣ 3^b*q-1) (hi : b≤94) : Q P (b9 j) := by
  by_cases low : b≤88
  · exact through88 inv paid scale ((pow_dvd_pow 2 (by decide : 55≤61)).trans run) low
  exact band inv paid scale run hi 26 1099579886582384729 322506292277467 35 19683 1212131323795 (by omega) (by decide +kernel)

theorem through105 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^66 ∣ 3^b*q-1) (hi : b≤105) : Q P (b9 j) := by
  by_cases low : b≤94
  · exact through94 inv paid scale ((pow_dvd_pow 2 (by decide : 61≤66)).trans run) low
  exact band inv paid scale run hi 30 38415824682911796617 11267344314362836 40 19683 107193410429363 (by omega) (by decide +kernel)

theorem through162 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^92 ∣ 3^b*q-1) (hi : b≤162) : Q P (b9 j) := by
  by_cases low : b≤105
  · exact through105 inv paid scale ((pow_dvd_pow 2 (by decide : 66≤92)).trans run) low
  exact band inv paid scale run hi 50 3259132756378717717353703033 233071972391857260763954 18 1350851717672992089 472503670043567712851171 (by omega) (by decide +kernel)

theorem through193 {j b q : ℕ}
    (paid : Paid P (b9 j)) (scale : 48341+59049*j=2^b*q)
    (run : 2^108 ∣ 3^b*q-1) (hi : b≤193) : Q P (b9 j) := by
  by_cases low : b≤162
  · exact through162 inv paid scale ((pow_dvd_pow 2 (by decide : 92≤108)).trans run) low
  exact band inv paid scale run hi 58 73533918833803235316212012994009 166575402870093734566624660 10 717897987691852588770249 1067286345928403312980101950 (by omega) (by decide +kernel)

#print axioms through193
end CollatzConjecture.B09Bands
