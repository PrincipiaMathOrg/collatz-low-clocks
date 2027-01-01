import Collatz.Ledger.MixedResiduesMore

/-! Eight exact comparisons at the original Height 1 interface.
Each theorem takes only the tariff bounds and Below in addition to invariance.
The external catalogue checks the price hypotheses. -/
namespace CollatzConjecture.Axis36EightGates
open Function
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def Q (P : ℕ → Prop) (x : ℕ) : Prop := P x ↔ P (9*x-1)
variable {P : ℕ → Prop}

private theorem lift (a m b n h k : ℕ) (diva : 2^h ∣ m) (divb : 2^k ∣ n)
    (eq : shortcutStep^[h] a = shortcutStep^[k] b)
    (rate : shortcutSlope h a * (m / 2^h) = shortcutSlope k b * (n / 2^k))
    (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ) :
    P (a+m*u) ↔ P (b+n*u) := by
  have follow (t x : ℕ) : P x ↔ P (shortcutStep^[t] x) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  have E : shortcutStep^[h] (a+m*u) = shortcutStep^[k] (b+n*u) := by
    rw [show m*u = 2^h*(m/2^h*u) by rw [← Nat.mul_assoc,Nat.mul_div_cancel' diva],
        show n*u = 2^k*(n/2^k*u) by rw [← Nat.mul_assoc,Nat.mul_div_cancel' divb],
        shortcutIterate_add_pow,shortcutIterate_add_pow,eq]
    simp only [← Nat.mul_assoc,rate]
  exact (follow h _).trans (E ▸ (follow k _).symm)

private theorem funded (W : ℕ → ℕ) (K b c : ℕ) (positive : 0 < K)
    (buyer : K*2^30*b ≤ W b) (cap : W c ≤ K*c)
    (below : ∀ a, 0 < a → a%9=1 → W a < W b → Q P a)
    (p : 0<c) (r : c%9=1) (size : c < 2^30*b) : Q P c := by
  apply below c p r
  apply lt_of_lt_of_le _ buyer
  rw [Nat.mul_assoc]
  exact lt_of_le_of_lt cap (Nat.mul_lt_mul_of_pos_left size positive)

theorem b2187_747_19 (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (W : ℕ → ℕ) (K : ℕ) (positive : 0<K)
    (buyer : K*2^30*(6528029324050+84537841287168*u) ≤ W (6528029324050+84537841287168*u))
    (cap : W (6410076006897517618+83010348331692982272*u) ≤ K*(6410076006897517618+83010348331692982272*u))
    (below : ∀ c, 0<c → c%9=1 → W c < W (6528029324050+84537841287168*u) → Q P c) :
    Q P (6528029324050+84537841287168*u) := by
  have helper := funded W K _ _ positive buyer cap below
    (by omega) (by omega) (by norm_num; omega)
  unfold Q at helper ⊢
  rw [show 9*(6528029324050+84537841287168*u)-1=58752263916449+760840571584512*u by omega]
  rw [show 9*(6410076006897517618+83010348331692982272*u)-1=57690684062077658561+747093134985236840448*u by omega] at helper
  have link0 := lift 6528029324050 84537841287168 6410076006897517618 83010348331692982272 32 63 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have link1 := lift 58752263916449 760840571584512 57690684062077658561 747093134985236840448 32 63 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact link0.trans (helper.trans link1.symm)
#print axioms b2187_747_19

theorem b2187_18_22 (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (W : ℕ → ℕ) (K : ℕ) (positive : 0<K)
    (buyer : K*2^30*(32705720775442+84537841287168*u) ≤ W (32705720775442+84537841287168*u))
    (cap : W (289032924120682456882+747093134985236840448*u) ≤ K*(289032924120682456882+747093134985236840448*u))
    (below : ∀ c, 0<c → c%9=1 → W c < W (32705720775442+84537841287168*u) → Q P c) :
    Q P (32705720775442+84537841287168*u) := by
  have helper := funded W K _ _ positive buyer cap below
    (by omega) (by omega) (by norm_num; omega)
  unfold Q at helper ⊢
  rw [show 9*(32705720775442+84537841287168*u)-1=294351486978977+760840571584512*u by omega]
  rw [show 9*(289032924120682456882+747093134985236840448*u)-1=2601296317086142111937+6723838214867131564032*u by omega] at helper
  have link0 := lift 32705720775442 84537841287168 289032924120682456882 747093134985236840448 32 63 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have link1 := lift 294351486978977 760840571584512 2601296317086142111937 6723838214867131564032 32 63 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact link0.trans (helper.trans link1.symm)
#print axioms b2187_18_22

theorem b6561_5850_16 (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (W : ℕ → ℕ) (K : ℕ) (positive : 0<K)
    (buyer : K*2^30*(4434532791058+18786186952704*u) ≤ W (4434532791058+18786186952704*u))
    (cap : W (153084597725772082+648518346341351424*u) ≤ K*(153084597725772082+648518346341351424*u))
    (below : ∀ c, 0<c → c%9=1 → W c < W (4434532791058+18786186952704*u) → Q P c) :
    Q P (4434532791058+18786186952704*u) := by
  have helper := funded W K _ _ positive buyer cap below
    (by omega) (by omega) (by norm_num; omega)
  unfold Q at helper ⊢
  rw [show 9*(4434532791058+18786186952704*u)-1=39910795119521+169075682574336*u by omega]
  rw [show 9*(153084597725772082+648518346341351424*u)-1=1377761379531948737+5836665117072162816*u by omega] at helper
  have link0 := lift 4434532791058 18786186952704 1377761379531948737 5836665117072162816 33 56 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have link1 := lift 39910795119521 169075682574336 153084597725772082 648518346341351424 33 56 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact link0.trans (helper.symm.trans link1.symm)
#print axioms b6561_5850_16

theorem b6561_1476_2 (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (W : ℕ → ℕ) (K : ℕ) (positive : 0<K)
    (buyer : K*2^30*(832500036370+9393093476352*u) ≤ W (832500036370+9393093476352*u))
    (cap : W (7357120226678541106+83010348331692982272*u) ≤ K*(7357120226678541106+83010348331692982272*u))
    (below : ∀ c, 0<c → c%9=1 → W c < W (832500036370+9393093476352*u) → Q P c) :
    Q P (832500036370+9393093476352*u) := by
  have helper := funded W K _ _ positive buyer cap below
    (by omega) (by omega) (by norm_num; omega)
  unfold Q at helper ⊢
  rw [show 9*(832500036370+9393093476352*u)-1=7492500327329+84537841287168*u by omega]
  rw [show 9*(7357120226678541106+83010348331692982272*u)-1=66214082040106869953+747093134985236840448*u by omega] at helper
  have link0 := lift 832500036370 9393093476352 7357120226678541106 83010348331692982272 32 63 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have link1 := lift 7492500327329 84537841287168 66214082040106869953 747093134985236840448 32 63 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact link0.trans (helper.trans link1.symm)
#print axioms b6561_1476_2

theorem b6561_3663_12 (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (W : ℕ → ℕ) (K : ℕ) (positive : 0<K)
    (buyer : K*2^30*(206799267328786+253613523861504*u) ≤ W (206799267328786+253613523861504*u))
    (cap : W (541500435917644596274+664082786653543858176*u) ≤ K*(541500435917644596274+664082786653543858176*u))
    (below : ∀ c, 0<c → c%9=1 → W c < W (206799267328786+253613523861504*u) → Q P c) :
    Q P (206799267328786+253613523861504*u) := by
  have helper := funded W K _ _ positive buyer cap below
    (by omega) (by omega) (by norm_num; omega)
  unfold Q at helper ⊢
  rw [show 9*(206799267328786+253613523861504*u)-1=1861193405959073+2282521714753536*u by omega]
  rw [show 9*(541500435917644596274+664082786653543858176*u)-1=4873503923258801366465+5976745079881894723584*u by omega] at helper
  have link0 := lift 206799267328786 253613523861504 541500435917644596274 664082786653543858176 32 66 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have link1 := lift 1861193405959073 2282521714753536 4873503923258801366465 5976745079881894723584 32 66 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact link0.trans (helper.trans link1.symm)
#print axioms b6561_3663_12

theorem b19683_7263_5 (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (W : ℕ → ℕ) (K : ℕ) (positive : 0<K)
    (buyer : K*2^30*(664278114209554+1014454095446016*u) ≤ W (664278114209554+1014454095446016*u))
    (cap : W (869700587099139046450+1328165573307087716352*u) ≤ K*(869700587099139046450+1328165573307087716352*u))
    (below : ∀ c, 0<c → c%9=1 → W c < W (664278114209554+1014454095446016*u) → Q P c) :
    Q P (664278114209554+1014454095446016*u) := by
  have helper := funded W K _ _ positive buyer cap below
    (by omega) (by omega) (by norm_num; omega)
  unfold Q at helper ⊢
  rw [show 9*(664278114209554+1014454095446016*u)-1=5978503027885985+9130086859014144*u by omega]
  rw [show 9*(869700587099139046450+1328165573307087716352*u)-1=7827305283892251418049+11953490159763789447168*u by omega] at helper
  have link0 := lift 664278114209554 1014454095446016 7827305283892251418049 11953490159763789447168 34 67 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have link1 := lift 5978503027885985 9130086859014144 869700587099139046450 1328165573307087716352 34 67 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact link0.trans (helper.symm.trans link1.symm)
#print axioms b19683_7263_5

theorem b243_205_18 (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (W : ℕ → ℕ) (K : ℕ) (positive : 0<K)
    (buyer : K*2^30*(555454583066386+2028908190892032*u) ≤ W (555454583066386+2028908190892032*u))
    (cap : W (1065269949507735346+3891110078048108544*u) ≤ K*(1065269949507735346+3891110078048108544*u))
    (below : ∀ c, 0<c → c%9=1 → W c < W (555454583066386+2028908190892032*u) → Q P c) :
    Q P (555454583066386+2028908190892032*u) := by
  have helper := funded W K _ _ positive buyer cap below
    (by omega) (by omega) (by norm_num; omega)
  unfold Q at helper ⊢
  rw [show 9*(555454583066386+2028908190892032*u)-1=4999091247597473+18260173718028288*u by omega]
  rw [show 9*(1065269949507735346+3891110078048108544*u)-1=9587429545569618113+35019990702432976896*u by omega] at helper
  have link0 := lift 555454583066386 2028908190892032 1065269949507735346 3891110078048108544 35 57 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have link1 := lift 4999091247597473 18260173718028288 9587429545569618113 35019990702432976896 35 57 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact link0.trans (helper.trans link1.symm)
#print axioms b243_205_18

theorem b243_43_20 (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (W : ℕ → ℕ) (K : ℕ) (positive : 0<K)
    (buyer : K*2^30*(305588102549266+450868486864896*u) ≤ W (305588102549266+450868486864896*u))
    (cap : W (3516404391976469554+5188146770730811392*u) ≤ K*(3516404391976469554+5188146770730811392*u))
    (below : ∀ c, 0<c → c%9=1 → W c < W (305588102549266+450868486864896*u) → Q P c) :
    Q P (305588102549266+450868486864896*u) := by
  have helper := funded W K _ _ positive buyer cap below
    (by omega) (by omega) (by norm_num; omega)
  unfold Q at helper ⊢
  rw [show 9*(305588102549266+450868486864896*u)-1=2750292922943393+4057816381784064*u by omega]
  rw [show 9*(3516404391976469554+5188146770730811392*u)-1=31647639527788225985+46693320936577302528*u by omega] at helper
  have link0 := lift 305588102549266 450868486864896 31647639527788225985 46693320936577302528 36 59 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have link1 := lift 2750292922943393 4057816381784064 3516404391976469554 5188146770730811392 36 59 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact link0.trans (helper.symm.trans link1.symm)
#print axioms b243_43_20

end CollatzConjecture.Axis36EightGates
