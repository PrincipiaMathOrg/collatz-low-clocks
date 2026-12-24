import Collatz.Community.Ledger.B09Unified

/-!
Two short independent alternative derivations of the B09 comparison.
These are implications on labels. The size estimates are for the actual
integers, without any claim about the weight assigned to them.
-/
namespace CollatzConjecture.B09Paths
open AdjacentSmoothTransport B09Transfer B09Order
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))

def c0 (j : ℕ) := 2750005+3359232*j
def c1 (j : ℕ) := 7725664+9437184*j
def c2 (j : ℕ) := 1222219+1492992*j
def c3 (j : ℕ) := 135802+165888*j
def c4 (j : ℕ) := 965719+1179648*j

include inv

private theorem bridge0 (j : ℕ) :
    Q P (c0 j) ↔ (P (48340+59049*j) ↔ P (3915535+4782969*j)) := by
  have l := shortcutLabel_add_mul_of_eq (k:=9) (r:=2750005) (y:=48340) (c:=2)
    (β:=3359232) (γ:=59049) (u:=6561) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  have r := shortcutLabel_add_mul_of_eq (k:=9) (r:=24750044) (y:=3915535) (c:=4)
    (β:=30233088) (γ:=4782969) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  unfold Q c0
  rw [show 9*(2750005+3359232*j)-1=24750044+30233088*j by omega]
  exact iff_congr l r

private theorem bridge1 (j : ℕ) :
    Q P (c1 j) ↔ (P (48341+59049*j) ↔ P (3915535+4782969*j)) := by
  have l := shortcutLabel_add_mul_of_eq (k:=20) (r:=7725664) (y:=48341) (c:=8)
    (β:=9437184) (γ:=59049) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  have r := shortcutLabel_add_mul_of_eq (k:=20) (r:=69530975) (y:=3915535) (c:=10)
    (β:=84934656) (γ:=4782969) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  unfold Q c1
  rw [show 9*(7725664+9437184*j)-1=69530975+84934656*j by omega]
  exact iff_congr l r

private theorem bridge2 (j : ℕ) :
    Q P (c2 j) ↔ (P (48340+59049*j) ↔ P (1305173+1594323*j)) := by
  have l := shortcutLabel_add_mul_of_eq (k:=11) (r:=1222219) (y:=48340) (c:=4)
    (β:=1492992) (γ:=59049) (u:=729) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  have r := shortcutLabel_add_mul_of_eq (k:=11) (r:=10999970) (y:=1305173) (c:=5)
    (β:=13436928) (γ:=1594323) (u:=6561) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  unfold Q c2
  rw [show 9*(1222219+1492992*j)-1=10999970+13436928*j by omega]
  exact iff_congr l r

private theorem bridge3 (j : ℕ) :
    Q P (c3 j) ↔ (P (16114+19683*j) ↔ P (1305173+1594323*j)) := by
  have l := shortcutLabel_add_mul_of_eq (k:=11) (r:=135802) (y:=16114) (c:=5)
    (β:=165888) (γ:=19683) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  have r := shortcutLabel_add_mul_of_eq (k:=11) (r:=1222217) (y:=1305173) (c:=7)
    (β:=1492992) (γ:=1594323) (u:=729) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  unfold Q c3
  rw [show 9*(135802+165888*j)-1=1222217+1492992*j by omega]
  exact iff_congr l r

private theorem bridge4 (j : ℕ) :
    Q P (c4 j) ↔ (P (16114+19683*j) ↔ P (48341+59049*j)) := by
  have l := shortcutLabel_add_mul_of_eq (k:=17) (r:=965719) (y:=16114) (c:=7)
    (β:=1179648) (γ:=19683) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  have r := shortcutLabel_add_mul_of_eq (k:=17) (r:=8691470) (y:=48341) (c:=6)
    (β:=10616832) (γ:=59049) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  unfold Q c4
  rw [show 9*(965719+1179648*j)-1=8691470+10616832*j by omega]
  exact iff_congr l r

theorem normalized (j : ℕ) :
    Q P (b9 j) ↔ (P (48340+59049*j) ↔ P (48341+59049*j)) := by
  rw [nine inv j]
  unfold Near
  rw [← Nat.add_assoc, ← Nat.add_assoc 2]

theorem via_two (j : ℕ) (a : Q P (c0 j)) (b : Q P (c1 j)) : Q P (b9 j) :=
  (normalized inv j).mpr (((bridge0 inv j).mp a).trans ((bridge1 inv j).mp b).symm)

theorem via_three (j : ℕ) (a : Q P (c2 j)) (b : Q P (c3 j)) (c : Q P (c4 j)) :
    Q P (b9 j) :=
  (normalized inv j).mpr (((bridge2 inv j).mp a).trans
    (((bridge3 inv j).mp b).symm.trans ((bridge4 inv j).mp c)))

/-- Separate families of failures with no assumptions on price. -/
theorem obstruction (j : ℕ) (bad : ¬Q P (b9 j)) :
    (¬ Q P (c0 j) ∨ ¬ Q P (c1 j)) ∧
    (¬ Q P (c2 j) ∨ ¬ Q P (c3 j) ∨ ¬ Q P (c4 j)) ∧
    (¬ Q P (g0 j) ∨ ¬ Q P (g1 j) ∨ ¬ Q P (g2 j) ∨
     ¬ Q P (g3 j) ∨ ¬ Q P (g4 j) ∨ ¬ Q P (g5 j)) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    exact bad (via_two inv j h.1 h.2)
  · by_contra! h
    exact bad (via_three inv j h.1 h.2.1 h.2.2)
  · by_contra! h
    rcases h with ⟨a,b,c,d,e,f⟩
    exact bad (transfer inv j a b c d e f)

omit inv in
theorem limits (j : ℕ) :
    c0 j < 12*b9 j ∧ c1 j = 32*b9 j + 32 ∧
    16*c2 j + 2 = 81*b9 j ∧ 16*c3 j + 2 = 9*b9 j ∧ c4 j = 4*b9 j + 15 := by
  unfold c0 c1 c2 c3 c4 b9
  omega

def First (j a : ℕ) : Prop := a = c0 j ∨ a = c1 j
def Second (j a : ℕ) : Prop := a = c2 j ∨ a = c3 j ∨ a = c4 j
def Third (j a : ℕ) : Prop :=
  a = g0 j ∨ a = g1 j ∨ a = g2 j ∨ a = g3 j ∨ a = g4 j ∨ a = g5 j

/- The three witnesses are distinct even for different input indices. -/
omit inv in
theorem disjoint {j k l a b c : ℕ} (p : First j a) (q : Second k b) (r : Third l c) :
    a≠b ∧ a≠c ∧ b≠c := by
  refine ⟨?_,?_,?_⟩
  · clear r
    rcases p with rfl|rfl <;> rcases q with rfl|rfl|rfl <;>
      simp only [c0,c1,c2,c3,c4] <;> omega
  · clear q
    rcases p with rfl|rfl <;> rcases r with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [c0,c1,g0,g1,g2,g3,g4,g5] <;> omega
  · clear p
    rcases q with rfl|rfl|rfl <;> rcases r with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [c2,c3,c4,g0,g1,g2,g3,g4,g5] <;> omega

omit inv in
theorem first_code {i j a : ℕ} (p : First i a) (q : First j a) : i=j := by
  unfold First c0 c1 at p q
  omega

omit inv in
theorem second_code {i j a : ℕ} (p : Second i a) (q : Second j a) : i=j := by
  unfold Second c2 c3 c4 at p q
  omega

omit inv in
theorem third_code {i j a : ℕ} (p : Third i a) (q : Third j a) : i=j := by
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases q with h|h|h|h|h|h <;>
    simp only [g0,g1,g2,g3,g4,g5] at h <;> omega

theorem three_injections (j : ℕ) (bad : ¬Q P (b9 j)) :
    ∃ a b c, First j a ∧ Second j b ∧ Third j c ∧
    a%9=1 ∧ b%9=1 ∧ c%9=1 ∧
    a ≤ 32*b9 j+32 ∧ 16*b ≤ 81*b9 j ∧ c ≤ 27*b9 j+46 ∧
    ¬Q P a ∧ ¬Q P b ∧ ¬Q P c := by
  obtain ⟨u,v,w⟩ := obstruction inv j bad
  have x : ∃ a, First j a ∧ ¬Q P a := by
    rcases u with h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,h⟩
  have y : ∃ b, Second j b ∧ ¬Q P b := by
    rcases v with h|h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr (.inl rfl),h⟩
    · exact ⟨_,.inr (.inr rfl),h⟩
  have z : ∃ c, Third j c ∧ ¬Q P c := by
    rcases w with h|h|h|h|h|h
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr (.inl rfl),h⟩
    · exact ⟨_,.inr (.inr (.inl rfl)),h⟩
    · exact ⟨_,.inr (.inr (.inr (.inl rfl))),h⟩
    · exact ⟨_,.inr (.inr (.inr (.inr (.inl rfl)))),h⟩
    · exact ⟨_,.inr (.inr (.inr (.inr (.inr rfl)))),h⟩
  obtain ⟨a,p,na⟩:=x
  obtain ⟨b,q,nb⟩:=y
  obtain ⟨c,r,nc⟩:=z
  refine ⟨a,b,c,p,q,r,?_,?_,?_,?_,?_,?_,na,nb,nc⟩
  all_goals
    unfold First c0 c1 at p
    unfold Second c2 c3 c4 at q
    unfold Third g0 g1 g2 g3 g4 g5 at r
    try unfold b9
    omega

#print axioms three_injections
end CollatzConjecture.B09Paths


namespace CollatzConjecture.B09Pruning
open AdjacentSmoothTransport B09Transfer B09Order B09Paths
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def w (j : ℕ) := 48341+59049*j

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem signed (j : ℕ) (base : Q P (g0 j)) :
    Q P (b9 j) ↔ (P (w j - 1) ↔ P (3*w j - 1)) := by
  have e := (edge0 inv j).mp base
  rw [normalized inv j]
  unfold w
  rw [show 48341+59049*j-1=48340+59049*j by omega,
      show 3*(48341+59049*j)-1=145022+177147*j by omega]
  exact iff_congr Iff.rfl e

theorem strip (k v : ℕ) (p : 0<v) : P (2^k*v-1) ↔ P (3^k*v-1) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_assoc,pow_succ 3,mul_assoc]
    have a := move inv (w:=2^k*v) (by positivity)
    rw [mul_left_comm 3] at a
    exact a.trans (ih _ (by omega))

theorem transport (j k v : ℕ) (e : w j = 2^k*v) (p : 0<v)
    (base : Q P (g0 j)) :
    Q P (b9 j) ↔ (P (3^k*v-1) ↔ P (3*(3^k*v)-1)) := by
  rw [signed inv j base,e,mul_left_comm 3 (2^k),mul_left_comm 3 (3^k)]
  exact iff_congr (strip inv k v p) (strip inv k (3*v) (by omega))

theorem exit_three (j k v a : ℕ) (e : w j = 2^k*v) (p : 0<v)
    (base : Q P (g0 j)) (last : 3^k*v=4*a+3) : Q P (b9 j) := by
  rw [transport inv j k v e p base,last]
  have meet : shortcutStep (shortcutStep (4*a+3-1)) =
      shortcutStep (shortcutStep (3*(4*a+3)-1)) := by
    rw [show 4*a+3-1=2*(2*a+1) by omega,show 3*(4*a+3)-1=2*(2*(3*a+2)) by omega,
      shortcutStep_two_mul, shortcutStep_two_mul, shortcutStep_two_mul, shortcutStep_two_mul_add_one]
  exact ((inv _).trans (inv _)).trans
    (Iff.trans (iff_of_eq (congrArg P meet)) ((inv _).trans (inv _)).symm)

theorem exit_one (j k v a : ℕ) (e : w j = 2^k*v) (p : 0<v)
    (base : Q P (g0 j)) (last : 3^k*v=4*a+1) :
    Q P (b9 j) ↔ (P a ↔ P (9*a+2)) := by
  rw [transport inv j k v e p base,last]
  have l : shortcutStep (shortcutStep (4*a+1-1)) = a := by
    rw [show 4*a+1-1=2*(2*a) by omega,shortcutStep_two_mul,shortcutStep_two_mul]
  have r : shortcutStep (shortcutStep (3*(4*a+1)-1)) = 9*a+2 := by
    rw [show 3*(4*a+1)-1=2*(2*(3*a)+1) by omega,shortcutStep_two_mul,shortcutStep_two_mul_add_one]
    omega
  exact iff_congr (((inv _).trans (inv _)).trans (iff_of_eq (congrArg P l)))
    (((inv _).trans (inv _)).trans (iff_of_eq (congrArg P r)))

/-- The even branch of the expanding circuit. Only the lower-priced
comparison g0 is needed, regardless of the length of the odd run. -/
theorem expanding (j : ℕ) (base : Q P (g0 j)) (x : (48340+59049*j)%4=2) :
    Q P (b9 j) := by
  apply exit_three inv j 0 (w j) (w j / 4) (by simp) (by unfold w; omega) base
  simp only [pow_zero,one_mul,w]
  omega

theorem eight (j : ℕ) (x : (48340+59049*j)%8=4) : Q P (b9 j) := by
  let u := (48340+59049*j)/8
  have a := shortcutLabel_add_mul_of_eq (k:=3) (r:=4) (y:=2) (c:=1)
    (β:=8) (γ:=3) (u:=1) inv (by decide) (by decide) (by decide) (by decide) u
  have b := shortcutLabel_add_mul_of_eq (k:=3) (r:=5) (y:=2) (c:=1)
    (β:=8) (γ:=3) (u:=1) inv (by decide) (by decide) (by decide) (by decide) u
  rw [normalized inv,show 48340+59049*j=4+8*u by unfold u; omega,
    show 48341+59049*j=5+8*u by unfold u; omega]
  exact a.trans b.symm

def Face (W : ℕ → ℕ) : Prop :=
  Schedule W ∧ ∀ c, Floor c → W c ≤ c

omit inv in
theorem pay {W : ℕ → ℕ} {j : ℕ} (invRate : Face W)
    (prior : Below W P (b9 j)) (c : ℕ)
    (p : 0<c) (a : c%144=91 ∨ c%288=244) (lt : c < b9 j) : Q P c := by
  apply prior _ p (by omega)
  exact (invRate.2 _ a).trans_lt (lt.trans_le (invRate.1.1 _))

theorem zero {W : ℕ → ℕ} (invRate : Face W) (t : ℕ)
    (prior : Below W P (b9 (332+2048*t))) : Q P (b9 (332+2048*t)) := by
  have al := shortcutLabel_add_mul_of_eq (k:=18) (r:=1150219) (y:=259094) (c:=10)
    (β:=7077888) (γ:=1594323) (u:=27) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have ar := shortcutLabel_add_mul_of_eq (k:=18) (r:=10351970) (y:=9596) (c:=5)
    (β:=63700992) (γ:=59049) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have a := pay invRate prior (1150219+7077888*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at a
  rw [show 9*(1150219+7077888*t)-1=10351970+63700992*t by omega, al, ar] at a
  have bl := shortcutLabel_add_mul_of_eq (k:=6) (r:=204715) (y:=259094) (c:=4)
    (β:=1259712) (γ:=1594323) (u:=19683) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have br := shortcutLabel_add_mul_of_eq (k:=6) (r:=1842434) (y:=777278) (c:=3)
    (β:=11337408) (γ:=4782969) (u:=177147) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have b := pay invRate prior (204715+1259712*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at b
  rw [show 9*(204715+1259712*t)-1=1842434+11337408*t by omega, bl, br] at b
  have cl := shortcutLabel_add_mul_of_eq (k:=19) (r:=20703988) (y:=777278) (c:=9)
    (β:=127401984) (γ:=4782969) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have cr := shortcutLabel_add_mul_of_eq (k:=19) (r:=186335891) (y:=2331829) (c:=8)
    (β:=1146617856) (γ:=14348907) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have c := pay invRate prior (20703988+127401984*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at c
  rw [show 9*(20703988+127401984*t)-1=186335891+1146617856*t by omega, cl, cr] at c
  have dl := shortcutLabel_add_mul_of_eq (k:=16) (r:=7763995) (y:=2331829) (c:=9)
    (β:=47775744) (γ:=14348907) (u:=729) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have dr := shortcutLabel_add_mul_of_eq (k:=16) (r:=69875954) (y:=6995486) (c:=8)
    (β:=429981696) (γ:=43046721) (u:=6561) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have d := pay invRate prior (7763995+47775744*t) (by omega) (by omega) (by unfold b9; omega)
  unfold Q at d
  rw [show 9*(7763995+47775744*t)-1=69875954+429981696*t by omega, dl, dr] at d
  have lo := shortcutLabel_add_mul_of_eq (k:=11) (r:=19652608) (y:=9596) (c:=0)
    (β:=120932352) (γ:=59049) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=11) (r:=19652609) (y:=6995486) (c:=6)
    (β:=120932352) (γ:=43046721) (u:=59049) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [normalized inv,show 48340+59049*(332+2048*t)=19652608+120932352*t by omega,
      show 48341+59049*(332+2048*t)=19652609+120932352*t by omega]
  exact lo.trans (a.symm.trans (b.trans (c.trans (d.trans hi.symm))))


/-- A failure on the even branch must have x divisible by eight but not by 2048. -/
theorem restriction {W : ℕ → ℕ} (face : Face W) (j : ℕ)
    (prior : Below W P (b9 j)) (bad : ¬ Q P (b9 j)) :
    (48340+59049*j)%2=1 ∨ (48340+59049*j)%8=0 ∧ j%2048≠332 :=
  by
    have base : Q P (g0 j) :=
      prior _ (by unfold g0; omega) (by unfold g0; omega) (face.1.2 j)
    have u : (48340+59049*j)%4≠2 := fun a => bad (expanding inv j base a)
    have d : (48340+59049*j)%8≠4 := fun a => bad (eight inv j a)
    have r : j%2048≠332 := by
      intro h
      obtain ⟨t,rfl⟩ : ∃ t, j=332+2048*t := ⟨j/2048,by rw [←h]; exact (Nat.mod_add_div _ _).symm⟩
      exact bad (zero inv face t prior)
    have red (x : ℕ) (a : x%4≠2) (b : x%8≠4) : x%2=1 ∨ x%8=0 := by omega
    exact (red _ u d).imp_right (fun z => ⟨z,r⟩)

theorem residual {W : ℕ → ℕ} (face : Schedule W) (j k v : ℕ)
    (e : w j = 2^k*v) (odd : v%2=1)
    (prior : Below W P (b9 j)) (bad : ¬ Q P (b9 j)) :
    ∃ a, 3^k*v=4*a+1 ∧ ¬ (P a ↔ P (9*a+2)) := by
  have base : Q P (g0 j) :=
    prior _ (by unfold g0; omega) (by unfold g0; omega) (face.2 j)
  have po : 3^k%2=1 := by rw [Nat.pow_mod];simp
  have uv : 3^k*v%2=1 := by rw [Nat.mul_mod,po,odd]
  have notthree : 3^k*v%4≠3 := by
    intro h
    exact bad (exit_three inv j k v (3^k*v/4) e (by omega) base (by omega))
  have q : 3^k*v=4*(3^k*v/4)+1 := by omega
  exact ⟨_,q,fun h => bad ((exit_one inv j k v _ e (by omega) base q).mpr h)⟩
#print axioms restriction
#print axioms residual
end CollatzConjecture.B09Pruning

namespace CollatzConjecture.B09Pruning
open AdjacentSmoothTransport B09Transfer B09Order
open WalletUnifiedResidual (V)

theorem face (J : ℕ → ℕ) : Face (V J) := by
  refine ⟨B09Unified.schedule J,fun c h => ?_⟩
  exact (WalletBottomFork.face J c (h.elim (fun a => Or.inr (Or.inl a)) Or.inl)).le

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem at_original (J : ℕ → ℕ) (t : ℕ)
    (prior : Below (V J) P (b9 (332+2048*t))) : Q P (b9 (332+2048*t)) :=
  zero inv (face J) t prior

theorem surviving (J : ℕ → ℕ) (j : ℕ)
    (prior : Below (V J) P (b9 j)) (bad : ¬Q P (b9 j)) :
    ((48340+59049*j)%2=1 ∨ (48340+59049*j)%8=0 ∧ j%2048≠332) ∧
    ∀ k v, w j = 2^k*v → v%2=1 → ∃ a, 3^k*v=4*a+1 ∧ ¬(P a ↔ P (9*a+2)) :=
  ⟨restriction inv (face J) j prior bad, fun k v e odd =>
    residual inv (face J).1 j k v e odd prior bad⟩

#print axioms at_original
#print axioms surviving
end CollatzConjecture.B09Pruning
