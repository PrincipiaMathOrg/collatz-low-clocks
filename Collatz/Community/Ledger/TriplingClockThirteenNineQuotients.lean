import Mathlib
import Collatz.Community.Ledger.TriplingClockThirteenParentBudget
import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture.TriplingClockThirteenNineQuotients
open Function TriplingAffineRoute TriplingTowerForkRoute
open private follow pay follow_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

structure Row where
  d : ℕ
  D : ℕ
  e : ℕ
  seed : ℕ
  first : Form
  dest : Form
  offset : ℕ
  factor : ℕ
  height : ℕ
  word : String

def rows (i : Fin 9) : Row := match i.val with
  | 0 => ⟨21,24,2,125729,(65918205951,77309411328),(722444319503,847288609443),1,6,7,"ODGOHHOHOOHOOHOOHOOHOOOHOHOHHOHOOHOO"⟩
  | 1 => ⟨24,26,3,26713,(56021221375,309237645312),(1381446571292,7625597484987),1,6,7,"OOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOO"⟩
  | 2 => ⟨30,33,2,19243,(5165503479807,39582418599936),(241819034112377,1853020188851841),481,54,9,"ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOOOOHOHHOOOOHHO"⟩
  | 3 => ⟨33,35,3,71315,(76573898178559,158329674399744),(8065682053709039,16677181699666569),481,54,9,"OOOOOOOOOOOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOOOOHOHHOOOOHHO"⟩
  | 4 => ⟨35,38,2,72425,(622126012825599,1266637395197952),(24573667085741195,50031545098999707),427,486,9,"ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHOHOHOOOHOOHOO"⟩
  | 5 => ⟨36,39,2,62371,(1071525620875263,2533274790395904),(190461273154889539,450283905890997363),5125,162,11,"ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOOOOOOOHOHOHOOH"⟩
  | 6 => ⟨38,40,3,146401,(5030300056813567,5066549580791808),(447062270143960943,450283905890997363),427,486,9,"OOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOHOHOHOOOHOOHOO"⟩
  | 7 => ⟨39,41,3,59723,(4104133309104127,10133099161583616),(1641376081025881042,4052555153018976267),5125,162,11,"OOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOOOOOOOHOHOHOOH"⟩
  | _ => ⟨39,42,2,140057,(19249287506427903,20266198323167232),(1283069112291980333,1350851717672992089),10147,1458,10,"ODGOHHOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOHOOOHOOHOHOHOOHOO"⟩

private def base (r : Row) : Form := (2^r.d*r.seed,2^r.d*147456)
private def sample (r : Row) : ℕ := r.offset+r.factor*r.dest.1

private structure Valid (r : Row) : Prop where
  depth : 6 ≤ r.d
  shape : (r.D=r.d+2 ∧ r.e=3) ∨ (r.D=r.d+3 ∧ r.e=2)
  small : r.seed < 147456
  admitted : (2^r.d*r.seed)%9=1
  odd : Odd (sample r)
  eqn : 3^r.D*r.seed=1+8192*sample r
  cop2 : Nat.Coprime 16384 (3^r.D)
  cop9 : Nat.Coprime 9 (2^r.d)
  first0 : (base r).1=2^r.e*(r.first.1+1)
  firstS : (base r).2=2^r.e*r.first.2
  destS : 3^r.D*147456=8192*(r.factor*r.dest.2)
  pos : 0 < r.dest.1
  fact : 0 < r.factor
  cost0 : 38*r.dest.1 < 2^r.height*(base r).1
  costS : 38*r.dest.2 ≤ 2^r.height*(base r).2
  walk : follow (pay (base r).1 (base r).2) r.first (digits r.word)=some r.dest


private theorem checked (i : Fin 9) : Valid (rows i) := by
  fin_cases i <;> constructor <;> decide +kernel

private theorem coordinates (i : Fin 9) {u v : ℕ} (adm : (2^(rows i).d*u)%9=1)
    (ov : Odd v) (physical : 3^(rows i).D*u=1+8192*v) :
    ∃ j : ℕ, (rows i).seed+147456*j=u ∧
      (rows i).offset+(rows i).factor*value (rows i).dest j=v := by
  let r := rows i
  have c : Valid r := checked i
  change (2^r.d*u)%9=1 at adm
  change 3^r.D*u=1+8192*v at physical
  have bit : v ≡ sample r [MOD 2] := (Nat.odd_iff.mp ov).trans (Nat.odd_iff.mp c.odd).symm
  have scaled : 8192*v ≡ 8192*sample r [MOD 16384] := bit.mul_left' 8192
  have bin : u ≡ r.seed [MOD 16384] := by
    apply Nat.ModEq.cancel_left_of_coprime c.cop2
    rw [physical,c.eqn]
    exact scaled.add_left 1
  have ter : u ≡ r.seed [MOD 9] := Nat.ModEq.cancel_left_of_coprime c.cop9 (adm.trans c.admitted.symm)
  have rem : u%147456=r.seed := by
    have z := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 16384)).mp ⟨ter,bin⟩
    change u%147456=r.seed%147456 at z
    exact Eq.trans z (Nat.mod_eq_of_lt c.small)
  let j := u/147456
  have eu : r.seed+147456*j=u := by rw [←rem];exact Nat.mod_add_div _ _
  refine ⟨j,eu,?_⟩
  change r.offset+r.factor*(r.dest.1+r.dest.2*j)=v
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8192)
  have cr := c.eqn
  unfold sample at cr
  rw [←eu] at physical
  nlinarith only [cr,physical,congrArg (·*j) c.destS]

private theorem track {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n a : ℕ) :
    P a ↔ P (shortcutStep^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply'];exact ih.trans (hp _)

/-- On each whole deep profile, an exact affine quotient carries the upper label
under the original compatible-rank induction hypothesis. -/
theorem upper {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (i : Fin 9) {u v : ℕ}
    (adm : (2^(rows i).d*u)%9=1) (ov : Odd v) (physical : 3^(rows i).D*u=1+8192*v)
    (below : TriplingAgreementBelowWith W P (2^(rows i).d*u)) :
    ∃ x : ℕ, 0 < x ∧ v=(rows i).offset+(rows i).factor*x ∧
      38*x < 2^(rows i).height*(2^(rows i).d*u) ∧
      (P (9*(2^(rows i).d*u)-1) ↔ P x) := by
  let r := rows i
  have c : Valid r := checked i
  obtain ⟨j,eu,ev⟩ := coordinates i adm ov physical
  change r.seed+147456*j=u at eu
  change r.offset+r.factor*value r.dest j=v at ev
  change 3^r.D*u=1+8192*v at physical
  change (2^r.d*u)%9=1 at adm
  have hu : 0 < u := by clear * -adm;by_contra! z;simp [show u=0 by omega] at adm
  have baseEq : value (base r) j=2^r.d*u := by change 2^r.d*r.seed+2^r.d*147456*j=2^r.d*u;rw [←eu];ring
  have startEq : value r.first j=2^r.d*u/2^r.e-1 := by
    rw [←baseEq]
    have e : value (base r) j=2^r.e*(value r.first j+1) := by
      simp only [value,c.first0,c.firstS];ring
    rw [e,Nat.mul_div_cancel_left _ (by positivity : 0 < 2^r.e)]
    omega
  have start : P (9*(2^r.d*u)-1) ↔ P (value r.first j) := by
    rw [startEq]
    rcases c.shape with ⟨ph,div⟩|⟨ph,div⟩
    · rw [div];rw [ph] at physical
      exact TriplingClockThirteenParentBudget.upper_iff_eighth hp (by have := c.depth;omega) hu ov physical
    · rw [div];rw [ph] at physical
      exact TriplingClockThirteenParentBudget.upper_iff_quarter hp (by have := c.depth;omega) hu ov physical
  have floor := (extendedTriplingWeight_ge (2^r.d*u)).trans (hw.1 _)
  have paid : (base r).1+(base r).2*j ≤ W (2^r.d*u) := baseEq.trans_le floor
  have eq := follow_label hp hw paid below c.walk
  refine ⟨value r.dest j,?_,ev.symm,?_,start.trans eq⟩
  · exact c.pos.trans_le (Nat.le_add_right _ _)
  · change 38*value r.dest j < 2^r.height*(2^r.d*u)
    rw [←baseEq]
    simp only [value]
    nlinarith only [c.cost0,Nat.mul_le_mul_right j c.costS]

/-- Divisibility of the affine quotient by its tabulated power of two certifies
the original comparison at every cofactor in that residue class. -/
theorem tail {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (i : Fin 9) {u v : ℕ}
    (adm : (2^(rows i).d*u)%9=1) (ov : Odd v) (physical : 3^(rows i).D*u=1+8192*v)
    (below : TriplingAgreementBelowWith W P (2^(rows i).d*u))
    (congr : (rows i).factor*2^(rows i).height ∣ v-(rows i).offset) :
    P (2^(rows i).d*u) ↔ P (9*(2^(rows i).d*u)-1) := by
  let r := rows i
  have c : Valid r := checked i
  obtain ⟨x,hx,ev,budget,label⟩ := upper hp hw i adm ov physical below
  change v=r.offset+r.factor*x at ev
  change r.factor*2^r.height ∣ v-r.offset at congr
  rw [ev,Nat.add_sub_cancel_left] at congr
  obtain ⟨q,eq⟩ := congr
  rw [Nat.mul_assoc] at eq
  have ex := Nat.eq_of_mul_eq_mul_left c.fact eq
  have hq : 0 < q := by clear * -ex hx;by_contra! z;rw [show q=0 by omega,mul_zero] at ex;omega
  have cheap : 38*q < 2^r.d*u := by
    change 38*x < 2^r.height*(2^r.d*u) at budget
    rw [ex,show 38*(2^r.height*q)=2^r.height*(38*q) by ring] at budget
    exact Nat.lt_of_mul_lt_mul_left budget
  have floor := (extendedTriplingWeight_ge (2^r.d*u)).trans (hw.1 _)
  have a := track hp r.height x
  conv_rhs at a => rw [ex,shortcutFork_halvings]
  have finish := TriplingInitialInterval38.initial_interval hp hw below hq (cheap.trans_le floor)
  have hu : 0 < u := by clear * -adm;by_contra! z;simp [show u=0 by omega] at adm
  have enough : 38 < 2^r.d := (by decide : 38 < 2^6).trans_le (Nat.pow_le_pow_right (by decide) c.depth)
  have lower := track hp r.d (2^r.d*u)
  rw [shortcutFork_halvings] at lower
  exact (lower.trans (TriplingInitialInterval38.initial_interval hp hw below hu
    ((Nat.mul_lt_mul_of_pos_right enough hu).trans_le floor))).trans (label.trans (a.trans finish)).symm

#print axioms upper
#print axioms tail
end CollatzConjecture.TriplingClockThirteenNineQuotients
