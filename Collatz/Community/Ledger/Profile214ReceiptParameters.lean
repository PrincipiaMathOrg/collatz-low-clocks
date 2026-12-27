import Collatz.Community.Ledger.Profile214ReceiptSource
import Collatz.Community.Ledger.Profile214F6TernaryCofinality

/-! The binary and ternary cylinders for the original request. -/
namespace CollatzConjecture.Profile214ReceiptParameters

open OriginalSparsePairedWords
open Profile214ReceiptBlocks
open Profile214ReceiptSource (request old_helper_mass)
open TriplingPhysicalBitHorizonWords (offset odds)
open TriplingOneFamilySparseRequests (parent)
open Profile214GapThreeF6 (helper mass)
open F6Request (Phase phase_mass_bounds)

set_option maxRecDepth 2000
set_option maxHeartbeats 1000000

private theorem repeatWord_snoc (w : List Bool) (v : ℕ) :
    repeatWord w (v+1)=repeatWord w v++w := by
  induction v with
  | zero => simp [repeatWord]
  | succ v ih =>
    change w++repeatWord w (v+1)=(w++repeatWord w v)++w
    rw [ih,List.append_assoc]

private theorem words_snoc (u v : ℕ) :
    (words u (v+1)).lo=(words u v).lo++returning.lo := by
  simp [words,Block.append,Block.repeat_lo,repeatWord_snoc,List.append_assoc]

abbrev numerator (u v : ℕ) := 3^(oddSteps u v)*2041573258+offset (words u v).lo

private theorem numerator_ternary (u v : ℕ) :
    numerator u (v+1) ≡ 2^(clocks u (v+1))*10 [MOD 243] := by
  have zero₃ : 3^(oddSteps u (v+1))*2041573258 ≡ 0 [MOD 243] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact (Nat.pow_dvd_pow 3 (by dsimp [oddSteps]; omega : 5 ≤ oddSteps u (v+1))).trans (dvd_mul_right _ _)
  have zero₈ (q : ℕ) : 3^8*q ≡ 0 [MOD 243] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact (by decide : (243:ℕ) ∣ 3^8).trans (dvd_mul_right _ _)
  have last_block : 118982 ≡ 2^19*10 [MOD 243] := by decide
  have total := zero₃.add ((zero₈ (offset (words u v).lo)).add (last_block.mul_left (2^(clocks u v))))
  rw [zero_add,zero_add,←mul_assoc,←pow_add] at total
  change 3^(oddSteps u (v+1))*2041573258+offset (words u (v+1)).lo ≡ _ [MOD 243]
  rw [words_snoc,offset_append,returning_data.2.1,returning_data.2.2.1,lo_length]
  exact total

private theorem numerator_binary (u v : ℕ) :
    numerator u v ≡ 0 [MOD 2^10] := by
  let w := (expanding.repeat u).lo++(returning.repeat v).lo
  have word : (words u v).lo=starter.lo++w := by simp [w,words,Block.append,List.append_assoc]
  have o : oddSteps u v=4+odds w := by rw [←lo_odds,word,odds_append,starter_data.2.1]
  have first : 3^4*2041573258+5462 ≡ 0 [MOD 2^10] := by decide
  have last_block : 2^15*offset w ≡ 0 [MOD 2^10] := by
    exact Nat.modEq_zero_iff_dvd.mpr ((Nat.pow_dvd_pow 2 (by decide : 10 ≤ 15)).trans (dvd_mul_right _ _))
  have total := (first.mul_left (3^(odds w))).add last_block
  rw [mul_zero,zero_add] at total
  change 3^(oddSteps u v)*2041573258+offset (words u v).lo ≡ 0 [MOD 2^10]
  rw [word,offset_append,starter_data.1,starter_data.2.2.1,o,pow_add]
  have factor (e q : ℕ) : (3^4*3^e)*2041573258+(3^e*5462+2^15*q) =
      3^e*(3^4*2041573258+5462)+2^15*q := by ring
  rw [factor]
  exact total

private theorem coprime23 (a b : ℕ) : Nat.Coprime (2^a) (3^b) :=
  (((by decide : Nat.Coprime 2 3).pow_left a).pow_right b)

/-- An explicit inverse of the selected power of two modulo the power of three. -/
def inversePower (p s : ℕ) : ℕ := 2^((3^s).totient*(p+1)-p)

private theorem solve_two (p s target : ℕ) :
    2^p*(inversePower p s*target) ≡ target [MOD 3^s] := by
  let m := 3^s
  have phi : 0 < m.totient := Nat.totient_pos.mpr (by dsimp [m]; positivity)
  have large : p ≤ m.totient*(p+1) := (Nat.le_succ p).trans (Nat.le_mul_of_pos_left _ phi)
  let e := m.totient*(p+1)-p
  have power : 2^(p+e) ≡ 1 [MOD m] := by
    have eq : p+e=m.totient*(p+1) := by dsimp [e]; omega
    rw [eq,pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right s)).pow (p+1)
  change 2^p*(2^e*target) ≡ target [MOD m]
  rw [←mul_assoc,←pow_add]
  simpa only [one_mul] using power.mul_right target

private def affineResidue (p s c target : ℕ) : ℕ :=
  let m := 3^s
  inversePower p s*(target%m+m-c%m)

private theorem solve_affine_two (p s c target : ℕ) :
    c+2^p*affineResidue p s c target ≡ target [MOD 3^s] := by
  let m := 3^s
  let b := target%m+m-c%m
  have pos : 0 < m := by dsimp [m]; positivity
  have eq := solve_two p s b
  refine (Nat.ModEq.rfl.add eq).trans ?_
  have cb : c%m+b=target%m+m := by dsimp [b]; have := Nat.mod_lt c pos; omega
  change (c+b)%m=target%m
  calc
    (c+b)%m=(c%m+b)%m := by rw [Nat.add_mod c b m,Nat.add_mod (c%m) b m,Nat.mod_mod]
    _ = target%m := by rw [cb]; simp

/-- The explicit ternary index class for the complete word. -/
def classResidue (u v : ℕ) : ℕ :=
  let O := oddSteps u v
  let a := inversePower (clocks u v) (O+13)*numerator u v
  affineResidue 25 (O+11) 21218161 (a/9)

theorem ternary_modulus (u v j : ℕ) :
    j ≡ classResidue u (v+1) [MOD 3^(oddSteps u (v+1)+11)] ↔
      2^(clocks u (v+1))*helper j ≡ numerator u (v+1) [MOD 3^(oddSteps u (v+1)+13)] := by
  let O := oddSteps u (v+1)
  let M := clocks u (v+1)
  let A := numerator u (v+1)
  let a := inversePower M (O+13)*A
  have ha : 2^M*a ≡ A [MOD 3^(O+13)] := solve_two M (O+13) A
  have a10 : a ≡ 10 [MOD 243] := by
    have small := ha.of_dvd (Nat.pow_dvd_pow 3 (by omega : 5 ≤ O+13))
    exact ((small.trans (numerator_ternary u v)).cancel_left_of_coprime (coprime23 M 5).symm)
  have a9 : a%9=1 := a10.of_dvd (by decide : (9:ℕ) ∣ 243)
  have a_shape : a=1+9*(a/9) := by omega
  let r := affineResidue 25 (O+11) 21218161 (a/9)
  have hr : 21218161+2^25*r ≡ a/9 [MOD 3^(O+11)] := solve_affine_two 25 (O+11) 21218161 (a/9)
  have scale : 9*3^(O+11)=3^(O+13) := by
    change 9*3^(O+11)=3^((O+11)+2)
    rw [pow_add 3 (O+11) 2,show (3:ℕ)^2=9 by decide]
    exact Nat.mul_comm _ _
  have cancel₂ {x y : ℕ} : (2^M*x ≡ 2^M*y [MOD 3^(O+13)]) ↔ x ≡ y [MOD 3^(O+13)] :=
    ⟨Nat.ModEq.cancel_left_of_coprime (coprime23 M (O+13)).symm,Nat.ModEq.mul_left _⟩
  have cancel₂₅ {x y : ℕ} : (2^25*x ≡ 2^25*y [MOD 3^(O+11)]) ↔ x ≡ y [MOD 3^(O+11)] :=
    ⟨Nat.ModEq.cancel_left_of_coprime (coprime23 25 (O+11)).symm,Nat.ModEq.mul_left _⟩
  change (j ≡ r [MOD 3^(O+11)]) ↔ (2^M*helper j ≡ A [MOD 3^(O+13)])
  have connection : (2^M*helper j ≡ A [MOD 3^(O+13)]) ↔
        (21218161+2^25*j ≡ a/9 [MOD 3^(O+11)]) := by
    calc
      _ ↔ (2^M*helper j ≡ 2^M*a [MOD 3^(O+13)]) := ⟨(·.trans ha.symm),(·.trans ha)⟩
      _ ↔ (helper j ≡ a [MOD 3^(O+13)]) := cancel₂
      _ ↔ _ := by
        conv_lhs => rw [show helper j=1+9*(21218161+2^25*j) by dsimp [helper]; omega,
          a_shape,←scale]
        exact (Nat.ModEq.add_iff_left (Nat.ModEq.refl 1)).trans (Nat.ModEq.mul_left_cancel_iff' (by decide : (9:ℕ) ≠ 0))
  rw [connection]
  constructor
  · intro eq
    exact (Nat.ModEq.rfl.add (eq.mul_left (2^25))).trans hr
  · intro eq
    exact cancel₂₅.mp (Nat.ModEq.add_left_cancel' _ (eq.trans hr.symm))

private theorem index_mod27 {u v j : ℕ}
    (h : 2^(clocks u (v+1))*helper j ≡ numerator u (v+1) [MOD 3^(oddSteps u (v+1)+13)]) :
    j%27=3 := by
  have small := h.of_dvd (Nat.pow_dvd_pow 3 (by dsimp [oddSteps]; omega : 5 ≤ oddSteps u (v+1)+13))
  have c10 : helper j ≡ 10 [MOD 243] :=
    (small.trans (numerator_ternary u v)).cancel_left_of_coprime (coprime23 (clocks u (v+1)) 5).symm
  have both := c10.trans (by decide : (10:ℕ) ≡ helper 3 [MOD 243])
  have lin : 9*(2^25*j) ≡ 9*(2^25*3) [MOD 9*27] := by
    apply Nat.ModEq.add_left_cancel' 190963450
    convert both using 1 <;> dsimp [helper] <;> ring
  have reduced := Nat.ModEq.mul_left_cancel' (by decide : (9:ℕ) ≠ 0) lin
  exact reduced.cancel_left_of_coprime (coprime23 25 3).symm

private theorem full_modulus {u v j : ℕ}
    (ternary : 2^(clocks u (v+1))*helper j ≡ numerator u (v+1) [MOD 3^(oddSteps u (v+1)+13)]) :
    numerator u (v+1) ≡ 2^(clocks u (v+1))*helper j [MOD 3^(oddSteps u (v+1))*1632586752] := by
  have binary : 2^(clocks u (v+1))*helper j ≡ 0 [MOD 2^10] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.pow_dvd_pow 2 (by dsimp [clocks]; omega :
      10 ≤ clocks u (v+1))).trans (dvd_mul_right _ _))
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (coprime23 10 (oddSteps u (v+1)+13))).mp
    ⟨(numerator_binary u (v+1)).trans binary.symm,ternary.symm⟩
  rw [pow_add] at both
  convert both using 1 <;> ring

private theorem lower_price {u v j a : ℕ} (less : balance u v < (74:ℚ))
    (large : 19683*offset (words u v).lo+331858 ≤ mass j)
    (eqn : 2^(clocks u v)*helper j=3^(oddSteps u v)*parent request a+offset (words u v).lo) :
    22*mass j ≤ parent request a := by
  let C : ℚ := parent request a
  let T : ℚ := mass j
  let q : ℚ := offset (words u v).lo
  let d : ℚ := 2^(clocks u v)
  have dp : 0 < d := by dsimp [d]; positivity
  have one : (1:ℚ) ≤ d := by dsimp [d]; exact one_le_pow₀ (by norm_num)
  have raw : (19683:ℚ)*helper j+331858=33554432*T := by dsimp [T]; exact_mod_cast old_helper_mass j
  have eq : d*(helper j:ℚ)=(3:ℚ)^(oddSteps u v)*C+q := by dsimp [d,C,q]; exact_mod_cast eqn
  have relation : (helper j:ℚ)=balance u v*C+q/d := by
    rw [slope_is_ratio,div_mul_eq_mul_div,←add_div]
    exact (eq_div_iff dp.ne').mpr (by rwa [mul_comm (helper j:ℚ)])
  have hq : q/d ≤ q := div_le_self (by dsimp [q]; positivity) one
  have size : 19683*q+331858 ≤ T := by dsimp [q,T]; exact_mod_cast large
  have bound := mul_le_mul_of_nonneg_right less.le (show 0 ≤ C by dsimp [C]; positivity)
  rw [relation] at raw
  change (22:ℕ)*mass j ≤ parent request a
  have price : 22*T ≤ C := by
    linarith only [raw,hq,size,bound, show 0 ≤ T by dsimp [T]; positivity]
  dsimp only [C,T] at price
  exact_mod_cast price

private theorem numerator_le {u v j : ℕ} (large : numerator u v ≤ mass j) :
    numerator u v ≤ 2^(clocks u v)*helper j := by
  have h : mass j ≤ helper j := by dsimp [mass,helper]; omega
  exact large.trans (h.trans (Nat.le_mul_of_pos_left _ (by positivity)))

/-- The mass bound guaranteeing positive row indices and the lower price. -/
def massBound (u v : ℕ) : ℕ :=
  numerator u v+19683*offset (words u v).lo+331858

/-- Every sufficiently large index in the explicit cylinder gives the literal request. -/
theorem parameters_of_class {u v j : ℕ} (low : balance u (v+1)<(74:ℚ))
    (eq : j ≡ classResidue u (v+1) [MOD 3^(oddSteps u (v+1)+11)])
    (large : massBound u (v+1) ≤ mass j) :
    j%27=3 ∧ ∃ a, 22*mass j ≤ parent request a ∧
      2^(clocks u (v+1))*helper j=3^(oddSteps u (v+1))*parent request a+offset (words u (v+1)).lo := by
  have mod₃ := (ternary_modulus u v j).mp eq
  have modFull := full_modulus mod₃
  have order₀ : numerator u (v+1) ≤ mass j := by
    exact (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)).trans large
  have order := numerator_le (u := u) (v := v+1) (j := j) order₀
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_exists_eq_add order).mp modFull
  have exactEq : 2^(clocks u (v+1))*helper j =
        3^(oddSteps u (v+1))*parent request a+offset (words u (v+1)).lo := by
    change _=3^(oddSteps u (v+1))*(2041573258+1632586752*a)+offset (words u (v+1)).lo
    dsimp [numerator] at ha
    rw [ha]
    ring
  have size : 19683*offset (words u (v+1)).lo+331858 ≤ mass j := by
    have first := Nat.le_add_left (19683*offset (words u (v+1)).lo) (numerator u (v+1))
    exact (Nat.add_le_add_right first 331858).trans large
  exact ⟨index_mod27 mod₃,a,lower_price low size exactEq,exactEq⟩

/-- For each return count, the parameters give arbitrarily high genuine F6 phases. -/
theorem cofinal_class (u v H : ℕ) :
    ∃ j h w, H < h ∧ Phase j h w ∧
      j ≡ classResidue u (v+1) [MOD 3^(oddSteps u (v+1)+11)] :=
  Profile214F6TernaryPurchases.cofinal_phase_in_ternary_class H (oddSteps u (v+1)+11)
    (classResidue u (v+1))

#print axioms ternary_modulus
#print axioms parameters_of_class
#print axioms cofinal_class

end CollatzConjecture.Profile214ReceiptParameters
