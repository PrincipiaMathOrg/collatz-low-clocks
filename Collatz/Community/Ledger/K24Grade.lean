import Collatz.Community.Ledger.K24Delta
import Collatz.Ledger.ShortcutOffsetDecode
import Collatz.Ledger.MatchedCrestBudget

/-! An exact boundary for the fixed-odd-count interval test. -/
namespace CollatzConjecture.K24Grade
open Function K24Delta
open NativeUpperPathAPI (Form Match value)
set_option maxHeartbeats 2200000
set_option Elab.async false

def Hit (t m v z : ℕ) : Prop := shortcutStep^[t] v = z ∧ odds t v = m

/-- Denominator-free fixed-grade test, with all subtractions moved
to avoid false positives at negative displacements. -/
def Band (t m v z : ℕ) : Prop :=
  3^m*(v+1) ≤ 2^t*z+2^m ∧ 2^t*(z+1) ≤ 3^m*(v+2^(t-m))

theorem count (t v : ℕ) : odds t v = shortcutOddCount t v := by
  apply Nat.pow_right_injective (by decide : 1 < 3)
  dsimp only
  rw [←slope,shortcutSlope_eq_three_pow]

theorem decode (t m v z : ℕ) : Hit t m v z ↔
    3^m*(v+1) ≤ 2^t*(z+1) ∧
    shortcutOffsetDecode t m (2^t*(z+1)-3^m*(v+1)) = true := by
  rw [Hit,count,shortcutOffsetDecode_common_endpoint_iff]

theorem bottom {t m c : ℕ} (p : ShiftedShortcutRecipe t m c) :
    2^t ≤ 2^m+c := by
  induction p with
  | nil => decide
  | @odd t m c _ ih => rw [pow_succ,pow_succ]; omega
  | @even t m c _ ih =>
    have : (2:ℕ)^m ≤ 3^m := Nat.pow_le_pow_left (by decide) _
    rw [pow_succ]
    omega

theorem bounds {t m v z : ℕ} (p : Hit t m v z) : m ≤ t ∧ Band t m v z := by
  rw [Hit,count] at p
  rcases p with ⟨rfl,rfl⟩
  have lo := bottom (shortcutOffsetRecipe_actual t v)
  have hi := shortcutShiftedCorrection_le_even_slot_budget t v
  have eq := shortcutShifted_affine t v
  rw [shortcutSlope_eq_three_pow,mul_add,mul_one] at eq
  have pos : 0 < 2^(t-shortcutOddCount t v) := by positivity
  rw [Nat.mul_sub,mul_one] at hi
  have hl : 3^shortcutOddCount t v ≤ 3^shortcutOddCount t v * 2^(t-shortcutOddCount t v) :=
    Nat.le_mul_of_pos_right _ pos
  refine ⟨shortcutOddCount_le t v, ?_, ?_⟩
  · omega
  · rw [mul_add (3^_),mul_add (2^_),mul_one]
    rw [mul_add (3^_),mul_one] at eq
    omega

theorem integral {t m v z : ℕ} (mt : m ≤ t) : Band t m v z ↔
    3^m*v+(3^m-2^m) ≤ 2^t*z ∧ 2^t*z ≤ 3^m*v+2^(t-m)*(3^m-2^m) := by
  have a : (2:ℕ)^m ≤ 3^m := Nat.pow_le_pow_left (by decide) _
  have b : 2^(t-m)*2^m = (2:ℕ)^t := by rw [←pow_add,Nat.sub_add_cancel mt]
  have c := Nat.mul_le_mul_left ((2:ℕ)^(t-m)) a
  simp only [Band,mul_add,mul_one,Nat.mul_sub,mul_comm (3^m) (2^(t-m))]
  omega

theorem two {m v z : ℕ} (hm : m ≤ 2) : Hit 2 m v z ↔ Band 2 m v z := by
  refine ⟨fun p => (bounds p).2,fun p => ?_⟩
  interval_cases m <;>
    norm_num [Band,Hit,odds,bit,shortcutStep,Nat.even_iff,iterate_succ_apply] at * <;>
    split_ifs <;> omega

theorem three : Band 3 1 7 3 ∧ ¬ Hit 3 1 7 3 := by
  norm_num [Band,Hit,odds,bit,shortcutStep,Nat.even_iff,iterate_succ_apply]

theorem pureEven (t : ℕ) : ShiftedShortcutRecipe t 0 (2^t-1) := by
  induction t with
  | zero => exact .nil
  | succ t ih =>
    have p : 0 < 2^t := by positivity
    convert ShiftedShortcutRecipe.even ih using 1
    rw [pow_succ,pow_zero]
    omega

theorem pureOdd (t : ℕ) : ShiftedShortcutRecipe t t 0 := by
  induction t with
  | zero => exact .nil
  | succ t ih => exact .odd ih

theorem pure {t m v z : ℕ} (edge : m=0 ∨ m=t) (h : Band t m v z) :
    Hit t m v z := by
  rw [Hit,count]
  rcases edge with rfl|rfl
  · have u := (integral (Nat.zero_le _) ).mp h
    simp only [pow_zero,one_mul,Nat.sub_self,mul_zero,add_zero] at u
    have pos : 0 < 2^t := by positivity
    have a : 2^t*(z+1)=3^0*(v+1)+(2^t-1) := by
      rw [mul_add,mul_one,pow_zero,one_mul];omega
    have p := (pureEven t).realizes a
    exact ⟨p.1,p.2.1⟩
  · simp only [Band,Nat.sub_self,pow_zero] at h
    have a : 2^m*(z+1)=3^m*(v+1)+0 := by
      simp only [mul_add,mul_one,add_zero] at h ⊢
      omega
    have p := (pureOdd m).realizes a
    exact ⟨p.1,p.2.1⟩

/-- Every proposed integer displacement is arithmetically feasible,
even with both endpoints positive. -/
theorem lift (t m d : ℕ) : ∃ v z : ℕ, 0<v ∧ 0<z ∧ 2^t*z=3^m*v+d := by
  induction t with
  | zero => exact ⟨1,3^m*1+d,by decide,by positivity,by simp⟩
  | succ t ih =>
    obtain ⟨v,z,hv,hz,e⟩:=ih
    by_cases p : Even z
    · rw [Nat.even_iff] at p
      refine ⟨v,z/2,hv,by omega,?_⟩
      rw [pow_succ,mul_assoc,show 2*(z/2)=z by omega,e]
    · have odd : Odd (3^m : ℕ) := (by decide : Odd (3:ℕ)).pow
      have a := (Nat.not_even_iff_odd.mp p).add_odd odd
      rw [Nat.even_iff] at a
      have pos : 0 < 3^m := by positivity
      refine ⟨v+2^t,(z+3^m)/2,by positivity,by omega,?_⟩
      rw [pow_succ,mul_assoc,show 2*((z+3^m)/2)=z+3^m by omega,mul_add,e]
      ring

theorem nextGap {t m v z : ℕ} (hm : 2 ≤ m) (mt : m<t)
    (e : 2^t*z=3^m*v+(3^m-2^m+1)) : Band t m v z ∧ ¬Hit t m v z := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have a : (2:ℕ)^m+1 < 3^m := by
    clear e mt
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ,pow_succ];omega
  have b : 2 ≤ (2:ℕ)^(j.succ-m) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ j+1-m by omega)
  constructor
  · rw [integral mt.le,e]
    have c := Nat.mul_le_mul_right (3^m-2^m) b
    omega
  · intro p
    have o : Odd (3^m:ℕ) := (by decide : Odd (3:ℕ)).pow
    have ev : Even (2^m:ℕ) := by
      obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
      rw [pow_succ'];exact even_two_mul _
    have pv : Even v := by
      by_contra hn
      have w := o.mul (Nat.not_even_iff_odd.mp hn)
      rw [pow_succ',mul_assoc] at e
      rw [Nat.even_iff] at ev
      rw [Nat.odd_iff] at o w
      omega
    simp only [Hit,iterate_succ_apply,odds,bit,pv,ite_true,zero_add] at p
    have tail : Hit j m (shortcutStep v) z := p
    have f := ((integral (bounds tail).1).mp (bounds tail).2).1
    have u : 2*shortcutStep v=v := by
      simp only [shortcutStep,ite_eq_left pv]
      rw [Nat.even_iff] at pv
      omega
    have h : 2*(3^m*shortcutStep v)=3^m*v := by rw [mul_left_comm,u]
    rw [pow_succ',mul_assoc] at e
    omega

theorem firstGap {t v z : ℕ} (ht : 3 ≤ t)
    (e : 2^t*z=3*v+3) : Band t 1 v z ∧ ¬Hit t 1 v z := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have b : 2^2 ≤ (2:ℕ)^j :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ j by omega)
  constructor
  · rw [integral (by omega),pow_one,pow_one,Nat.succ_sub_one]
    rw [show (3:ℕ)-2=1 by decide,mul_one]; omega
  · intro p
    rw [pow_succ',mul_assoc] at e
    have pv : ¬Even v := by rw [Nat.even_iff];omega
    simp only [Hit,iterate_succ_apply,odds,bit,pv,ite_false] at p
    have tail : Hit j 0 (shortcutStep v) z := ⟨p.1,by have := p.2;omega⟩
    have f := (integral (bounds tail).1).mp (bounds tail).2
    simp only [pow_zero,one_mul,Nat.sub_self,mul_zero,add_zero] at f
    have u : 2*shortcutStep v=3*v+1 := by
      simp only [shortcutStep,ite_eq_right pv]
      rw [Nat.even_iff] at pv
      omega
    omega

theorem failure {t m : ℕ} (ht : 3 ≤ t) (hm : 0 < m) (mt : m < t) :
    ∃ v z : ℕ, 0<v ∧ 0<z ∧ Band t m v z ∧ ¬Hit t m v z := by
  by_cases h : m=1
  · subst m
    obtain ⟨v,z,x,y,p⟩ := lift t 1 3
    rw [pow_one] at p
    exact ⟨v,z,x,y,firstGap ht p⟩
  · obtain ⟨v,z,x,y,p⟩ := lift t m (3^m-2^m+1)
    exact ⟨v,z,x,y,nextGap (by omega) mt p⟩

theorem exact_iff {t m : ℕ} (mt : m ≤ t) :
    (∀ v z, Band t m v z → Hit t m v z) ↔ t≤2 ∨ m=0 ∨ m=t := by
  constructor
  · intro h
    by_contra! p
    obtain ⟨v,z,_,_,b,n⟩ := failure (by omega : 3 ≤ t) (by omega : 0 < m) (by omega)
    exact n (h v z b)
  · intro h v z b
    by_cases p : m=0 ∨ m=t
    · exact pure p b
    · have : t=2 := by omega
      subst t
      exact (two mt).mpr b

/-- Reconstruct the intercept at the actual address from its cached prefix. -/
def start (f : Form) (r h : ℕ) : ℕ :=
  intercept (r%2^h) h f + coeff (r%2^h) h f * (r/2^h)

theorem expand {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q) (r h : ℕ) :
    intercept r h f=start f r h ∧ coeff r h f=coeff (r%2^h) h f := by
  have v := (periodic hs 0 (r%2^h) h (r/2^h))
  rw [Nat.mod_add_div] at v
  refine ⟨?_,v.2⟩
  have u := v.1
  rw [C,C,v.2] at u
  have pos : (coeff (r%2^h) h f:ℚ) ≠ 0 := by rw [coeff_eq hs];positivity
  have e : (r:ℚ) = ↑(r%2^h) + (2:ℚ)^h*↑(r/2^h) := by
    exact_mod_cast (Nat.mod_add_div r (2^h)).symm
  have a : (intercept r h f:ℚ) =
      ↑(intercept (r%2^h) h f) + (coeff (r%2^h) h f:ℚ) * ↑(r/2^h) := by
    apply mul_left_cancel₀ (show (2:ℚ)^h≠0 by positivity)
    rw [e] at u
    field_simp at u
    linarith
  exact_mod_cast a

theorem divisible {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q) (h : ℕ) :
    2^(f.e+h)*(f.s*2^h/2^(f.e+h))=f.s*2^h := by
  have w : f.s*2^h=2^(f.e+h)*3^q := by rw [hs,pow_add];ring
  rw [w,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem extend {f : Form} {q : ℕ} (hs : f.s=2^f.e*3^q) (r h t : ℕ) :
    intercept r (h+t) f=shortcutStep^[t] (start f r h) ∧
    coeff r (h+t) f=coeff (r%2^h) h f*3^odds t (start f r h) := by
  rw [←(expand hs r h).1,←(expand hs r h).2]
  constructor
  · rw [intercept,intercept,←add_assoc,add_comm (f.e+h),iterate_add_apply]
  · have w (d : ℕ) : f.s*2^d/2^(f.e+d)=3^q := by
      rw [show f.s*2^d=2^(f.e+d)*3^q by rw [hs,pow_add];ring,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    rw [coeff,coeff,w,w,←add_assoc,slope_add,slope t,intercept]
    ring

/-- When both affine ports have the indicated form, a free edge is exactly
a single ordinary shortcut endpoint and odd-count query. -/
theorem contact {f g : Form} {q w r h t k l : ℕ} (hs : f.s=2^f.e*3^q)
    (gs : g.s=2^g.e*3^w) (a : coeff (r%2^h) h f=3^k)
    (b : coeff r (h+t) g=3^l) :
    Match r (h+t) f g ↔ k≤l ∧ Hit t (l-k) (start f r h) (intercept r (h+t) g) := by
  have ⟨x,y⟩:=extend hs r h t
  rw [a,←pow_add] at y
  change (_ ∧ _ ∧ intercept r (h+t) f=intercept r (h+t) g ∧
    coeff r (h+t) f=coeff r (h+t) g) ↔ _
  rw [x,y,b]
  constructor
  · rintro ⟨_,_,eq,s⟩
    have e : k+odds t (start f r h)=l :=
      Nat.pow_right_injective (by decide : 1 < 3) s
    exact ⟨by omega,eq,by omega⟩
  · rintro ⟨kl,eq,s⟩
    exact ⟨divisible hs _,divisible gs _,eq,by rw [s,Nat.add_sub_of_le kl]⟩

def Screen (t k l v z : ℕ) : Prop := k≤l ∧ l-k≤t ∧ Band t (l-k) v z

theorem necessary {f g : Form} {q w r h t k l : ℕ} (hs : f.s=2^f.e*3^q)
    (gs : g.s=2^g.e*3^w) (a : coeff (r%2^h) h f=3^k)
    (b : coeff r (h+t) g=3^l) (p : Match r (h+t) f g) :
    Screen t k l (start f r h) (intercept r (h+t) g) := by
  have c:=(contact hs gs a b).mp p
  exact ⟨c.1,bounds c.2⟩

theorem finish {f g : Form} {q w r h t k l : ℕ} (hs : f.s=2^f.e*3^q)
    (gs : g.s=2^g.e*3^w) (a : coeff (r%2^h) h f=3^k)
    (b : coeff r (h+t) g=3^l) (cut : t≤2 ∨ l-k=0 ∨ l-k=t) :
    Match r (h+t) f g ↔ Screen t k l (start f r h) (intercept r (h+t) g) := by
  refine ⟨necessary hs gs a b,?_⟩
  rintro ⟨kl,mt,p⟩
  exact (contact hs gs a b).mpr ⟨kl,(exact_iff mt).mpr cut _ _ p⟩

#print axioms bounds
#print axioms integral
#print axioms two
#print axioms three
#print axioms exact_iff
#print axioms decode
#print axioms necessary
#print axioms finish
end CollatzConjecture.K24Grade
