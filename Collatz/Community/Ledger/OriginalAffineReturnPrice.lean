import Collatz.Community.Ledger.OriginalTernaryReturnWords

/-! # Exact numerical price of an affine original-pair return word

A realized edge satisfies Q*C+K=A*B. The accumulated offset controls
the finite exceptions when the word's multiplicative contraction falls
short of a requested tariff. -/
namespace CollatzConjecture.OriginalAffineReturnPrice

open OriginalTernaryReturnWords (Letter Path)

structure Affine where
  A : ℕ
  Q : ℕ
  K : ℕ
  posA : 0<A
  posQ : 0<Q

def Affine.Balance (f : Affine) (B C : ℕ) : Prop := f.Q*C+f.K=f.A*B

def identity : Affine := ⟨1,1,0,by decide,by decide⟩

def compose (f g : Affine) : Affine :=
  ⟨f.A*g.A,f.Q*g.Q,g.A*f.K+f.Q*g.K,Nat.mul_pos f.posA g.posA,Nat.mul_pos f.posQ g.posQ⟩

def total : List Affine → Affine
  | [] => identity
  | f::rest => compose f (total rest)

theorem compose_balance {f g : Affine} {B C Y : ℕ} (first : f.Balance B C) (next : g.Balance C Y) :
    (compose f g).Balance B Y := by
  change f.Q*g.Q*Y+(g.A*f.K+f.Q*g.K)=f.A*g.A*B
  calc _=f.Q*(g.Q*Y+g.K)+g.A*f.K := by ring
       _=g.A*(f.Q*C+f.K) := by rw [show g.Q*Y+g.K=g.A*C from next];ring
       _=_ := by rw [show f.Q*C+f.K=f.A*B from first];ring

theorem total_offset {xs : List Affine} (nonempty : xs≠[]) (positive : ∀ f∈xs, 0<f.K) :
    0<(total xs).K := by
  cases xs with
  | nil => contradiction
  | cons f rest =>
    exact Nat.add_pos_left (Nat.mul_pos (total rest).posA (positive f (by simp))) _

/-- When the letters have prime-power scales, the product price uses
the two sums of exponents over the supplied word. -/
theorem total_powers {ι : Type*} (word : List ι) (coeff : ι→Affine) (u v : ℕ)
    (a q : ι→ℕ) (la : ∀ i, (coeff i).A=u^(a i)) (lq : ∀ i, (coeff i).Q=v^(q i)) :
    (total (word.map coeff)).A=u^(word.map a).sum ∧ (total (word.map coeff)).Q=v^(word.map q).sum := by
  induction word with
  | nil => simp [total,identity]
  | cons i rest ih =>
    change (coeff i).A*(total (rest.map coeff)).A=u^(a i+(rest.map a).sum) ∧
      (coeff i).Q*(total (rest.map coeff)).Q=v^(q i+(rest.map q).sum)
    rw [la i,lq i,ih.1,ih.2,pow_add,pow_add]
    exact ⟨rfl,rfl⟩

/-- Attach numerical coefficients to any concrete list of the existing
ordinary return letters. The path keeps its original physical witnesses. -/
theorem path_balance {ι : Type*} (letter : ι→Letter) (coeff : ι→Affine)
    (sound : ∀ i {B C}, (letter i).edge B C → (coeff i).Balance B C)
    {word : List ι} {B Y : ℕ} (path : Path (word.map letter) B Y) :
    (total (word.map coeff)).Balance B Y := by
  induction word generalizing B with
  | nil =>
    cases path
    simp only [List.map_nil,total,identity,Affine.Balance,one_mul,add_zero]
  | cons i rest ih =>
    cases path with
    | cons _ _ _ head tail => exact compose_balance (sound i head) (ih tail)

/-- Exact pointwise payment, including the case M*A=Q where the
positive offset makes the comparison strict. -/
theorem Affine.price_iff {f : Affine} {M B C : ℕ} (bal : f.Balance B C) (mp : 0<M) (kp : 0<f.K) :
    M*C<B ↔ (M*f.A-f.Q)*B<M*f.K := by
  have shifted : f.Q*(M*C)+M*f.K=(M*f.A)*B := calc
    _=M*(f.Q*C+f.K) := by ring
    _=_ := by rw [show f.Q*C+f.K=f.A*B from bal];ring
  have raw : M*C<B ↔ (M*f.A)*B<f.Q*B+M*f.K := by
    rw [←shifted]
    constructor
    · exact fun h=>Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h f.posQ) _
    · exact fun h=>Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right h)
  rw [raw]
  by_cases cheap : M*f.A≤f.Q
  · rw [Nat.sub_eq_zero_of_le cheap,zero_mul]
    have p:=Nat.mul_pos mp kp
    exact ⟨fun _=>p,fun _=>(Nat.mul_le_mul_right B cheap).trans_lt (Nat.lt_add_of_pos_right p)⟩
  · have split : (M*f.A)*B=(M*f.A-f.Q)*B+f.Q*B := by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    rw [split]
    omega

theorem Affine.payment {f : Affine} {M B C : ℕ} (bal : f.Balance B C) (mp : 0<M)
    (kp : 0<f.K) (rate : M*f.A≤f.Q) : M*C<B :=
  (Affine.price_iff bal mp kp).mpr (by rw [Nat.sub_eq_zero_of_le rate,zero_mul];exact Nat.mul_pos mp kp)

/-- Above the limiting rate the largest payable input is bounded by
an explicit integer. Every realized input below this cutoff pays. -/
theorem Affine.payment_bound {f : Affine} {M B C : ℕ} (bal : f.Balance B C) (mp : 0<M)
    (kp : 0<f.K) (expensive : f.Q<M*f.A) :
    M*C<B ↔ B≤(M*f.K-1)/(M*f.A-f.Q) := by
  rw [Affine.price_iff bal mp kp,Nat.le_div_iff_mul_le (by omega)]
  rw [Nat.mul_comm B]
  have positive:=Nat.mul_pos mp kp
  omega

/-- On any cofinal family of actual paths the multiplicative price
test is both necessary and sufficient for every path to pay. -/
theorem Affine.every_iff {f : Affine} {M : ℕ} {R : ℕ→ℕ→Prop} (mp : 0<M) (kp : 0<f.K)
    (sound : ∀ {B C}, R B C → f.Balance B C) (large : ∀ L, ∃ B C, L<B ∧ R B C) :
    (∀ B C, R B C → M*C<B) ↔ M*f.A≤f.Q := by
  constructor
  · intro all
    by_contra! expensive
    obtain ⟨B,C,big,h⟩:=large ((M*f.K-1)/(M*f.A-f.Q))
    exact big.not_ge ((Affine.payment_bound (sound h) mp kp expensive).mp (all B C h))
  · exact fun rate _ _ h=>Affine.payment (sound h) mp kp rate

/-- Requiring only arbitrarily large paid paths gives the same exact rate. -/
theorem Affine.cofinal_iff {f : Affine} {M : ℕ} {R : ℕ→ℕ→Prop} (mp : 0<M) (kp : 0<f.K)
    (sound : ∀ {B C}, R B C → f.Balance B C) (large : ∀ L, ∃ B C, L<B ∧ R B C) :
    (∀ L, ∃ B C, L<B ∧ R B C ∧ M*C<B) ↔ M*f.A≤f.Q := by
  constructor
  · intro some
    by_contra! expensive
    obtain ⟨B,C,big,h,pay⟩:=some ((M*f.K-1)/(M*f.A-f.Q))
    exact big.not_ge ((Affine.payment_bound (sound h) mp kp expensive).mp pay)
  · intro rate L
    obtain ⟨B,C,big,h⟩:=large L
    exact ⟨B,C,big,h,Affine.payment (sound h) mp kp rate⟩

/-- The actual generic return-word language already has cofinal paths,
so its complete numerical price needs only the per-letter equations. -/
theorem word_price {ι : Type*} (letter : ι→Letter) (coeff : ι→Affine)
    (sound : ∀ i {B C}, (letter i).edge B C → (coeff i).Balance B C)
    {word : List ι} {M : ℕ} (mp : 0<M) (nonempty : word≠[])
    (positive : ∀ i∈word, 0<(coeff i).K) :
    let f:=total (word.map coeff)
    (∀ B C, Path (word.map letter) B C → M*C<B) ↔ M*f.A≤f.Q := by
  apply Affine.every_iff mp
  · apply total_offset (fun h=>nonempty (List.map_eq_nil_iff.mp h))
    intro f hf
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hf
    exact positive i hi
  · exact fun p=>path_balance letter coeff sound p
  · intro L
    obtain ⟨B,C,big,_,_,_,p,_⟩:=OriginalTernaryReturnWords.cofinal (word.map letter) 2 1
      (by decide) (by decide) L
    exact ⟨B,C,big,p⟩

/-- Including the identity word explicitly handles its zero offset.
With a positive tariff its equal parent and child never pay strictly. -/
theorem word_price_all {ι : Type*} (letter : ι→Letter) (coeff : ι→Affine)
    (sound : ∀ i {B C}, (letter i).edge B C → (coeff i).Balance B C)
    {word : List ι} {M : ℕ} (mp : 0<M) (positive : ∀ i∈word, 0<(coeff i).K) :
    let f:=total (word.map coeff)
    (∀ B C, Path (word.map letter) B C → M*C<B) ↔ M*f.A≤f.Q ∧ word≠[] := by
  by_cases empty : word=[]
  · subst word
    constructor
    · intro paid
      have atOne:=paid 1 1 (.nil 1)
      rw [Nat.mul_one] at atOne
      omega
    · exact fun h=>False.elim (h.2 rfl)
  · exact (word_price letter coeff sound mp empty positive).trans ⟨fun h=>⟨h,empty⟩,And.left⟩

/-- A common ratio bound on individual rules multiplies along a word. -/
theorem total_rate {u v : ℕ} (xs : List Affine) (rates : ∀ f∈xs, v*f.A≤u*f.Q) :
    v^xs.length*(total xs).A≤u^xs.length*(total xs).Q := by
  induction xs with
  | nil => simp [total,identity]
  | cons f rest ih =>
    have head:=rates f (by simp)
    have tail:=ih (fun g hg=>rates g (by simp [hg]))
    change v^(rest.length+1)*(f.A*(total rest).A)≤u^(rest.length+1)*(f.Q*(total rest).Q)
    calc _=(v*f.A)*(v^rest.length*(total rest).A) := by rw [pow_succ];ring
         _≤(u*f.Q)*(u^rest.length*(total rest).Q) := Nat.mul_le_mul head tail
         _=_ := by rw [pow_succ];ring

abbrev tariff : ℕ := 1769481
abbrev weakA : ℕ := 2^22
abbrev weakQ : ℕ := 3^14

private theorem persist {n m : ℕ} (earlier : n ≤ m) (fit : tariff*weakA^n≤weakQ^n) :
    tariff*weakA^m≤weakQ^m := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le earlier
  calc _=(tariff*weakA^n)*weakA^j := by rw [pow_add];ring
       _≤weakQ^n*weakQ^j := Nat.mul_le_mul fit (Nat.pow_le_pow_left (by decide) _)
       _=_ := (pow_add _ _ _).symm

/-- Exact first length for the weakest of the four physical contractions. -/
theorem weakest_threshold (n : ℕ) : tariff*weakA^n≤weakQ^n ↔ 110≤n := by
  constructor
  · intro fit
    by_contra! short
    exact (by decide +kernel : ¬tariff*weakA^109≤weakQ^109) (persist (by omega) fit)
  · exact fun long=>persist long (by decide +kernel)

/-- All words of length at least 110 whose rates are bounded by 2^22/3^14
meet the full tariff, irrespective of the order of the rules. -/
theorem uniform_rate (xs : List Affine) (rates : ∀ f∈xs, weakQ*f.A≤weakA*f.Q)
    (long : 110≤xs.length) : tariff*(total xs).A≤(total xs).Q := by
  have fit:=(weakest_threshold xs.length).mpr long
  have all:=total_rate xs rates
  have scaled : weakA^xs.length*(tariff*(total xs).A)≤weakA^xs.length*(total xs).Q := calc
    _=(tariff*weakA^xs.length)*(total xs).A := by ring
    _≤weakQ^xs.length*(total xs).A := Nat.mul_le_mul_right _ fit
    _≤_ := all
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

#print axioms word_price
#print axioms Affine.payment_bound
#print axioms weakest_threshold
#print axioms uniform_rate
end CollatzConjecture.OriginalAffineReturnPrice
