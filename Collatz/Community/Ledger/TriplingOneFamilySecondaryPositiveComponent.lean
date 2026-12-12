import Collatz.Community.Ledger.TriplingOneFamilyReducedPositiveComponent

/-! Arithmetic of the secondary singular germ. Word/price/model bridges are
explicit premises. No conclusion about an unrestricted Collatz proof method.
-/
namespace CollatzConjecture.OneFamilySecondaryPositiveComponent
open OneFamilyReducedPositiveComponent

private theorem small_pow (n : ℕ) :
    (0:ℚ)<(2/3:ℚ)^n ∧ (2/3:ℚ)^n≤1 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; constructor <;> nlinarith [ih.1,ih.2]

private theorem small_pow_strict {n : ℕ} (hn : 0<n) : (2/3:ℚ)^n<1 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  rw [pow_succ]; have h := small_pow k; nlinarith [h.2]

private theorem small_pow_injective {a b : ℕ}
    (he : (2/3:ℚ)^a=(2/3:ℚ)^b) : a=b := by
  have strict {i j : ℕ} (hij : i<j) : (2/3:ℚ)^j<(2/3:ℚ)^i := by
    obtain ⟨d,hd⟩ : ∃ d, j=i+(d+1) := ⟨j-i-1,by omega⟩
    rw [hd,pow_add]
    have pos := (small_pow i).1
    have lt := small_pow_strict (n:=d+1) (by omega)
    exact (mul_lt_mul_of_pos_left lt pos).trans_eq (mul_one _)
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact (ne_of_lt (strict h)) he.symm
  · exact (ne_of_lt (strict h)) he

/-- Sharp arithmetic classification at the denominator-clearing boundary.
The correction is the sum of the suffix factors contributed by D letters. -/
theorem boundary_classifier (h r m b u : ℕ) (hh : 0<h) (cap : u≤152)
    (c : ℚ) (cpos : 0≤c) (cbound : c≤((3:ℚ)^m-1)/2)
    (czero : m=0 → c=0) (cone : m=1 → c=(2/3:ℚ)^b)
    (shape : (u:ℚ)+1=(3:ℚ)^m*(51*3^r+3^r*(2/3)^h/3)-c) :
    r=0 ∧ m=1 ∧ u=152 ∧ b=h := by
  have ep := (small_pow h).1
  have elt := small_pow_strict hh
  have mp : (1:ℚ)≤3^m := one_le_pow₀ (by norm_num)
  have rp : (1:ℚ)≤3^r := one_le_pow₀ (by norm_num)
  have uq : (u:ℚ)≤152 := by exact_mod_cast cap
  have rz : r=0 := by
    by_contra nz
    have rr : (3:ℚ)≤3^r := calc
      (3:ℚ)=3^1 := by norm_num
      _≤3^r := pow_le_pow_right₀ (by norm_num) (by omega)
    have mr := mul_le_mul_of_nonneg_left rr (by positivity : (0:ℚ)≤3^m)
    have bonus : (0:ℚ)<3^m*3^r*(2/3)^h := by positivity
    nlinarith
  rw [rz,pow_zero,mul_one,one_mul] at shape
  have mpos : 0<m := by
    by_contra nh
    have mz : m=0 := by omega
    have cz := czero mz
    rw [mz,pow_zero,one_mul,cz,sub_zero] at shape
    have ul : (50:ℚ)<u := by linarith
    have uh : (u:ℚ)<51 := by linarith
    have ul' : 50<u := by exact_mod_cast ul
    have uh' : u<51 := by exact_mod_cast uh
    omega
  have msmall : m≤1 := by
    by_contra! nh
    have mm : (9:ℚ)≤3^m := calc
      (9:ℚ)=3^2 := by norm_num
      _≤3^m := pow_le_pow_right₀ (by norm_num) (by omega)
    have bonus : (0:ℚ)<3^m*(2/3)^h := by positivity
    nlinarith
  have mo : m=1 := by omega
  have ce := cone mo
  rw [mo,pow_one,ce] at shape
  have bp := small_pow b
  have ul : (151:ℚ)<u := by nlinarith [bp.2]
  have uh : (u:ℚ)<153 := by nlinarith [bp.1]
  have ul' : 151<u := by exact_mod_cast ul
  have uh' : u<153 := by exact_mod_cast uh
  have ue : u=152 := by omega
  have pe : (2/3:ℚ)^b=(2/3:ℚ)^h := by rw [ue] at shape; norm_num at shape; linarith
  exact ⟨rz,mo,ue,small_pow_injective pe⟩

private theorem two_mod_three (h : ℕ) : (2:ℤ)^h%3=1 ∨ (2:ℤ)^h%3=2 := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [pow_succ,Int.mul_emod]
    rcases ih with he|he <;> rw [he] <;> norm_num

/-- The sole price-compatible early contact cannot be 3-integral: any
putative denominator prime to 3 contradicts this cleared equation. -/
theorem early_denominator_impossible (h : ℕ) (hh : 0<h) (a b : ℤ)
    (unit : b%3≠0) : b*(151*3^h+2^h) ≠ 2*3^h*a := by
  intro same
  have p3 : (3:ℤ)^h%3=0 := by
    obtain ⟨k,hk⟩ : ∃ k,h=k+1 := ⟨h-1,by omega⟩
    rw [hk,pow_succ,Int.mul_emod]; norm_num
  have hm := congrArg (fun z : ℤ => z%3) same
  rw [Int.mul_emod b (151*3^h+2^h),Int.add_emod,
      Int.mul_emod 151 (3^h),p3,
      Int.mul_emod (2*3^h) a,Int.mul_emod 2 (3^h),p3] at hm
  rcases two_mod_three h with p2|p2 <;> rw [p2] at hm <;> norm_num at hm
  · omega
  · have lo : 0≤b%3 := Int.emod_nonneg _ (by norm_num)
    have hi : b%3<3 := Int.emod_lt_of_pos _ (by norm_num)
    omega

def tail152 : List ℕ := [76,38,19,29,44,22,11,17,26,13,20,10,5,8,4,2,1]
private theorem tail_closed : ∀ n∈tail152, shortcut n∈tail152 := by decide +kernel
private theorem small_closed : ∀ n∈smallOrbit, shortcut n∈smallOrbit := by decide +kernel

theorem orbit_add (a b n : ℕ) : orbit (a+b) n=orbit b (orbit a n) := by
  induction a generalizing n with
  | zero => simp [orbit]
  | succ a ih => simpa [Nat.succ_add,orbit] using ih (shortcut n)

theorem orbit89_eq152_iff (j : ℕ) : orbit j 89=152 ↔ j=4 := by
  by_cases hj : j<5
  · interval_cases j <;> norm_num [orbit,shortcut]
  · obtain ⟨k,hk⟩ : ∃ k,j=5+k := ⟨j-5,by omega⟩
    rw [hk,orbit_add]
    have hm := orbit_mem tail_closed k (by decide : 76∈tail152)
    have ne : orbit k 76≠152 := fun e => (by decide : 152∉tail152) (e ▸ hm)
    norm_num [orbit,shortcut] at ⊢
    constructor
    · intro h; exact False.elim (ne h)
    · intro h; omega

theorem offered_hit152 {g j : ℕ} (hg : g=1 ∨ g=8 ∨ g=89)
    (hit : orbit j g=152) : g=89 ∧ j=4 := by
  rcases hg with rfl|rfl|rfl
  · have h := orbit_mem small_closed j (by decide : 1∈smallOrbit)
    exact False.elim ((by decide : 152∉smallOrbit) (hit ▸ h))
  · have h := orbit_mem small_closed j (by decide : 8∈smallOrbit)
    exact False.elim ((by decide : 152∉smallOrbit) (hit ▸ h))
  · exact ⟨rfl,(orbit89_eq152_iff j).mp hit⟩

theorem four_inverse_letters (a b c d : Bool) :
    undo [a,b,c,d] 152=89 ↔ a=false ∧ b=false ∧ c=true ∧ d=false := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [undo,twice,invOdd]

theorem unique_secondary_contact (h r m b u g j : ℕ) (hh : 0<h)
    (c : ℚ) (cpos : 0≤c) (cbound : c≤((3:ℚ)^m-1)/2)
    (czero : m=0 → c=0) (cone : m=1 → c=(2/3:ℚ)^b)
    (shape : (u:ℚ)+1=(3:ℚ)^m*(51*3^r+3^r*(2/3)^h/3)-c)
    (later : orbit j g=u) (gate : g=1 ∨ g=8 ∨ g=89) :
    r=0 ∧ m=1 ∧ u=152 ∧ b=h ∧ g=89 ∧ j=4 := by
  have cap : u≤152 := later ▸ offered_orbit_bound gate
  obtain ⟨rz,mo,ue,be⟩ := boundary_classifier h r m b u hh cap c cpos cbound czero cone shape
  obtain ⟨ge,je⟩ := offered_hit152 gate (later.trans ue)
  exact ⟨rz,mo,ue,be,ge,je⟩

/-- The only slope-compatible contact before denominator clearing. -/
theorem early_price_classifier (r m d : ℕ) (dp : 0<d)
    (cap : (3:ℚ)^(r+1+m)*(3/2)^d≤16/3) : r=0 ∧ m=0 ∧ d=1 := by
  have a3 : (3:ℚ)≤3^(r+1+m) := calc
    (3:ℚ)=3^1 := by norm_num
    _≤_ := pow_le_pow_right₀ (by norm_num) (by omega)
  have d15 : (3/2:ℚ)≤(3/2)^d := calc
    (3/2:ℚ)=(3/2)^1 := by norm_num
    _≤_ := pow_le_pow_right₀ (by norm_num) dp
  have rmzero : r+m=0 := by
    by_contra nz
    have a9 : (9:ℚ)≤3^(r+1+m) := calc
      (9:ℚ)=3^2 := by norm_num
      _≤_ := pow_le_pow_right₀ (by norm_num) (by omega)
    have lo := mul_le_mul a9 d15 (by norm_num : (0:ℚ)≤3/2)
      (by positivity : (0:ℚ)≤3^(r+1+m))
    nlinarith
  have done : d=1 := by
    by_contra nz
    have d225 : (9/4:ℚ)≤(3/2)^d := calc
      (9/4:ℚ)=(3/2)^2 := by norm_num
      _≤_ := pow_le_pow_right₀ (by norm_num) (by omega)
    have lo := mul_le_mul a3 d225 (by norm_num : (0:ℚ)≤9/4)
      (by positivity : (0:ℚ)≤3^(r+1+m))
    nlinarith
  exact ⟨by omega,by omega,done⟩

theorem rise_add_nat (a b : ℕ) (x : ℚ) : rise (a+b) x=rise a (rise b x) := by
  induction a with
  | zero => simp [rise]
  | succ a ih => simp [Nat.succ_add,rise,ih]

def secondarySeed (h : ℕ) (f : ℚ) : ℚ := rise (h+2) (4*f-1)/2

theorem seed_return (h : ℕ) (f : ℚ) :
    undo (List.replicate h false) (twice (secondarySeed h f))=rise 2 (4*f-1) := by
  have hh : twice (secondarySeed h f)=rise (h+2) (4*f-1) := by
    dsimp [twice,secondarySeed]; ring
  rw [hh,rise_add_nat]
  simpa only [List.length_replicate] using
    no_double_exact (List.replicate h false) (rise 2 (4*f-1)) (by simp)

theorem full_return_is_original (h : ℕ) (f : ℚ) :
    invOdd (twice (invOdd (invOdd
      (undo (List.replicate h false) (twice (secondarySeed h f)))))) =
      9*((16*f-2)/27)-1 := by
  rw [seed_return]
  dsimp [rise,oddStep,invOdd,twice]
  ring

#print axioms boundary_classifier
#print axioms early_denominator_impossible
#print axioms unique_secondary_contact
#print axioms early_price_classifier
#print axioms full_return_is_original
end CollatzConjecture.OneFamilySecondaryPositiveComponent
