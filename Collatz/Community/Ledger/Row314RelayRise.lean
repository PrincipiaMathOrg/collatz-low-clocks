import Collatz.Basic

/-!
An elementary leading-digit lemma. Each positive x has a binary multiple
beginning with any prescribed finite nonzero string of ternary digits.
No real logarithms or equidistribution estimates are used.
-/
namespace CollatzConjecture.Row314RelayRise
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

variable {t a b c d x n m j k : ℕ}

def base (n : ℕ) := 3 ^ Nat.log 3 (2^n)

def bucket (t n : ℕ) := t*2^n / base n

theorem bounds (n : ℕ) : 0<base n ∧ base n≤2^n ∧ 2^n<3*base n := by
  unfold base
  refine ⟨by positivity, Nat.pow_log_le_self _ (by positivity), ?_⟩
  rw [←pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem bin_lt (p : 0<t) (n : ℕ) : bucket t n < 3*t := by
  rw [bucket,Nat.div_lt_iff_lt_mul (bounds n).1]
  have h:=Nat.mul_lt_mul_of_pos_left (bounds n).2.2 p
  convert h using 1
  ring

theorem collision (p : 0<t) : ∃ i j : ℕ, i<j ∧ bucket t i=bucket t j := by
  let f : Fin (3*t+1) → Fin (3*t) := fun i => ⟨_,bin_lt p i.val⟩
  have r : ¬Function.Injective f := by
    intro h
    have w:=Fintype.card_le_of_injective f h
    simp only [Fintype.card_fin] at w
    omega
  have exists_pair : ∃ i j, f i=f j ∧ i≠j := by
    by_contra no
    exact r fun i j eq => Classical.byContradiction fun ne => no ⟨i,j,eq,ne⟩
  obtain ⟨i,j,h,ne⟩:=exists_pair
  have e : bucket t i.val=bucket t j.val := congrArg Fin.val h
  have v : i.val≠j.val := fun a => ne (Fin.ext a)
  rcases lt_or_gt_of_ne v with y|y
  · exact ⟨_,_,y,e⟩
  exact ⟨_,_,y,e.symm⟩

theorem bracket (h : bucket t n=bucket t m) :
    t*2^n*base m < (t+1)*2^m*base n := by
  have a : t*2^n < (bucket t n+1)*base n := by
    exact (Nat.div_lt_iff_lt_mul (bounds n).1).mp (Nat.lt_succ_self _)
  have b : (bucket t m+1)*base m ≤ (t+1)*2^m := by
    rw [Nat.add_mul,Nat.add_mul t,one_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (bounds m).2.1
  rw [h] at a
  calc
    _ < (bucket t m+1)*base n*base m := Nat.mul_lt_mul_of_pos_right a (bounds m).1
    _ = (bucket t m+1)*base m*base n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ b

theorem powers (p : 0<t) : ∃ a b : ℕ, 0<a ∧ 2^a≠3^b ∧
    t*2^a<(t+1)*3^b ∧ t*3^b<(t+1)*2^a := by
  obtain ⟨i,j,lt,e⟩:=collision p
  have r : Nat.log 3 (2^i) ≤ Nat.log 3 (2^j) :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) lt.le)
  obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le lt.le
  obtain ⟨b,hb⟩:=Nat.exists_eq_add_of_le r
  have u : 2^j=2^i*2^a := by rw [ha,pow_add]
  have v : base j=base i*3^b := by unfold base;rw [hb,pow_add]
  have c : 0 < 2^i*base i := Nat.mul_pos (by positivity) (bounds i).1
  have l:=bracket e
  have h:=bracket e.symm
  rw [u,v] at l h
  refine ⟨a,b,by omega,?_,?_,?_⟩
  · have y : 3^b%2=1 := by
      clear h l v hb
      induction b with
      | zero => rfl
      | succ b ih => rw [pow_succ,Nat.mul_mod,ih]
    have z : 2^a%2=0 := by
      have g : 0<a := by omega
      obtain ⟨k,hg⟩:=Nat.exists_eq_succ_of_ne_zero g.ne'
      rw [hg,pow_succ,Nat.mul_mod];simp
    intro eq
    rw [eq,y] at z
    contradiction
  · apply (Nat.mul_lt_mul_left c).mp
    convert h using 1 <;> ring
  apply (Nat.mul_lt_mul_left c).mp
  convert l using 1 <;> ring

theorem grow (h : b<a) (p : 0<b) (n : ℕ) :
    (b+n)*b^n ≤ b*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (b+n)*b^n*(b+1) := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (n*b^n)]
      _ ≤ b*a^n*a := Nat.mul_le_mul ih h
      _ = _ := by rw [pow_succ,Nat.mul_assoc]

theorem outrun (h : b<a) (p : 0<b) (q : 0<x) (c : ℕ) :
    ∃ n : ℕ, c*b^n < x*a^n := by
  let n:=b*c
  have g:=grow h p n
  refine ⟨n,?_⟩
  have le : a^n ≤ x*a^n := Nat.le_mul_of_pos_left _ q
  apply lt_of_lt_of_le _ le
  apply (Nat.mul_lt_mul_left p).mp
  apply lt_of_lt_of_le _ g
  rw [←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by dsimp [n];omega) (by positivity)

theorem ascend (h : b<a) (p : 0<b) (q : 0<x) (c : ℕ) (l : x<t*c)
    (close : t*a<(t+1)*b) :
    ∃ n : ℕ, t*(c*b^n)≤x*a^n ∧ x*a^n<(t+1)*(c*b^n) := by
  have e : ∃ n, t*c*b^n ≤ x*a^n :=
    (outrun h p q (t*c)).imp fun _ z => z.le
  have w:=Nat.find_spec e
  have ne : Nat.find e ≠ 0 := by
    intro r
    rw [r,pow_zero,pow_zero,mul_one,mul_one] at w
    omega
  obtain ⟨n,r⟩:=Nat.exists_eq_succ_of_ne_zero ne
  have g : x*a^n < t*c*b^n :=
    Nat.lt_of_not_ge (Nat.find_min e (show n<Nat.find e by omega))
  rw [r] at w
  refine ⟨n+1,by rw [←Nat.mul_assoc];exact w,?_⟩
  calc
    _ = x*a^n*a := by rw [pow_succ,Nat.mul_assoc]
    _ < t*c*b^n*a := Nat.mul_lt_mul_of_pos_right g (by omega)
    _ = t*a*(c*b^n) := by ring
    _ ≤ (t+1)*b*(c*b^n) := Nat.mul_le_mul_right _ close.le
    _ = _ := by rw [pow_succ];ring

theorem descend (h : a<b) (p : 0<a) (q : 0<c) (x : ℕ) (l : (t+1)*c≤x)
    (close : t*b<(t+1)*a) :
    ∃ n : ℕ, t*(c*b^n)≤x*a^n ∧ x*a^n<(t+1)*(c*b^n) := by
  have e : ∃ n, x*a^n<(t+1)*c*b^n := outrun h p (by positivity) _
  have w:=Nat.find_spec e
  have ne : Nat.find e ≠ 0 := by
    intro r
    rw [r,pow_zero,pow_zero,mul_one,mul_one] at w
    omega
  obtain ⟨n,r⟩:=Nat.exists_eq_succ_of_ne_zero ne
  have g : (t+1)*c*b^n ≤ x*a^n :=
    Nat.le_of_not_gt (Nat.find_min e (show n<Nat.find e by omega))
  rw [r] at w
  refine ⟨n+1,?_,by rw [←Nat.mul_assoc];exact w⟩
  calc
    _ = t*b*(c*b^n) := by rw [pow_succ];ring
    _ ≤ (t+1)*a*(c*b^n) := Nat.mul_le_mul_right _ close.le
    _ = (t+1)*c*b^n*a := by ring
    _ ≤ x*a^n*a := Nat.mul_le_mul_right _ g
    _ = _ := by rw [pow_succ,Nat.mul_assoc]

theorem trail (p : 0<t) (q : 0<x) :
    ∃ j k : ℕ, 2≤k ∧ t*3^k ≤ 2^j*x ∧ 2^j*x<(t+1)*3^k := by
  obtain ⟨a,b,_,ne,l,h⟩:=powers p
  rcases lt_or_gt_of_ne ne with z|z
  · let m:=Nat.log 2 ((t+1)*3^2)+1
    have w : (t+1)*3^2 ≤ x*2^m :=
      (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le.trans (Nat.le_mul_of_pos_left _ q)
    obtain ⟨n,r,s⟩:=descend z (by positivity) (by positivity) _ w h
    refine ⟨m+a*n,2+b*n,by omega,?_⟩
    rw [pow_add,pow_add,pow_mul,pow_mul, Nat.mul_comm _ x,←Nat.mul_assoc x]
    exact ⟨r,s⟩
  let k:=Nat.log 3 x+2
  have w : x < t*3^k := by
    apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1<3) _)
    exact (Nat.pow_le_pow_right (by decide) (show Nat.log 3 x + 1 ≤ k by dsimp [k];omega)).trans
      (Nat.le_mul_of_pos_left _ p)
  obtain ⟨n,r,s⟩:=ascend z (by positivity) q _ w l
  refine ⟨a*n,k+b*n,by dsimp [k];omega,?_⟩
  rw [pow_add,pow_mul,pow_mul,Nat.mul_comm _ x]
  exact ⟨r,s⟩

#print axioms bounds
#print axioms bin_lt
#print axioms collision
#print axioms bracket
#print axioms powers
#print axioms grow
#print axioms outrun
#print axioms ascend
#print axioms descend
#print axioms trail
end CollatzConjecture.Row314RelayRise
