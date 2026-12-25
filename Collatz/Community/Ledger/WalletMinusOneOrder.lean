import Collatz.Community.Ledger.WalletSeparateRationalGerm
import Mathlib.NumberTheory.Padics.PadicVal.Basic
namespace CollatzConjecture.WalletMinusOneOrder
open WalletRationalGerm (Jet T)
open WalletSeparateRationalGerm (At On Compatible see)
noncomputable def order (v : ℚ) : ℤ := padicValRat 2 v+padicValRat 3 v

theorem mul {x y : ℚ} (nx : x≠0) (ny : y≠0) : order (x*y)=order x+order y :=by
  simp only [order,padicValRat.mul nx ny];ring
theorem div {x y : ℚ} (nx : x≠0) (ny : y≠0) : order (x/y)=order x-order y :=by
  simp only [order,padicValRat.div nx ny];ring
private theorem two : order 2=1 :=by
  change padicValRat 2 ((2:ℕ):ℚ)+padicValRat 3 ((2:ℕ):ℚ)=1
  rw [padicValRat.self (by decide),padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd (by decide : ¬3∣(2:ℕ))]
  decide
private theorem three : order 3=1 :=by
  change padicValRat 2 ((3:ℕ):ℚ)+padicValRat 3 ((3:ℕ):ℚ)=1
  rw [padicValRat.self (by decide),padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd (by decide : ¬2∣(3:ℕ))]
  decide
theorem scale (n : ℕ) {v : ℚ} (p : 0<v) : order (2^n*v)=n+order v :=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ',mul_assoc,mul (by decide) (by positivity),two,ih]
    push_cast;ring
private theorem once (D : ℤ) {q : Jet} (p : 0<q.2) :
    0<(T D q).2 ∧ order (T D q).2≤order q.2 :=by
  unfold T
  split
  · exact ⟨by positivity,by rw [div p.ne' (by decide),two];omega⟩
  · exact ⟨by positivity,by rw [div (by positivity) (by decide),mul (by decide) p.ne',three,two];omega⟩
theorem bounded (D : ℤ) (q : Jet) (p : 0<q.2) (i : ℕ) :
    0<((T D)^[i] q).2 ∧ order ((T D)^[i] q).2≤order q.2 :=by
  induction i with
  | zero=>exact ⟨p,le_rfl⟩
  | succ i ih=>
    rw [Function.iterate_succ_apply']
    obtain ⟨pos,le⟩:=once D ih.1
    exact ⟨pos,le.trans ih.2⟩

theorem locked {D : ℤ} (odd : D%2=1) {q : Jet} (sign : q.1= -D) (p : 0<q.2) (i : ℕ) :
    ((T D)^[i] q).1= -D ∧ order ((T D)^[i] q).2=order q.2 :=by
  induction i with
  | zero=>exact ⟨sign,rfl⟩
  | succ i ih=>
    have pos:=(bounded D q p i).1
    rw [Function.iterate_succ_apply']
    have h : ((T D)^[i] q).1%2≠0 :=by omega
    let w : Jet := (T D)^[i] q
    change (T D w).1 = -D ∧ order (T D w).2=order q.2
    change w.1%2≠0 at h
    have sc : w.1= -D :=ih.1
    have sp : 0<w.2 :=pos
    simp only [T,if_neg h]
    constructor
    · rw [sc];omega
    · rw [div (by positivity) (by decide),mul (by decide) sp.ne',three,two]
      have a : order w.2=order q.2:=ih.2
      omega

theorem necessary {D : ℤ} (odd : D%2=1) {x y : Jet} (px : 0<x.2) (py : 0<y.2)
    {i j n : ℕ} (minus : ((T D)^[n] x).1= -D)
    (meet : (T D)^[i] x=(T D)^[j] y) :
    order ((T D)^[n] x).2≤order y.2 :=by
  obtain ⟨_,eq⟩:=locked odd minus (bounded D x px n).1 i
  rw [←eq,←Function.iterate_add_apply,Nat.add_comm i n,Function.iterate_add_apply,meet,←Function.iterate_add_apply]
  exact (bounded D y py _).2

theorem physical {s : ℕ} (pos : 0<s) {d : ℕ} (bound : (d:ℤ)≤order (s:ℚ)) : 2^d ≤ s :=by
  let a:=multiplicity 2 s
  let b:=multiplicity 3 s
  have n : d≤a+b :=by simpa only [order,padicValRat.of_nat,←Nat.cast_add,Nat.cast_le] using bound
  have dvd : 2^a*3^b ∣ s := ((show Nat.Coprime 2 3 by decide).pow a b).mul_dvd_of_dvd_of_dvd
    (pow_multiplicity_dvd 2 s) (pow_multiplicity_dvd 3 s)
  calc
    2^d ≤ 2^(a+b) :=Nat.pow_le_pow_right (by decide) n
    _ = 2^a*2^b :=pow_add _ _ _
    _ ≤ 2^a*3^b :=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ s :=Nat.le_of_dvd pos dvd
#print axioms necessary
#print axioms physical
end CollatzConjecture.WalletMinusOneOrder
