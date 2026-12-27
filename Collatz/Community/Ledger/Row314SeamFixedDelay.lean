import Collatz.Community.Ledger.Row314FourPortComponent
import Collatz.Community.Ledger.CollatzSameClockFirstHit

namespace CollatzConjecture.Row314SeamFixedDelay

open CollatzSequentialRay (ray29)
open CollatzSameClockFirstHit (run First)

/-- The standard order of two modulo the next ternary power. -/
def delay (v : ℕ) := 2*3^v
def head (t : ℕ) := 1426592066453+3^25*t

private theorem period (v : ℕ) : (2:ℕ)^(delay v) ≡ 1 [MOD 3*3^v] := by
  obtain ⟨w,hw⟩ := Row314FourPortComponent.TernaryLog.period_form v
  change 2^(2*3^v) ≡ 1 [MOD 3*3^v]
  rw [hw, pow_succ, Nat.mul_comm (3^v) 3]
  simp [Nat.ModEq]

private theorem reduce {a N M l : ℕ} (hN : 0<N) (per : 2^N ≡ 1 [MOD M])
    (hit : 2^l ≡ a [MOD M]) : ∃ d<N, 2^d ≡ a [MOD M] := by
  have wrap : 2^l ≡ 2^(l%N) [MOD M] := by
    calc
      2^l = 2^(l%N)*((2^N)^(l/N)) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ _ [MOD M] := by
        simpa only [one_pow,mul_one] using (per.pow (l/N)).mul_left (2^(l%N))
  exact ⟨l%N,Nat.mod_lt _ hN,wrap.symm.trans hit⟩

private theorem halve (d y : ℕ) : shortcutStep^[d] (2^d*y)=y := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply,pow_succ,show 2^d*2*y=2*(2^d*y) by ring]
    change shortcutStep^[d] (if Even (2*_) then _ else _)=y
    rw [ite_eq_left (even_two_mul _)]
    simpa only [Nat.mul_div_cancel_left _ (by decide : 0<2)] using ih

private theorem word {z y d e : ℕ} (eqn : 3*z+2^d=2^d*(2*(2^e*y))) :
    shortcutStep^[d+1+e] z=y := by
  have dv : 2^d ∣ 3*z := (Nat.dvd_add_iff_left (dvd_refl (2^d))).mpr
    (eqn ▸ dvd_mul_right (2^d) (2*(2^e*y)))
  have cop : Nat.Coprime (2^d) 3 := (by decide : Nat.Coprime 2 3).pow_left d
  obtain ⟨w,hw⟩ := cop.dvd_of_dvd_mul_left dv
  rw [hw] at eqn ⊢
  have cancel : 2^d*(3*w+1)=2^d*(2*(2^e*y)) :=
    (show 2^d*(3*w+1)=3*(2^d*w)+2^d by ring).trans eqn
  have hthree := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<2)) cancel
  have odd : ¬Even w := by rw [Nat.even_iff]; omega
  have st : shortcutStep w=2^e*y := by
    change (if Even w then w/2 else (3*w+1)/2)=_
    rw [ite_eq_right odd,hthree]; omega
  rw [show d+1+e=e+(1+d) by omega,Function.iterate_add_apply,Function.iterate_add_apply,
    halve,Function.iterate_one,st,halve]

/-- The additive identity records the price of the same witness that supplies
the common clock. A bounded base C may exceed the least representative. -/
theorem fixed_section (v C y : ℕ) (large : 3*C≤2^(delay v)) (hy : 2≤y) (unit : y%3≠0) :
    ∃ n d : ℕ, d<delay v ∧ 3*(C+3^v*n)+2^d=2^(delay v)*y ∧
      shortcutStep^[delay v] (C+3^v*n)=y := by
  let M := 3^v
  let N := delay v
  have hm : 0<M := Nat.pow_pos (by decide : 0<3)
  have hn : 0<N := Nat.mul_pos (by decide : 0<2) hm
  let a := y+3*(C*(M-1))
  have ua : a%3≠0 := by change (y+3*(C*(M-1)))%3≠0; omega
  obtain ⟨l,hl⟩ := Row314FourPortComponent.TernaryLog.exists_log a v ua
  rw [pow_succ, Nat.mul_comm (3^v) 3] at hl
  have per : 2^N ≡ 1 [MOD 3*M] := period v
  obtain ⟨d,hd,hlog⟩ := reduce hn per hl
  have id : 3*C+a=y+3*M*C := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤M from hm)
    dsimp [a]; rw [hj,show 1+j-1=j by omega]; ring
  have conv : 3*C+2^d ≡ y [MOD 3*M] := by
    apply (hlog.add_left (3*C)).trans
    rw [id]
    simp [Nat.ModEq]
  have le : 2^d ≤ 2^N := Nat.pow_le_pow_right (by decide : 0<2) hd.le
  have big : 2^N*2 ≤ 2^N*y := Nat.mul_le_mul_left _ hy
  change 3*C≤2^N at large
  have diff : 3*C ≤ 2^N*y-2^d := by omega
  have le' : 2^d ≤ 2^N*y := by omega
  have congr : (2^N*y-2^d)+2^d ≡ 3*C+2^d [MOD 3*M] := by
    rw [Nat.sub_add_cancel le']
    exact (show 2^N*y ≡ y [MOD 3*M] by simpa only [one_mul] using per.mul_right y).trans conv.symm
  obtain ⟨n,hn'⟩ := (Nat.modEq_iff_exists_eq_add diff).mp
    (Nat.ModEq.add_right_cancel' (2^d) congr).symm
  have eqn : 3*(C+M*n)+2^d=2^N*y := calc
    _ = (3*C+(3*M)*n)+2^d := by ring
    _ = (2^N*y-2^d)+2^d := by rw [hn']
    _ = _ := Nat.sub_add_cancel le'
  let e := N-(d+1)
  have len : d+1+e=N := by dsimp [e]; omega
  refine ⟨n,d,hd,eqn,?_⟩
  change shortcutStep^[N] (C+M*n)=y
  rw [←len]
  apply word
  apply eqn.trans
  conv_lhs => rw [←len,pow_add,pow_succ]
  ring

private theorem price {m t K d : ℕ} (eqn : 3*head m+2^d=K*head t) :
    m < K*(t+2)/3 := by
  let D := 847288609443
  have pos : 0<D := by decide
  change 3*(1426592066453+847288609443*m)+2^d=K*(1426592066453+847288609443*t) at eqn
  have hl : D*(3*m+3) ≤ D*(K*(t+2)) := by
    dsimp [D]
    calc
      _ = 3*(847288609443+847288609443*m) := by ring
      _ ≤ 3*(1426592066453+847288609443*m) := Nat.mul_le_mul_left 3
        (Nat.add_le_add_right (by decide : 847288609443≤1426592066453) _)
      _ ≤ 3*(1426592066453+847288609443*m)+2^d := Nat.le_add_right _ _
      _ = K*(1426592066453+847288609443*t) := eqn
      _ ≤ K*(2*847288609443+847288609443*t) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hle := Nat.le_of_mul_le_mul_left hl pos
  omega

private theorem physical (t : ℕ) : shortcutStep^[24] (ray29 t)=head t := by
  have addr : ray29 t = 5004055690642+2^24*(177147*t) := by
    change 5004055690642+2972033482752*t = _; ring
  have base : shortcutStep^[24] 5004055690642=1426592066453 := by decide +kernel
  have slope : shortcutSlope 24 5004055690642 * 177147 = 3^25 := by decide +kernel
  rw [addr,shortcutIterate_add_pow,base,←Nat.mul_assoc,slope]
  rfl

private theorem iterate_run (h x : ℕ) : run h x=shortcutStep^[h] x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change CoefficientForms.shortcut (run h x)=_
    rw [ih,Function.iterate_succ_apply']
    change (if _%2=0 then _ else _) = (if Even _ then _ else _)
    simp only [Nat.even_iff]

private theorem run_add (p q x : ℕ) : run (p+q) x=run q (run p x) := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg CoefficientForms.shortcut ih

private theorem past {x k h : ℕ} (live : 2<run k x) (hit : First x h) : k≤h := by
  have small (j : ℕ) : run j 1 ≤ 2 := by
    induction j with
    | zero => decide
    | succ j ih =>
      change (if run j 1%2=0 then _ else _)≤2; split <;> omega
  by_contra! early
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le early.le
  rw [run_add,hit.1] at live
  exact (Nat.not_lt_of_ge (small j)) live

private theorem tails {x k r : ℕ} (live : 2<run k x) :
    First x (k+r) ↔ First (run k x) r := by
  refine ⟨fun hit => ⟨(run_add k r x).symm.trans hit.1,?_⟩,CollatzSameClockFirstHit.prepend live⟩
  intro j hj
  rw [←run_add]
  exact hit.2 _ (by omega)

private theorem shift {x z y H : ℕ} (bx : run 24 x=y) (bz : run (H+24) z=y)
    (large : 2<y) (h : ℕ) : First x h ↔ First z (H+h) := by
  have lx : 2<run 24 x := bx ▸ large
  have lz : 2<run (H+24) z := bz ▸ large
  by_cases late : 24≤h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le late
    rw [show H+(24+r)=(H+24)+r by omega,tails lx,tails lz,bx,bz]
  · exact ⟨fun hit => False.elim (late (past lx hit)),fun hit => by have := past lz hit; omega⟩

/-- Every phase modulo 3^43, including its last residue, realizes the
original buyer's full first-hit relation translated by the same delay. -/
theorem receiver (r t : ℕ) (hr : r<3^43) :
    ∃ n : ℕ, let m := r+3^43*n
      m < 2^(delay 68)*(t+2)/3 ∧ run (delay 68+24) (ray29 m)=head t ∧
      ∀ h, First (ray29 t) h ↔ First (ray29 m) (delay 68+h) := by
  let C := head r
  have cap : 3*C≤2^(delay 68) := by
    have bound : 3*C≤2*delay 68 := by
      change 3*(1426592066453+847288609443*r) ≤ _; change r<328256967394537077627 at hr
      change 3*(1426592066453+847288609443*r) ≤ 2*556256778887387022514571552463522
      omega
    have small (H : ℕ) (hh : 0<H) : 2*H≤2^H := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤H from hh)
      have pow := Nat.lt_two_pow_self (n:=j)
      rw [hj, Nat.add_comm 1 j, pow_succ]
      omega
    exact bound.trans (small (delay 68) (by unfold delay; positivity))
  have yu : head t % 3≠0 := by change (1426592066453+847288609443*t)%3≠0; omega
  have big : 2<head t := by change 2<1426592066453+847288609443*t; omega
  obtain ⟨n,d,_,eqn,walk⟩ := fixed_section 68 C (head t) cap big.le yu
  let m := r+3^43*n
  have fm : head m=C+3^68*n := by change _+3^25*(r+3^43*n)=(_+3^25*r)+3^68*n; ring
  rw [←fm] at eqn walk
  have bz : run (delay 68+24) (ray29 m)=head t := by
    rw [iterate_run,Function.iterate_add_apply,physical,walk]
  exact ⟨n,price eqn,bz,shift ((iterate_run _ _).trans (physical t)) bz big⟩

/-- Simultaneous positive and negative selector phases at one physical clock. -/
theorem both (t : ℕ) :
    ∃ p q : ℕ, let m := 228101993079521905336+3^43*p
               let s := 2^44+3^43*q
      m < 2^(delay 68)*(t+2)/3 ∧ s < 2^(delay 68)*(t+2)/3 ∧
      run (delay 68+24) (ray29 m)=head t ∧ run (delay 68+24) (ray29 s)=head t ∧
      ∀ h, (First (ray29 t) h ↔ First (ray29 m) (delay 68+h)) ∧
        (First (ray29 t) h ↔ First (ray29 s) (delay 68+h)) := by
  obtain ⟨p,hp,wp,hpf⟩ := receiver 228101993079521905336 t (by decide)
  obtain ⟨q,hq,wq,hqf⟩ := receiver (2^44) t (by decide)
  exact ⟨p,q,hp,hq,wp,wq,fun h => ⟨hpf h,hqf h⟩⟩

#print axioms fixed_section
#print axioms receiver
#print axioms both
end CollatzConjecture.Row314SeamFixedDelay
