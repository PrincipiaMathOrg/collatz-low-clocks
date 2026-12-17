import Collatz.Community.Ledger.RayFortyPaidDoors
import Collatz.Community.Ledger.DirectRayWalletContact
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace CollatzConjecture.RayFortyOddCore
open Function
open ThreeHeightSixGateCertificates (Form value endpoint)
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem odd_step {m : ℕ} (pos : 0 < m) : shortcutStep (2*m-1)=3*m-1 := by
  rw [shortcutStep,if_neg (show ¬Even (2*m-1) by intro ⟨i,h⟩;omega)]
  omega

private theorem odd_run (s m : ℕ) (pos : 0 < m) : shortcutStep^[s] (2^s*m-1)=3^s*m-1 := by
  induction s generalizing m with
  | zero => simp
  | succ j ih =>
    have power : 2^(j+1)*m=2*(2^j*m) := by rw [pow_succ];ring
    rw [power,iterate_succ_apply,odd_step (Nat.mul_pos (Nat.pow_pos (by decide)) pos),show 3*(2^j*m)=2^j*(3*m) by ring,ih _ (by omega),pow_succ]
    ring

private theorem double (m : ℕ) : shortcutStep (2*m)=m := by
  simp [shortcutStep,show Even (2*m) by exact ⟨m,by omega⟩]

/-- The two fixed paid arms exit the same odd run into one universal affine pair. -/
theorem exit (s v n : ℕ) (pos : 0 < v) (digit : 9*3^s*v=2*n+1) :
    shortcutStep^[s+1] (9*(2^s*v)-1)=n ∧
    shortcutStep^[s+1] (243*(2^s*v)-1)=27*n+13 := by
  have run (m : ℕ) (hm : 0 < m) :
      shortcutStep^[s+1] (m*(2^s*v)-1)=shortcutStep (3^s*(m*v)-1) := by
    rw [iterate_succ_apply',show m*(2^s*v)=2^s*(m*v) by ring,odd_run s _ (Nat.mul_pos hm pos)]
  rw [run 9 (by decide),run 243 (by decide),
    show 3^s*(9*v)=9*3^s*v by ring,
    show 3^s*(243*v)=27*(9*3^s*v) by ring,digit,
    show 2*n+1-1=2*n by omega,show 27*(2*n+1)-1=2*(27*n+13) by omega,double,double]
  exact ⟨rfl,rfl⟩

private theorem extract (f expected : Form) (j u : ℕ) (prec : 2^j∣f.slope)
    (eq : endpoint f j=expected) : shortcutStep^[j] (value f u)=value expected u := by
  simpa only [eq] using endpoint_value f j u prec

theorem contact (u : ℕ) :
    shortcutStep^[7] (73+128*u)=47+81*u ∧
    shortcutStep^[7] (27*(73+128*u)+13)=47+81*u ∧
    shortcutStep^[6] (73+128*u)=94+162*u ∧
    shortcutStep^[6] (27*(73+128*u)+13)=31+54*u := by
  rw [show 27*(73+128*u)+13=1984+3456*u by omega]
  exact ⟨extract ⟨73,128⟩ ⟨47,81⟩ 7 u (by decide) (by decide +kernel),
    extract ⟨1984,3456⟩ ⟨47,81⟩ 7 u (by decide) (by decide +kernel),
    extract ⟨73,128⟩ ⟨94,162⟩ 6 u (by decide) (by decide +kernel),
    extract ⟨1984,3456⟩ ⟨31,54⟩ 6 u (by decide) (by decide +kernel)⟩

theorem exact_clock (s v u : ℕ) (pos : 0 < v) (digit : 9*3^s*v=2*(73+128*u)+1) :
    shortcutStep^[s+8] (9*(2^s*v)-1)=shortcutStep^[s+8] (243*(2^s*v)-1) ∧
    ∀ j<s+8, shortcutStep^[j] (9*(2^s*v)-1)≠shortcutStep^[j] (243*(2^s*v)-1) := by
  obtain ⟨a,b⟩ := exit s v _ pos digit
  obtain ⟨al,au,bl,bu⟩ := contact u
  constructor
  · rw [show s+8=7+(s+1) by omega,iterate_add_apply shortcutStep 7 (s+1),iterate_add_apply shortcutStep 7 (s+1),a,b,al,au]
  · intro j hj eq
    have eq' := congrArg (shortcutStep^[s+7-j]) eq
    change shortcutStep^[s+7-j] (shortcutStep^[j] _) = shortcutStep^[s+7-j] (shortcutStep^[j] _) at eq'
    rw [←iterate_add_apply,←iterate_add_apply,show s+7-j+j=6+(s+1) by omega] at eq'
    rw [iterate_add_apply shortcutStep 6 (s+1),iterate_add_apply shortcutStep 6 (s+1),a,b,bl,bu] at eq'
    omega

#print axioms exit
#print axioms contact
#print axioms exact_clock
end CollatzConjecture.RayFortyOddCore

namespace CollatzConjecture.RayFortyOddPlacement
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
abbrev D : ℕ := 31381059609
abbrev C : ℕ := 40125677255
abbrev X (t : ℕ) : ℕ := C+D*t

/-- Every valuation has a complete dyadic progression with the same post-exit
residue. The original direct-ray parameter advances by 256 times 2^s. -/
theorem placed (s : ℕ) : ∃ t0, ∀ k, ∃ v u, 0 < v ∧ Odd v ∧
    X (t0+256*2^s*k)=2^s*v ∧ 9*3^s*v=2*(73+128*u)+1 := by
  let z:=Nat.chineseRemainder (by decide +kernel : Nat.Coprime 256 D)
    (147*171^(s+2)) (C*15690529805^s)
  let w:=z.val+256*D*C
  have w0 : Nat.ModEq 256 w (147*171^(s+2)) := by
    apply Nat.ModEq.trans _ z.property.1
    show (z.val+256*D*C)%256=z.val%256
    dsimp only [D,C];omega
  have w1 : Nat.ModEq D w (C*15690529805^s) := by
    apply Nat.ModEq.trans _ z.property.2
    show (z.val+256*D*C)%D=z.val%D
    dsimp only [D,C]
    omega
  have a : Nat.ModEq 256 ((3*171)^(s+2)) 1 := by
    simpa only [one_pow] using (show Nat.ModEq 256 (3*171) 1 by decide).pow (s+2)
  have b : Nat.ModEq D ((2*15690529805)^s) 1 := by
    simpa only [one_pow] using (show Nat.ModEq D (2*15690529805) 1 by decide +kernel).pow s
  have oddpart : Nat.ModEq 256 (9*3^s*w) 147 := by
    apply (w0.mul_left (9*3^s)).trans
    convert a.mul_left 147 using 1 <;> rw [mul_pow,pow_add] <;> ring
  have original : Nat.ModEq D (2^s*w) C := by
    apply (w1.mul_left (2^s)).trans
    simpa only [mul_pow,mul_one] using
      (show Nat.ModEq D (2^s*(C*15690529805^s)) (C*1) by
        simpa only [mul_pow,show 2^s*(C*15690529805^s)=C*(2^s*15690529805^s) by ring] using b.mul_left C)
  have wp : C≤w := by dsimp [w,C,D];omega
  have pw : 0<2^s := Nat.pow_pos (by decide)
  have wpw : C≤2^s*w := wp.trans (Nat.le_mul_of_pos_left _ pw)
  let t0:=(2^s*w-C)/D
  have eq : C+D*t0=2^s*w := by
    change (2^s*w)%31381059609=40125677255%31381059609 at original
    dsimp [t0,C,D] at wpw ⊢;omega
  refine ⟨t0,fun k=>?_⟩
  let v:=w+256*D*k
  have fit : X (t0+256*2^s*k)=2^s*v := by
    change C+D*(t0+256*2^s*k)=2^s*(w+256*D*k)
    rw [Nat.mul_add,←Nat.add_assoc,eq];ring
  have vd : (9*3^s*v)%256=147 := by
    change (9*3^s*w)%256=147%256 at oddpart
    change (9*3^s*(w+256*D*k))%256=147
    rw [Nat.mul_add,show 9*3^s*(256*D*k)=256*(9*3^s*D*k) by ac_rfl,Nat.add_mul_mod_self_left]
    exact oddpart
  have posv : 0 < v := by dsimp [v];dsimp [C] at wp;omega
  have ov : Odd v := by
    rw [Nat.odd_iff]
    by_contra h
    have ev : v=2*(v/2) := by omega
    have evprod : 9*3^s*v=2*(9*3^s*(v/2)) := calc
      9*3^s*v=9*3^s*(2*(v/2)) := congrArg (9*3^s*·) ev
      _ = _ := by ring
    omega
  exact ⟨v,(9*3^s*v)/256,posv,ov,fit,by omega⟩

#print axioms placed
end CollatzConjecture.RayFortyOddPlacement
namespace CollatzConjecture.RayFortyEveryValuation
open RayFortyPaidDoors (b x)
open private label from Collatz.Community.Ledger.DirectRayWalletContact
open FifthBatchPhysical (cost)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

theorem pay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop)
    (t s v u : ℕ) (pos : 0 < v) (address : x t=2^s*v)
    (digit : 9*3^s*v=2*(73+128*u)+1) (below : Below (cost extra) P (b t)) : Q P (b t) := by
  apply (RayFortyPaidDoors.gap inv extra t below).mpr
  apply label inv
  refine ⟨s+8,s+8,?_⟩
  rw [address]
  exact (RayFortyOddCore.exact_clock s v u pos digit).1

theorem cofinal (s : ℕ) : ∃ t0, ∀ k, ∃ v u, 0 < v ∧ Odd v ∧
    x (t0+256*2^s*k)=2^s*v ∧ 9*3^s*v=2*(73+128*u)+1 ∧
    (∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → ∀ extra,
      Below (cost extra) P (b (t0+256*2^s*k)) → Q P (b (t0+256*2^s*k))) := by
  obtain ⟨t0,all⟩ := RayFortyOddPlacement.placed s
  refine ⟨t0,fun k=>?_⟩
  obtain ⟨v,u,p,o,a,d⟩ := all k
  exact ⟨v,u,p,o,a,d,fun _ hi extra below=>pay hi extra _ _ _ _ p a d below⟩

#print axioms pay
#print axioms cofinal
end CollatzConjecture.RayFortyEveryValuation
