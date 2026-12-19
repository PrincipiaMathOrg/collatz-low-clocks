import Collatz.Ledger.SignedFiveAdaptive
import Collatz.Ledger.ShortcutBlockTransport

namespace CollatzConjecture.NegativeCentreTwoRows
open Function
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive

def source (d a : ℕ) := 2^a-d

private theorem form {a k d : ℕ} (le : k ≤ a) (ok : d ≤ 2^k) :
    source d a=(2^k-d)+2^k*(2^(a-k)-1) := by
  have pos := Nat.two_pow_pos (a-k)
  have e : (2:ℕ)^a=2^k*(2^(a-k)-1)+2^k := by
    calc
      _ = 2^k*2^(a-k) := by rw [←pow_add,Nat.add_sub_of_le le]
      _ = 2^k*((2^(a-k)-1)+1) := congrArg (fun z : ℕ => 2^k*z) (by omega)
      _ = _ := by ring
  unfold source
  omega

private theorem pair (k b t : ℕ) (bp : 0<b) :
    shortcutStep^[k] (9*(b+2^k*t)-1) =
      shortcutStep^[k] (9*b-1)+shortcutSlope k (9*b-1)*(9*t) := by
  have f : 9*(b+2^k*t)-1=(9*b-1)+2^k*(9*t) := by
    have e : 9*(b+2^k*t)=9*b+2^k*(9*t) := by ring
    omega
  rw [f,shortcutIterate_add_pow]

private theorem not_before {x y m : ℕ} (ne : shortcutStep^[m] x ≠ shortcutStep^[m] y) :
    ∀ j ≤ m, shortcutStep^[j] x ≠ shortcutStep^[j] y := by
  intro j le eq
  obtain ⟨i,ei⟩:=Nat.exists_eq_add_of_le le
  apply ne
  rw [show m=i+j by omega,iterate_add_apply,iterate_add_apply,eq]

private theorem early {d h a : ℕ} (size : h ≤ a) (fits : d ≤ 2^h)
    (check : ∀ j : Fin (h+1), let b:=2^h-d
      b<4096*shortcutStep^[j.val] b ∧ 2^j.val ≤ 4096*shortcutSlope j.val b) :
    ∀ j ≤ h, source d a < 4096*shortcutStep^[j] (source d a) := by
  intro j le
  let b:=2^h-d
  let u:=2^(h-j)*(2^(a-h)-1)
  have f : source d a=b+2^j*u := by
    rw [form size fits]
    dsimp [b,u];rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le]
  have base:=check ⟨j,by omega⟩
  change b<4096*shortcutStep^[j] b ∧ 2^j ≤ 4096*shortcutSlope j b at base
  rw [f,shortcutIterate_add_pow]
  have slope:=Nat.mul_le_mul_right u base.2
  nlinarith only [base.1,slope]

private theorem tail {d h a p : ℕ} (size : h ≤ a) (pp : 0<p)
    (start : shortcutStep^[h] (source d a)=p*2^(a-h)-1)
    (short : ∀ j ≤ h, source d a < 4096*shortcutStep^[j] (source d a)) :
    ∀ j ≤ a, source d a < 4096*shortcutStep^[j] (source d a) := by
  intro j lim
  by_cases first : j ≤ h
  · exact short j first
  obtain ⟨k,ek⟩:=Nat.exists_eq_add_of_le (show h ≤ j by omega)
  let u:=p*2^(a-h-k)
  have pu : 0<u := Nat.mul_pos pp (Nat.two_pow_pos _)
  have le : k ≤ a-h := by omega
  have pw : (2:ℕ)^k*2^(a-h-k)=2^(a-h) := by rw [←pow_add,Nat.add_sub_of_le le]
  have cut : p*2^(a-h)=2^k*u := by dsimp [u];rw [←pw];ring
  have atj : shortcutStep^[j] (source d a)=3^k*u-1 := by
    rw [show j=k+h by omega,iterate_add_apply,start,cut,signedFive_adaptive_odd_run _ _ pu]
  have inc := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) k)
  apply (short h le_rfl).trans_le
  rw [start,cut,atj]
  omega

/-- Every positive lift has this exact first synchronous meeting clock. -/
theorem ray303 (w : ℕ) :
    let B:=651+2^10*w
    shortcutStep^[10] B=shortcutStep^[10] (9*B-1) ∧
    ∀ j<10, shortcutStep^[j] B ≠ shortcutStep^[j] (9*B-1) := by
  dsimp only
  constructor
  · rw [pair 10 651 _ (by decide),shortcutIterate_add_pow,
      show shortcutStep^[10] 651=155 by decide +kernel,
      show shortcutStep^[10] (9*651-1)=155 by decide +kernel,
      show shortcutSlope 10 651=243 by decide +kernel,
      show shortcutSlope 10 (9*651-1)=27 by decide +kernel]
    ring
  · intro j lt
    apply not_before (m:=9) _ j (by omega)
    rw [show (651:ℕ)+2^10*w=651+2^9*(2*w) by ring]
    rw [pair 9 651 _ (by decide),shortcutIterate_add_pow,
      show shortcutStep^[9] 651=310 by decide +kernel,
      show shortcutStep^[9] (9*651-1)=103 by decide +kernel,
      show shortcutSlope 9 651=243 by decide +kernel,
      show shortcutSlope 9 (9*651-1)=9 by decide +kernel]
    omega

theorem prefix303 {a : ℕ} (size : 18 ≤ a) :
    shortcutStep^[18] (source 373 a)=729*2^(a-18)-1 := by
  have f:=form (d:=373) size (by decide)
  change source 373 a=261771+2^18*(2^(a-18)-1) at f
  rw [f,shortcutIterate_add_pow,
    show shortcutStep^[18] 261771=728 by decide +kernel,
    show shortcutSlope 18 261771=729 by decide +kernel]
  have pos:=Nat.two_pow_pos (a-18)
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem survives303 {a : ℕ} (size : 18 ≤ a) :
    ∀ j ≤ a, source 373 a < 4096*shortcutStep^[j] (source 373 a) := by
  apply tail size (by decide : 0<729) (prefix303 size)
  apply early size (by decide)
  decide +kernel

/-- Every positive lift has this exact first synchronous meeting clock. -/
theorem ray314 (w : ℕ) :
    let B:=4192018+2^22*w
    shortcutStep^[22] B=shortcutStep^[22] (9*B-1) ∧
    ∀ j<22, shortcutStep^[j] B ≠ shortcutStep^[j] (9*B-1) := by
  dsimp only
  constructor
  · rw [pair 22 4192018 _ (by decide),shortcutIterate_add_pow,
      show shortcutStep^[22] 4192018=531152 by decide +kernel,
      show shortcutStep^[22] (9*4192018-1)=531152 by decide +kernel,
      show shortcutSlope 22 4192018=531441 by decide +kernel,
      show shortcutSlope 22 (9*4192018-1)=59049 by decide +kernel]
    ring
  · intro j lt
    apply not_before (m:=21) _ j (by omega)
    rw [show (4192018:ℕ)+2^22*w=4192018+2^21*(2*w) by ring]
    rw [pair 21 4192018 _ (by decide),shortcutIterate_add_pow,
      show shortcutStep^[21] 4192018=1062304 by decide +kernel,
      show shortcutStep^[21] (9*4192018-1)=354101 by decide +kernel,
      show shortcutSlope 21 4192018=531441 by decide +kernel,
      show shortcutSlope 21 (9*4192018-1)=19683 by decide +kernel]
    omega

theorem prefix314 {a : ℕ} (size : 46 ≤ a) :
    shortcutStep^[46] (source 2286 a)=31381059609*2^(a-46)-1 := by
  have f:=form (d:=2286) size (by decide)
  change source 2286 a=70368744175378+2^46*(2^(a-46)-1) at f
  rw [f,shortcutIterate_add_pow,
    show shortcutStep^[46] 70368744175378=31381059608 by decide +kernel,
    show shortcutSlope 46 70368744175378=31381059609 by decide +kernel]
  have pos:=Nat.two_pow_pos (a-46)
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem survives314 {a : ℕ} (size : 46 ≤ a) :
    ∀ j ≤ a, source 2286 a < 4096*shortcutStep^[j] (source 2286 a) := by
  apply tail size (by decide : 0<31381059609) (prefix314 size)
  apply early size (by decide)
  decide +kernel

def Exact (m B : ℕ) : Prop := shortcutStep^[m] B=shortcutStep^[m] (9*B-1) ∧
    ∀ j < m, shortcutStep^[j] B ≠ shortcutStep^[j] (9*B-1)

theorem index303 {i : ℕ} (index : i%64=11) :
    (272+432*i)%64=32 ∧ ¬2^23 ∣ 272+432*i ∧ Exact 10 (91+144*i) := by
  have residue : (272+432*i)%64=32 := by omega
  have miss : ¬2^23 ∣ 272+432*i := by
    intro d
    obtain ⟨z,hz⟩:=(by decide : (64:ℕ) ∣ 2^23).trans d
    omega
  refine ⟨residue,miss,?_⟩
  have f : 91+144*i=651+2^10*(1+9*(i/64)) := by omega
  rw [f];exact ray303 _

theorem index314 {i : ℕ} (index : i%131072=58246) :
    (46+162*i)%4=2 ∧ (56+216*i)%16=8 ∧ (3*(82+288*i)-278)%64=32 ∧
    ¬((2^22 ∣ 46+162*i) ∨ (2^61 ∣ 56+216*i) ∨
      ∃ g w : ℕ, 3*(82+288*i)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) ∧
    Exact 22 (82+288*i) := by
  have r1 : (46+162*i)%4=2 := by omega
  have r2 : (56+216*i)%16=8 := by omega
  have r3 : (3*(82+288*i)-278)%64=32 := by omega
  refine ⟨r1,r2,r3,?_,?_⟩
  · rintro (d|d|⟨g,w,e,_⟩)
    · obtain ⟨z,hz⟩:=(by decide : (4:ℕ) ∣ 2^22).trans d
      omega
    · obtain ⟨z,hz⟩:=(by decide : (16:ℕ) ∣ 2^61).trans d
      omega
    · have e' : 4^(g+11)*w=4194304*(4^g*w) := by rw [pow_add];ring
      rw [e'] at e
      omega
  · have f : 82+288*i=4192018+2^22*(3+9*(i/131072)) := by omega
    rw [f];exact ray314 _

private theorem factor {a k : ℕ} (le : k≤a) : 2^a=2^k*2^(a-k) := by
  rw [←pow_add,Nat.add_sub_of_le le]

theorem placement303 {a : ℕ} (size : 10≤a) (res : 2^a%9=5) :
    ∃ i, source 373 a=91+144*i ∧ i%64=11 := by
  let q:=2^(a-10)
  have eq : 2^a=1024*q := factor size
  rw [eq,Nat.mul_mod] at res
  change (7*(q%9))%9=5 at res
  have mq : q%9=2 := by omega
  have qform : q=2+9*(q/9) := by omega
  refine ⟨11+64*(q/9),?_,by omega⟩
  unfold source
  rw [eq]
  conv_lhs => rw [qform]
  omega

theorem placement314 {a : ℕ} (size : 22≤a) (res : 2^a%9=1) :
    ∃ i, source 2286 a=82+288*i ∧ i%131072=58246 := by
  let q:=2^(a-22)
  have eq : 2^a=4194304*q := factor size
  rw [eq,Nat.mul_mod] at res
  change (7*(q%9))%9=1 at res
  have mq : q%9=4 := by omega
  have qform : q=4+9*(q/9) := by omega
  refine ⟨58246+131072*(q/9),?_,by omega⟩
  unfold source
  rw [eq]
  conv_lhs => rw [qform]
  omega

theorem value303 {a : ℕ} (size : 10≤a) :
    shortcutStep^[10] (source 373 a)=243*2^(a-10)-88 := by
  have f:=form (d:=373) size (by decide)
  change source 373 a=651+2^10*(2^(a-10)-1) at f
  rw [f,shortcutIterate_add_pow,show shortcutStep^[10] 651=155 by decide +kernel,
    show shortcutSlope 10 651=243 by decide +kernel]
  have p:=Nat.two_pow_pos (a-10)
  omega

theorem value314 {a : ℕ} (size : 22≤a) :
    shortcutStep^[22] (source 2286 a)=531441*2^(a-22)-289 := by
  have f:=form (d:=2286) size (by decide)
  change source 2286 a=4192018+2^22*(2^(a-22)-1) at f
  rw [f,shortcutIterate_add_pow,show shortcutStep^[22] 4192018=531152 by decide +kernel,
    show shortcutSlope 22 4192018=531441 by decide +kernel]
  have p:=Nat.two_pow_pos (a-22)
  omega

theorem invariant_label {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {m B : ℕ} (e : Exact m B) : P B ↔ P (9*B-1) := by
  have label (x j : ℕ) : P x ↔ P (shortcutStep^[j] x) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  calc P B ↔ P (shortcutStep^[m] B) := label B m
       _ ↔ P (shortcutStep^[m] (9*B-1)) := by rw [e.1]
       _ ↔ P (9*B-1) := (label _ _).symm

end CollatzConjecture.NegativeCentreTwoRows
