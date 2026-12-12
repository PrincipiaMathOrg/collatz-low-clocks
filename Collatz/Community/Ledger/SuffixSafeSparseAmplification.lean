import Collatz.Community.Ledger.SuffixSafePaperReachability
import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.MinusEightTwoHopParentS
import Collatz.Ledger.SignedFiveTransfer

/-! # Sparse amplifications exclude an exact base-two distance floor

The source of each amplified parent stays above itself for its full original
row-zero binary horizon. The return to the old parent uses just one old
sparse gate and ordinary darts, all at vertices at least the old parent.
-/

namespace CollatzConjecture.SuffixSafeWallet.SparseAmplification

open Function TriplingMersenneSupport

def target (B p : Nat) : Nat := (2^(p+2)*(9*B-1)-2)/3

private theorem eight_pow (k : Nat) : (8 : Nat)^k = 2^(3*k) := by
  rw [pow_mul]
  rfl

private theorem nine_pow (k : Nat) : (9 : Nat)^k = 3^(2*k) := by
  rw [pow_mul]
  rfl

private theorem three_prefix (a : Nat) (pos : 0 < a) :
    ∀ i ≤ 3, 8*a-5 ≤ shortcutStep^[i] (8*a-5) := by
  intro i hi
  interval_cases i
  · rfl
  · rw [show 8*a-5=3+2^1*(4*(a-1)) by omega,
      shortcutIterate_add_pow, show shortcutStep^[1] 3=5 by decide,
      show shortcutSlope 1 3=3 by decide]
    omega
  · rw [show 8*a-5=3+2^2*(2*(a-1)) by omega,
      shortcutIterate_add_pow, show shortcutStep^[2] 3=8 by decide,
      show shortcutSlope 2 3=9 by decide]
    omega
  · rw [show 8*a-5=3+2^3*(a-1) by omega,
      shortcutIterate_add_pow, show shortcutStep^[3] 3=4 by decide,
      show shortcutSlope 3 3=9 by decide]
    omega

private theorem minus_five_prefix (k U : Nat) (pos : 5 ≤ U) :
    ∀ i ≤ 3*k, 8^k*U-5 ≤ shortcutStep^[i] (8^k*U-5) := by
  induction k generalizing U with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    intro i hi
    let a := 8^k*U
    have apos : 5 ≤ a := by
      dsimp [a]
      exact le_trans pos (by
        simpa using (Nat.mul_le_mul_right U (Nat.one_le_pow k 8 (by decide))))
    have srcMul : 8^(k+1)*U=8*a := by dsimp [a]; rw [pow_succ', Nat.mul_assoc]
    have src : 8^(k+1)*U-5=8*a-5 := congrArg (fun v : Nat => v-5) srcMul
    rw [src]
    by_cases h : i ≤ 3
    · exact three_prefix a (by omega) i h
    have head : shortcutStep^[3] (8*a-5)=9*a-5 := by
      have h := shortcut_signedFive_periods 1 a apos
      norm_num at h
      exact h
    have tail := ih (9*U) (by omega) (i-3) (by omega)
    have ha : 8^k*(9*U)-5=9*a-5 := by
      rw [show 8^k*(9*U)=9*a by dsimp [a]; ring]
    rw [ha] at tail
    have eqn : shortcutStep^[i] (8*a-5) = shortcutStep^[i-3] (9*a-5) := by
      conv_lhs => rw [show i=i-3+3 by omega, iterate_add_apply, head]
    rw [eqn]
    exact (by omega : 8*a-5≤9*a-5).trans tail

private theorem growth : ∀ k : Nat, (8+k)*8^k ≤ 8*9^k
  | 0 => by decide
  | k+1 => by
    have small : 8*(8+(k+1)) ≤ 9*(8+k) := by omega
    calc
      (8+(k+1))*8^(k+1) = (8*(8+(k+1)))*8^k := by rw [pow_succ]; ring
      _ ≤ (9*(8+k))*8^k := Nat.mul_le_mul_right _ small
      _ = 9*((8+k)*8^k) := by ring
      _ ≤ 9*(8*9^k) := Nat.mul_le_mul_left _ (growth k)
      _ = 8*9^(k+1) := by rw [pow_succ]; ring

private theorem source_facts (B r : Nat) (big : 154 ≤ B) (sparse : S B)
    (rpos : 0 < r) :
    let p := 18*r
    let U := 9*B-1
    let A := 2^p*U
    let C := target B p
    let v := (2*A-1)/3
    C % 144 = 10 ∧ 3*C+2=4*A ∧ C=2*v ∧
      shortcutStep v=A ∧ B≤v ∧ B≤U ∧
      4*2^(p+3)*B < 3*C := by
  dsimp only
  let p := 18*r
  let U := 9*B-1
  let A := 2^p*U
  let C := target B p
  let v := (2*A-1)/3
  change C%144=10 ∧ 3*C+2=4*A ∧ C=2*v ∧ shortcutStep v=A ∧
    B≤v ∧ B≤U ∧ 4*2^(p+3)*B<3*C
  have profile := TriplingOneFamilySparseRequests.sparse_profile sparse
  have Umod : U % 27 = 8 := by dsimp [U]; omega
  have pmod : (2:Nat)^p % 27 = 1 := by
    have e : (2:Nat)^18 ≡ 1 [MOD 27] := by decide
    simpa [p,pow_mul,Nat.ModEq] using e.pow r
  have A27 : A % 27 = 8 := by
    change (2^p*U)%27=8
    rw [Nat.mul_mod,pmod,Umod]
  have A4 : A % 4 = 0 := by
    have h : (2:Nat)^2 ∣ 2^p := pow_dvd_pow 2 (by dsimp [p]; omega)
    exact Nat.mod_eq_zero_of_dvd (h.trans (dvd_mul_right _ _))
  have Ale : U ≤ A := by
    dsimp [A]
    simpa using Nat.mul_le_mul_right U (Nat.one_le_pow p 2 (by decide))
  have Ularge : 9*B ≤ U+1 := by dsimp [U]; omega
  have full : 2^(p+2)*U=4*A := by
    dsimp [A]
    rw [pow_add]
    norm_num
    ring
  have Cform : C = (4*A-2)/3 := by
    change (2^(p+2)*U-2)/3=(4*A-2)/3
    rw [full]
  have Ceq : 3*C+2=4*A := by omega
  have Veq : 3*v+1=2*A := by dsimp [v]; omega
  have Cv : C=2*v := by omega
  have Cmod : C%144=10 := by
    let residue : Fin 108 := ⟨A%108,Nat.mod_lt _ (by decide)⟩
    have four : residue.val%4=0 := by
      change (A%108)%4=0
      rw [Nat.mod_mod_of_dvd _ (by decide : 4∣108),A4]
    have three : residue.val%27=8 := by
      change (A%108)%27=8
      rw [Nat.mod_mod_of_dvd _ (by decide : 27∣108),A27]
    have test : ∀ x : Fin 108, x.val%4=0 → x.val%27=8 → x.val=8 := by decide
    have small : A%108=8 := test residue four three
    have comp := Nat.mod_add_div A 108
    omega
  have vo : ¬Even v := by rw [Nat.even_iff]; omega
  have T : shortcutStep v=A := by rw [shortcutStep, ite_eq_right vo]; omega
  have price : 4*2^(p+3)*B<3*C := by
    have key : 8*B+1≤U := by omega
    have m := Nat.mul_le_mul_left ((2:Nat)^p) key
    have norm : 2^p*(8*B+1)=8*(2^p*B)+2^p := by ring
    have Ap : A=(2:Nat)^p*U := rfl
    rw [norm,← Ap] at m
    have pc : 1 ≤ (2:Nat)^p := Nat.one_le_pow p 2 (by decide)
    have form : 4*2^(p+3)*B=32*(2^p*B) := by rw [pow_add]; norm_num; ring
    rw [form]
    omega
  exact ⟨Cmod,Ceq,Cv,T,by omega,by omega,price⟩

private theorem sparse_of_reserve (B r : Nat) (big : 154 ≤ B) (sparse : S B)
    (rpos : 0 < r) (room : 8*2^(Nat.size (9*B-1)) ≤ 6*r+1) :
    S (target B (18*r)) := by
  let p := 18*r
  let k := 6*r+1
  let U := 9*B-1
  let C := target B p
  let n := 4*C-1
  obtain ⟨hc,Ceq,_,_,old,upper,price⟩ := source_facts B r big sparse rpos
  change C%144=10 at hc
  change 3*C+2=4*(2^p*U) at Ceq
  change 4*2^(p+3)*B<3*C at price
  have Cbig : 154 ≤ C := by
    have ale : U ≤ 2^p*U := by
      simpa using Nat.mul_le_mul_right U (Nat.one_le_pow p 2 (by decide))
    change B ≤ U at upper
    omega
  have powered : 8^k*U=8*(2^p*U) := by
    rw [eight_pow, show 3*k=p+3 by dsimp [k,p]; omega, pow_add]
    norm_num <;> ring
  have nEq : 3*n+11=2*(8^k*U) := by
    rw [powered]
    dsimp [n]
    omega
  have first : shortcutStep n=8^k*U-5 := by
    have odd : ¬Even n := by rw [Nat.even_iff]; dsimp [n]; omega
    rw [shortcutStep, ite_eq_right odd]
    omega
  have firstLe : n ≤ 8^k*U-5 := by omega
  have Ubig : 5 ≤ U := by dsimp [U]; omega
  have pre : ∀ i ≤ 3*k+1, n ≤ shortcutStep^[i] n := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      rw [iterate_succ_apply,first]
      exact firstLe.trans (minus_five_prefix k U Ubig i (by omega))
  have exit : shortcutStep^[3*k+1] n=9^k*U-5 := by
    rw [iterate_succ_apply,first,eight_pow,nine_pow]
    exact shortcut_signedFive_periods k U Ubig
  have upperU : U < (2:Nat)^U.size := Nat.size_le.mp le_rfl
  have size : n.size≤3*k+1+U.size := by
    apply Nat.size_le.mpr
    rw [pow_add, pow_succ _ (3*k), ← eight_pow]
    have mul := Nat.mul_lt_mul_of_pos_left upperU (show 0 < (8:Nat)^k by positivity)
    have form : (8^k*2)*2^U.size=2*(8^k*2^U.size) := by ring
    rw [form]
    omega
  have powRoom : (2^U.size+1)*8^k≤9^k := by
    change 8*2^U.size≤k at room
    have hroom : 8*(2^U.size+1) ≤ 8+k := by omega
    have h := (Nat.mul_le_mul_right (8^k) hroom).trans (growth k)
    rw [Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  have reserve : 2^U.size*n ≤ 9^k*U-5 := by
    have mul := Nat.mul_le_mul_right U powRoom
    have v : n ≤ 8^k*U := by omega
    have oneFactor : U ≤ 8^k*U := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right U (Nat.one_le_pow k 8 (by decide))
    have positive : 5 ≤ 8^k*U := Ubig.trans oneFactor
    have h₁ := Nat.mul_le_mul_left (2^U.size) v
    have e : ((2^U.size+1)*8^k)*U=2^U.size*(8^k*U)+8^k*U := by ring
    rw [e] at mul
    omega
  apply sparse_of_row_zero C hc Cbig
  change TriplingOneFamilySparseRequests.drops n n.size n=false
  apply MinusEightTwoHopParentS.drops_false_of_ge
  intro i hi
  by_cases early : i ≤ 3*k+1
  · exact pre i early
  let d := i-(3*k+1)
  have hd : d≤U.size := by dsimp [d]; omega
  have halving : 9^k*U-5 ≤ 2^d*shortcutStep^[d] (9^k*U-5) := by
    generalize 9^k*U-5=z
    have slope : z ≤ shortcutSlope d z*z := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right z (shortcutSlope_pos d z)
    exact slope.trans (shortcutSlope_mul_le_shortcutIterate d z)
  have hmul := Nat.mul_le_mul_right (shortcutStep^[d] (9^k*U-5))
    (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hd)
  have h := reserve.trans (halving.trans hmul)
  have lower := Nat.le_of_mul_le_mul_left h (by positivity : 0 < (2:Nat)^U.size)
  rw [show i=d+(3*k+1) by dsimp [d]; omega, iterate_add_apply, exit]
  exact lower

private theorem prepend_ordinary {B x y : Nat} (positive : 0<B) (above : B≤x)
    (hit : shortcutStep x=y) (tail : Walk y 1)
    (safe : tail.safe) (paid : tail.allBelow (cutoff B)) :
    ∃ p : Walk x 1, p.safe ∧ p.allBelow (cutoff B) ∧ p.length=tail.length+1 := by
  subst y
  let c := Column.ordinary x (by omega)
  have raise : cutoff B≤cutoff x := Nat.mul_le_mul_left _ above
  have price : 0<cutoff B := by dsimp [cutoff]; omega
  exact ⟨.cons (Dart.forward c) tail,
    ⟨Nat.lt_of_lt_of_le price raise, tail.allBelow_mono raise paid, safe⟩,
    ⟨price,paid⟩,rfl⟩

private theorem double_step (x : Nat) : shortcutStep (2*x)=x := by
  rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr (by omega))]
  omega

private theorem prepend_doublings {B U : Nat} (positive : 0<B) (above : B≤U)
    (tail : Walk U 1) (safe : tail.safe) (paid : tail.allBelow (cutoff B)) (k : Nat) :
    ∃ p : Walk (2^k*U) 1, p.safe ∧ p.allBelow (cutoff B) ∧ p.length=tail.length+k := by
  induction k with
  | zero =>
    rw [show (2:Nat)^0*U=U by simp, Nat.add_zero]
    exact ⟨tail,safe,paid,rfl⟩
  | succ k ih =>
    obtain ⟨p,ps,pp,pl⟩ := ih
    have hU : U≤2^k*U := by
      simpa using Nat.mul_le_mul_right U (Nat.one_le_pow k 2 (by decide))
    obtain ⟨q,qs,qp,ql⟩ :=
      prepend_ordinary positive (by omega : B≤2*(2^k*U)) (double_step _) p ps pp
    rw [pow_succ',Nat.mul_assoc]
    exact ⟨q,qs,qp,by omega⟩

theorem amplification (R : Reachability) (B H : Nat) (big : 154≤B) (sparse : S B) :
    ∃ p : Nat, H<p ∧ 18∣p ∧ S (target B p) ∧ 154≤target B p ∧
      distance R (target B p)≤distance R B+p+3 ∧
      4*2^(p+3)*B<3*target B p := by
  let r := H+8*2^(Nat.size (9*B-1))+1
  let p := 18*r
  let U := 9*B-1
  let C := target B p
  let v := (2*(2^p*U)-1)/3
  have rpos : 0<r := by dsimp [r]; omega
  have Bpos : 0<B := by omega
  have live := sparse_of_reserve B r big sparse rpos (by dsimp [r]; omega)
  obtain ⟨_,_,Cv,T,vB,UB,ratio⟩ := source_facts B r big sparse rpos
  change C=2*v at Cv
  change shortcutStep v=2^p*U at T
  change B≤v at vB
  change B≤U at UB
  obtain ⟨old,safe,len⟩ := minimizing_walk R Bpos
  let gate := Column.gate B Bpos sparse
  let q : Walk U 1 := .cons (Dart.backward gate) old
  have price : B<cutoff B := by dsimp [cutoff]; omega
  have raise : cutoff B≤cutoff U := Nat.mul_le_mul_left _ UB
  have all := old.allBelow_of_safe safe
  have qs : q.safe := ⟨price.trans_le raise,old.allBelow_mono raise all,safe⟩
  have qp : q.allBelow (cutoff B) := ⟨price,all⟩
  obtain ⟨d,ds,dp,dl⟩ := prepend_doublings Bpos UB q qs qp p
  obtain ⟨w,ws,wp,wl⟩ := prepend_ordinary Bpos vB T d ds dp
  obtain ⟨z,zs,_,zl⟩ :=
    prepend_ordinary Bpos (by omega : B≤2*v) (double_step v) w ws wp
  have ql : q.length=old.length+1 := rfl
  have zlen : z.length=distance R B+p+3 := by omega
  have bound := distance_le R (by omega : 0<2*v) z zs
  have hC : distance R C≤distance R B+p+3 := by rw [Cv]; omega
  exact ⟨p,by dsimp [p,r]; omega,⟨r,rfl⟩,live,by omega,hC,ratio⟩

private theorem amplified_ratio (R : Reachability) {B : Nat} (big : 154≤B) (sparse : S B) :
    ∃ C : Nat, 154≤C ∧ S C ∧ 4*B*weight R C < 3*C*weight R B := by
  obtain ⟨p,_,_,hits,large,len,ratio⟩ := amplification R B 0 big sparse
  have wle := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) len
  rw [show distance R B+p+3 = (p+3)+distance R B by omega, pow_add] at wle
  refine ⟨target B p,large,hits,?_⟩
  unfold weight
  calc
    4*B*2^distance R (target B p) ≤ (4*B)*(2^(p+3)*2^distance R B) :=
      Nat.mul_le_mul_left _ wle
    _ = (4*2^(p+3)*B)*2^distance R B := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right ratio (by positivity)

private theorem iterated (R : Reachability) (k : Nat) :
    ∃ B, 154≤B ∧ S B ∧ 4^k*154*weight R B ≤ 3^k*B*weight R 154 := by
  induction k with
  | zero =>
    have live : S 154 := sparse_of_row_zero 154 (by decide) (by decide) (by decide +kernel)
    exact ⟨154,by decide,live,by simp⟩
  | succ k ih =>
    obtain ⟨B,big,hits,h⟩ := ih
    obtain ⟨C,large,live,ratio⟩ := amplified_ratio R big hits
    refine ⟨C,large,live,?_⟩
    have c : (4^(k+1)*154*weight R C)*weight R B ≤
        (3^(k+1)*C*weight R 154)*weight R B := by
      calc
        _ = (4^k*154*weight R B)*(4*weight R C) := by rw [pow_succ]; ring
        _ ≤ (3^k*B*weight R 154)*(4*weight R C) := Nat.mul_le_mul_right _ h
        _ = (3^k*weight R 154)*(4*B*weight R C) := by ring
        _ ≤ (3^k*weight R 154)*(3*C*weight R B) := Nat.mul_le_mul_left _ ratio.le
        _ = _ := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right c (by unfold weight; positivity)

private theorem ratio_growth : ∀ k : Nat, (k+3)*3^k ≤ 3*4^k
  | 0 => by decide
  | k+1 => by
    calc
      (k+1+3)*3^(k+1) = (3*(k+4))*3^k := by rw [pow_succ]; ring
      _ ≤ (4*(k+3))*3^k := Nat.mul_le_mul_right _ (by omega)
      _ = 4*((k+3)*3^k) := by ring
      _ ≤ 4*(3*4^k) := Nat.mul_le_mul_left _ (ratio_growth k)
      _ = 3*4^(k+1) := by rw [pow_succ]; ring

theorem no_base_two_floor (R : Reachability) (A : Nat) :
    ∃ B, 154≤B ∧ S B ∧ A*weight R B < B := by
  let k := 3*A*weight R 154+1
  obtain ⟨B,large,hits,h⟩ := iterated R k
  refine ⟨B,large,hits,?_⟩
  have hw : 0<weight R B := by unfold weight; positivity
  have strict : 3*(A*weight R 154) < (k+3)*154 := by
    rw [show 3*(A*weight R 154)=3*A*weight R 154 by ring]
    dsimp [k]
    omega
  have a := Nat.mul_lt_mul_of_pos_right strict
    (show 0<3^k*weight R B by positivity)
  have b := Nat.mul_le_mul_right (154*weight R B) (ratio_growth k)
  have c := Nat.mul_le_mul_left 3 h
  have comp : (3*3^k*weight R 154)*(A*weight R B) <
      (3*3^k*weight R 154)*B := by
    calc
      _ = (3*(A*weight R 154))*(3^k*weight R B) := by ring
      _ < ((k+3)*154)*(3^k*weight R B) := a
      _ = ((k+3)*3^k)*(154*weight R B) := by ring
      _ ≤ (3*4^k)*(154*weight R B) := b
      _ = 3*(4^k*154*weight R B) := by ring
      _ ≤ 3*(3^k*B*weight R 154) := c
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left comp

theorem no_paper_floor (A : Nat) :
    ∃ B, 154≤B ∧ S B ∧ A*weight reachability_of_paper B < B :=
  no_base_two_floor reachability_of_paper A

#print axioms amplification
#print axioms no_base_two_floor
#print axioms no_paper_floor

end CollatzConjecture.SuffixSafeWallet.SparseAmplification
