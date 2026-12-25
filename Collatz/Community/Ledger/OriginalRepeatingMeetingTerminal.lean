import Collatz.Community.Ledger.OriginalRepeatingMeetingChains

/-! # Arbitrary sparse return depth with a genuine fourth-residual terminal

Starting with the terminal label keeps its ternary center at 10 for
every depth. A longer binary residue places all of its forward ancestors
on the same ordinary period. One late odd tail supplies their full
row-zero horizons, while the centered estimate applies to the terminal.
-/
namespace CollatzConjecture.OriginalRepeatingMeetingTerminal

open Filter Function FullHorizonOccupancy
open OriginalRepeatingMeetingChart (clock period odds seed intercept Phase Edge source_head)
open OriginalRepeatingMeetingChains (Run)
open OriginalRepeatingMeetingResidual (Physical Admitted)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalCenteredReturnFamily (Block members)
open OriginalTwelveJointResidual (NoUpper)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private descend from Collatz.Community.Ledger.OriginalRepeatingMeetingChains
open private block_bound from Collatz.Community.Ledger.OriginalRowZeroTemplateBlock
open private gain from Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock
open private size_pos from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private transient free from Collatz.Community.Ledger.OriginalRepeatingMeetingResidual
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600
set_option maxRecDepth 12000

private abbrev A : ℕ := 2^period
private abbrev Q : ℕ := 3^odds
private def delta : ℕ := Q-A
private def mass (z : ℕ) := delta*z+intercept
private def width (k : ℕ) := period*k+clock
private def Deep (k Z : ℕ) : Prop := 2^(width k)∣mass Z

private theorem downgrade {k Z : ℕ} (h : Deep k Z) : Phase Z := by
  have dvd : 2^clock∣mass Z := (pow_dvd_pow 2 (Nat.le_add_left clock (period*k))).trans h
  have eq : delta*Z+intercept ≡ delta*seed+intercept [MOD 2^clock] :=
    (Nat.modEq_zero_iff_dvd.mpr dvd).trans (by decide +kernel : 0 ≡ delta*seed+intercept [MOD 2^clock])
  exact Nat.ModEq.cancel_left_of_coprime (by decide +kernel) (Nat.ModEq.add_right_cancel' intercept eq)

private theorem binary (k : ℕ) : ∃ b<2^(width k), 0<b ∧ Deep k b := by
  have cp : Nat.Coprime (2^(width k)) delta := (by decide +kernel : Nat.Coprime 2 delta).pow_left _
  obtain ⟨b,less,choose⟩:=linear_class (b:=intercept) (t:=0) (by positivity) cp
  have r:=Nat.modEq_zero_iff_dvd.mp ((choose b).mpr (Nat.ModEq.refl _))
  have deep : Deep k b := by simpa only [Deep,mass,Nat.add_comm] using r
  have huge:=OriginalRepeatingMeetingResidual.large (downgrade deep)
  exact ⟨b,less,by omega,deep⟩

private theorem parent {k Z : ℕ} (h : Deep (k+1) Z) :
    ∃ C, Edge C Z ∧ Deep k C ∧ C%9=1 := by
  obtain ⟨v,vform⟩:=h
  let t:=2^(width k)*v
  have w : mass Z=A*t := by
    rw [vform,show width (k+1)=period+width k by unfold width;rw [Nat.mul_succ];omega,pow_add]
    dsimp only [t,A];ring
  have slope : delta+A=Q := by decide +kernel
  let C:=Z+t
  have edge : Edge C Z := calc
    Q*Z+intercept = A*Z+mass Z := by unfold mass;rw [←slope];ring
    _ = A*C := by rw [w];dsimp only [C];ring
  have newmass : mass C=Q*t := calc
    _ = mass Z+delta*t := by dsimp only [mass,C];ring
    _ = Q*t := by rw [w,←slope];ring
  have deep : Deep k C := ⟨Q*v,by rw [newmass];dsimp only [t];ring⟩
  have residue := congrArg (·%9) (show Q*Z+intercept=A*C from edge)
  have one : C%9=1 := by
    rw [Nat.add_mod,Nat.mul_mod Q Z,Nat.mul_mod A C,show Q%9=0 by decide +kernel,
      show A%9=1 by decide +kernel,show intercept%9=1 by decide +kernel] at residue
    simpa using residue.symm
  exact ⟨C,edge,deep,one⟩

private theorem append {k P C Z : ℕ} (chain : Run k P C) (edge : Edge C Z)
    (cash : Admitted Z) : Run (k+1) P Z := by
  induction chain with
  | zero c => exact .succ c edge (.zero cash)
  | succ root earlier _ ih => exact .succ root earlier (ih edge)

private theorem later {C Z i : ℕ} (edge : Edge C Z) (ph : Phase C)
    (late : period+clock+2 ≤ i) :
    T^[i] (rowSource Z)=T^[i-period] (rowSource C) := by
  let n:=i-(period+clock+2)
  calc
    _ = T^[n+(period+clock+2)] (rowSource Z) :=
      congrArg (fun j : ℕ=>T^[j] (rowSource Z)) (by dsimp only [n];omega)
    _ = T^[n+(clock+2)] (rowSource C) := by rw [iterate_add_apply,edge.source_return ph,←iterate_add_apply]
    _ = _ := congrArg (fun j : ℕ=>T^[j] (rowSource C)) (by dsimp only [n];omega)

private structure Bridge (k P Z : ℕ) : Prop where
  outer : Phase P
  bottom : Phase Z
  cost : P ≤ 33^k*Z
  meet : T^[width k+2] (rowSource Z)=T^[clock+2] (rowSource P)
  nonfall : ∀ i ≤ width k+2,rowSource Z ≤ T^[i] (rowSource Z)
  realize : Z%9=1 → RowLive P → Run k P Z

private theorem bridge {k Z : ℕ} (depth : Deep k Z) : ∃ P, Bridge k P Z := by
  induction k generalizing Z with
  | zero =>
    have ph:=downgrade depth
    exact ⟨Z,ph,ph,by simp,rfl,source_head ph,fun adm live=>
      .zero ⟨⟨ph,live⟩,OriginalRepeatingMeetingResidual.profile ph adm⟩⟩
  | succ k ih =>
    obtain ⟨C,edge,cd,admitC⟩:=parent depth
    obtain ⟨P,old⟩:=ih cd
    have ph:=downgrade depth
    have size:=OriginalRepeatingMeetingChains.upper_price edge ph
    have step : width (k+1)=period+width k := by unfold width;rw [Nat.mul_succ];omega
    have lim : clock ≤ width k := Nat.le_add_left .. 
    have pre {i : ℕ} (e : i ≤ width (k+1)+2) : rowSource Z ≤ T^[i] (rowSource Z) := by
      by_cases early : i ≤ period+clock+2
      · exact edge.source_head old.bottom i early
      · rw [later edge old.bottom (by omega)]
        have cost:=edge.contracts
        exact (by unfold rowSource;omega : rowSource Z ≤ rowSource C).trans (old.nonfall _ (by omega))
    refine ⟨P,old.outer,ph,?_,?_,fun i e=>pre e,?_⟩
    · calc
        P ≤ 33^k*C := old.cost
        _ ≤ 33^k*(33*Z) := Nat.mul_le_mul_left _ size
        _ = 33^(k+1)*Z := by rw [pow_succ];ring
    · rw [later edge old.bottom (by omega),show width (k+1)+2-period=width k+2 by omega]
      exact old.meet
    · intro adm oldlive
      have chain:=old.realize admitC oldlive
      exact append chain edge ⟨descend chain.last.1 edge,OriginalRepeatingMeetingResidual.profile ph adm⟩

/-- A complete wide block on an arbitrary finite binary phase: the odd
tail begins exactly two steps after the free parent digits. -/
private theorem arrange (f b a m : ℕ) (bp : 0<b) (small : b<2^f) (room : f+10 ≤ m) :
    ∃ A, 2^(1000*m) ≤ A ∧ A ≡ a [MOD 3^(10*m-1)] ∧
    ∀ t<count m, let Z:=A+stride m*t
      Z<2^(1251*m) ∧ Z ≡ b [MOD 2^f] ∧ Z ≡ a [MOD 3^(10*m-1)] ∧
      2^(1000*m+109-f)∣T^[f+2] (rowSource Z)+1 := by
  let M:=3^(10*m-1)
  let L:=1000*m+109-f
  let q:=2^(f+2)*M
  have mp : 0<M := by dsimp only [M];positivity
  have lp : f+L=1000*m+109 := by dsimp only [L];omega
  have cop : M.Coprime (2^f) := (by decide : Nat.Coprime 3 2).pow ..
  obtain ⟨r,rs,sel⟩:=linear_class (b:=b) (t:=a) mp cop
  have near:=(sel r).mpr (Nat.ModEq.refl _)
  let B (s : ℕ):=b+2^f*(r+M*s)
  let N:=rowSource (B 0)
  have line (s : ℕ) : B s=B 0+(2^f*M)*s := by dsimp only [B];ring
  have src (s : ℕ) : rowSource (B s)=N+q*s := by
    dsimp only [N,q];rw [line]
    have base : 0<4*B 0 := by dsimp only [B];positivity
    have ord : 4*((2^f*M)*s)=2^(f+2)*M*s := by rw [pow_add];ring
    unfold rowSource;rw [Nat.mul_add,ord];omega
  have start : N<2*q := by
    have one : B 0<2^f*M := calc
      _ = b+2^f*r := by simp [B]
      _ < 2^f+2^f*r := Nat.add_lt_add_right small _
      _ = 2^f*(r+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ rs
    have lim : 4*(2^f*M)=q := by dsimp only [q];rw [pow_add];ring
    have less:=Nat.mul_lt_mul_of_pos_left one (by decide : 0<4)
    rw [lim] at less;dsimp only [N,rowSource];omega
  obtain ⟨l,lo,hi,tail⟩:=bounded_odd_lift N q (f+2) M L rfl (by dsimp only [M];exact (by decide : Odd (3:ℕ)).pow)
  have large : 2^(1000*m) ≤ B l := calc
    _ ≤ 2^(f+L) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^f*2^L := pow_add ..
    _ ≤ 2^f*l := Nat.mul_le_mul_left _ lo
    _ ≤ 2^f*(M*l) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ mp)
    _ ≤ B l := by rw [line,←Nat.mul_assoc];exact Nat.le_add_left ..
  have address (s : ℕ) : B s ≡ a [MOD M] := by
    rw [line,show 2^f*M*s=M*(2^f*s) by ring]
    apply (Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl).trans
    simpa [B] using near
  have shift : (2^f*M)*2^L=stride m := by unfold stride;rw [←lp,pow_add];dsimp only [M];ring
  have period : q*2^L=4*stride m := by rw [←shift];dsimp only [q];rw [pow_add];ring
  refine ⟨B l,large,address l,?_⟩
  intro t ht
  let s:=l+2^L*t
  have phys : B l+stride m*t=B s := by dsimp only [s];rw [line,line,←shift];ring
  rw [phys]
  have maxval : rowSource (B s)<2^(1251*m) := (src s).trans_lt (block_bound (by omega) start period hi ht)
  refine ⟨(by unfold rowSource at maxval;omega),Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl,address s,?_⟩
  rw [src]
  have split : N+q*s=(N+q*l)+2^(f+2)*(2^L*(M*t)) := by dsimp only [s,q];ring
  rw [split,shortcutIterate_add_pow]
  have div : 2^L∣shortcutSlope (f+2) (N+q*l)*(2^L*(M*t)) := (dvd_mul_right ..).mul_left _
  rw [show T^[f+2] (N+q*l)+shortcutSlope (f+2) (N+q*l)*(2^L*(M*t))+1=
      (T^[f+2] (N+q*l)+1)+shortcutSlope (f+2) (N+q*l)*(2^L*(M*t)) by omega]
  exact dvd_add tail div

def Family (k Z : ℕ) : Prop := ∃ P, Run k P Z

def Joint (k Z : ℕ) : Prop := Family k Z ∧ Residual4 Z

/-- The center, scale, and denominator of the physical share refer to
the terminal labels. Every index carries all k actual sparse returns. -/
theorem block (k : ℕ) : ∀ᶠ m in atTop, Block 10 (Family k) m := by
  obtain ⟨b,small,bp,binary⟩:=binary k
  filter_upwards [eventually_ge_atTop (width k+10)] with m room
  obtain ⟨A,largeA,near,all⟩:=arrange (width k) b 10 m bp small room
  refine ⟨A,largeA,near,?_⟩
  intro t ht
  let Z:=A+stride m*t
  obtain ⟨size,zbit,ten,tail⟩:=all t ht
  have zphase : Z ≡ b [MOD 2^(width k)] := zbit
  have depth : Deep k Z := Nat.modEq_zero_iff_dvd.mp
    (((zphase.mul_left delta).add_right intercept).trans (Nat.modEq_zero_iff_dvd.mpr binary))
  obtain ⟨P,ctx⟩:=bridge depth
  have zpos : 0<Z := (by decide : 0<154).trans_le (OriginalRepeatingMeetingResidual.large ctx.bottom)
  have ppos : 0<P := (by decide : 0<154).trans_le (OriginalRepeatingMeetingResidual.large ctx.outer)
  have rawpos : 0<rowSource P := by unfold rowSource;omega
  have sizeZ : Z<2^(1251*m) := size
  have upper : rowSource P<2^(1251*m+6*k+2) := calc
    _ ≤ 4*P := Nat.sub_le ..
    _ ≤ 4*(33^k*Z) := Nat.mul_le_mul_left _ ctx.cost
    _ ≤ 4*((2^6)^k*Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 33 ≤ 2^6) _))
    _ < 4*((2^6)^k*2^(1251*m)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left sizeZ (by positivity)) (by decide)
    _ = 2^(1251*m+6*k+2) := by rw [←pow_mul,pow_add (2:ℕ) (1251*m+6*k),pow_add (2:ℕ) (1251*m)];ring
  have bound:= (Nat.log2_lt rawpos.ne').mpr upper
  have long : 2^(1000*m+109-width k)∣T^[clock+2] (rowSource P)+1 := ctx.meet ▸ tail
  have live : Live (rowSource P) := ⟨rawpos,full_horizon_of_odd_tail (C:=400*m) rawpos (source_head ctx.outer)
    long (by dsimp only [width,period,clock] at *;omega) (gain (by omega))⟩
  have cash:=(live_iff_drops rawpos).mp live
  rw [←size_pos rawpos] at cash
  have tern : Z%9=1 := ten.of_dvd (pow_dvd_pow 3 (by omega : 2 ≤ 10*m-1))
  exact ⟨(Nat.log2_lt zpos.ne').mpr sizeZ,P,ctx.realize tern cash⟩

private theorem rule (k : ℕ) : ∀ᶠ m in atTop, ∀ Z : ℕ, Z.log2+1 ≤ 1251*m →
    Family k Z → NoUpper Z (2000*m) → Joint k Z := by
  filter_upwards with m Z cap family no
  obtain ⟨P,way⟩:=family
  have adm:=way.last
  exact ⟨⟨P,way⟩,OriginalJointReturnResidual.scaled (OriginalRepeatingMeetingResidual.large adm.1.1)
    le_rfl adm.2 adm.1.2 cap (D:=0) (by omega) rfl no⟩

theorem share (cz : CZRational23) (k : ℕ) :
    Tendsto (fun m=>((members 10 (Family k) (Joint k) m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) :=
  OriginalCenteredReturnFamily.share cz (by decide) transient free (block k) (rule k)

theorem cofinal (cz : CZRational23) (k L : ℕ) :
    ∃ P Z, L<Z ∧ Run k P Z ∧ Residual4 Z := by
  obtain ⟨Z,big,⟨P,way⟩,res⟩:=OriginalCenteredReturnFamily.cofinal cz
    (by decide) transient free (block k) (rule k) L
  exact ⟨P,Z,big,way,res⟩

#print axioms block
#print axioms share
#print axioms cofinal
end CollatzConjecture.OriginalRepeatingMeetingTerminal
