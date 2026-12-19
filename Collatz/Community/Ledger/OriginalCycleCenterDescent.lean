import Collatz.Community.Ledger.OriginalSinglePairReduction
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

/-! # An original-pair descent around every center whose arms reach one

Each added lap at one replaces four units of dyadic displacement by three.
The two arms may reach one at different clocks. Comparing the lifted
orbits in their original order gives two ordinary meetings at explicit
clock offsets. At 51 laps the smaller original pair passes the full
nonsparse tariff throughout the positive ray.
-/

namespace CollatzConjecture.OriginalCycleCenterDescent

open Function
open OriginalSinglePairReduction (upper Coupled Invariant Q)
open OriginalParentReturnWords (Meet)
open OneFamilyChainEndToEnd (V)
local notation "T" => shortcutStep

def parent (b M L t : ℕ) := b+2^M*4^L*t
def child (b M L t : ℕ) := b+2^M*3^L*t
abbrev tariff : ℕ := 9*196609

/-- Each lap consists of an odd step and an even step on the center. -/
theorem laps (L x : ℕ) : T^[2*L] (1+4^L*x)=1+3^L*x := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    rw [show 2*(L+1)=2*L+2 by omega,iterate_add_apply,pow_succ 4,
      show 1+4^L*4*x=1+2^2*(4^L*x) by ring,shortcutIterate_add_pow,
      show T^[2] 1=1 by decide,show shortcutSlope 2 1=3 by decide,
      show 3*(4^L*x)=4^L*(3*x) by ring,ih,pow_succ 3]
    ring

private theorem arm {b i M : ℕ} (atOne : T^[i] b=1) (clock : i≤M) (L t : ℕ) :
    T^[i+2*L] (parent b M L t)=T^[i] (child b M L t) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le clock
  have initial (v : ℕ) : T^[i] (b+2^(i+d)*v)=1+shortcutSlope i b*2^d*v := by
    rw [pow_add,Nat.mul_assoc,shortcutIterate_add_pow,atOne];ring
  unfold parent child
  rw [show i+2*L=2*L+i by omega,iterate_add_apply,Nat.mul_assoc _ (4^L),
    Nat.mul_assoc _ (3^L),initial,initial,
    show shortcutSlope i b*2^d*(4^L*t)=4^L*(shortcutSlope i b*2^d*t) by ring,laps]
  ring

private theorem upper_shift {b : ℕ} (pos : 0<b) (A t : ℕ) :
    upper (b+A*t)=upper b+A*(9*t) := by
  change 9*(b+A*t)-1=9*b-1+A*(9*t)
  rw [Nat.mul_add,show 9*(A*t)=A*(9*t) by ring]
  omega

/-- The parent and child points on each original arm coincide at the two
displayed clocks. No assumption relates the clocks of the different arms. -/
theorem endpoints {b p q : ℕ} (pos : 0<b) (lo : T^[p] b=1) (hi : T^[q] (upper b)=1)
    (L t : ℕ) :
    let M:=max p q; let B:=parent b M L t; let C:=child b M L t
    T^[p+2*L] B=T^[p] C ∧ T^[q+2*L] (upper B)=T^[q] (upper C) := by
  refine ⟨arm lo (le_max_left p q) L t,?_⟩
  change T^[q+2*L] (upper (b+(2^(max p q)*4^L)*t))=
    T^[q] (upper (b+(2^(max p q)*3^L)*t))
  rw [upper_shift pos,upper_shift pos]
  exact arm hi (le_max_right p q) L (9*t)

theorem coupled {b p q : ℕ} (pos : 0<b) (lo : T^[p] b=1) (hi : T^[q] (upper b)=1)
    (L t : ℕ) : Coupled (parent b (max p q) L t) (child b (max p q) L t) := by
  obtain ⟨l,r⟩ := endpoints pos lo hi L t
  exact .inl ⟨⟨p+2*L,p,l⟩,⟨q+2*L,q,r⟩⟩

theorem smaller (b M : ℕ) {L t : ℕ} (lapsPos : 0<L) (displaced : 0<t) :
    child b M L t<parent b M L t := by
  have less : (3:ℕ)^L<4^L := Nat.pow_lt_pow_left (by decide) lapsPos.ne'
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left less (by positivity : 0<2^M)) displaced) b

/-- A partial sequence of laps can be contracted in a single comparison,
including between any two intermediate stages of the same descent. -/
def stage (b M L t i : ℕ) := b+2^M*3^i*4^(L-i)*t

theorem between {b p q i j L : ℕ} (pos : 0<b) (lo : T^[p] b=1) (hi : T^[q] (upper b)=1)
    (ij : i≤j) (finish : j≤L) (t : ℕ) :
    let M:=max p q; let B:=stage b M L t i; let C:=stage b M L t j
    T^[p+2*(j-i)] B=T^[p] C ∧ T^[q+2*(j-i)] (upper B)=T^[q] (upper C) := by
  let M:=max p q
  let s:=3^i*4^(L-j)*t
  have fromStage : stage b M L t i=parent b M (j-i) s := by
    unfold stage parent s
    rw [show L-i=(j-i)+(L-j) by omega,pow_add];ring
  have toStage : stage b M L t j=child b M (j-i) s := by
    have jp : 3^j=3^i*3^(j-i) := by rw [←pow_add,show i+(j-i)=j by omega]
    unfold stage child s
    rw [jp];ring
  dsimp only
  rw [fromStage,toStage]
  exact endpoints pos lo hi (j-i) s

private theorem hitting_size {b i : ℕ} (hit : T^[i] b=1) : b≤2^i := by
  have step (x : ℕ) : x≤2*T x := by
    rw [shortcutStep]
    split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega
  have many (i x : ℕ) : x≤2^i*T^[i] x := by
    induction i generalizing x with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',iterate_succ_apply,Nat.mul_assoc]
      exact (step x).trans (Nat.mul_le_mul_left 2 (ih (T x)))
  simpa only [hit,Nat.mul_one] using many i b

private theorem high_gain {L : ℕ} (h : 51≤L) : tariff*(3^L+1)<4^L := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add]
  have a := Nat.mul_le_mul_left (3^51) (Nat.pow_le_pow_left (by decide : 3≤4) d)
  have unit : (0:ℕ)<4^d := by positivity
  have bound : 3^51*3^d+1 ≤ (3^51+1)*4^d := by rw [Nat.add_mul,Nat.one_mul];omega
  calc tariff*(3^51*3^d+1) ≤ tariff*((3^51+1)*4^d) := Nat.mul_le_mul_left _ bound
       _ = (tariff*(3^51+1))*4^d := by ring
       _ < 4^51*4^d := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)

private theorem low_gain {L : ℕ} (h : L≤50) : 4^L<tariff*3^L := by
  by_contra! bigger
  have e : L+(50-L)=50 := by omega
  have impossible : tariff*3^50≤4^50 := calc
    _ = (tariff*3^L)*3^(50-L) := by rw [Nat.mul_assoc tariff (3^L) (3^(50-L)),←pow_add,e]
    _ ≤ 4^L*4^(50-L) := Nat.mul_le_mul bigger (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [←pow_add,e]
  exact (by decide +kernel : (4:ℕ)^50<tariff*3^50).not_ge impossible

private theorem expensive (b M : ℕ) {L t : ℕ} (short : L<51) (displaced : 0<t) :
    parent b M L t<tariff*child b M L t := by
  have low := low_gain (show L≤50 by omega)
  have base : b≤tariff*b := Nat.le_mul_of_pos_left _ (by decide)
  have off : 2^M*4^L*t < tariff*(2^M*3^L*t) := calc
    _ = 4^L*(2^M*t) := by ring
    _ < (tariff*3^L)*(2^M*t) := Nat.mul_lt_mul_of_pos_right low (by positivity)
    _ = _ := by ring
  unfold parent child
  rw [Nat.mul_add]
  exact Nat.add_lt_add_of_le_of_lt base off

/-- For a nonzero displacement of a center whose lower arm reaches one,
the exact full nonsparse tariff is crossed at lap 51. -/
theorem tariff_iff {b p M L t : ℕ} (hit : T^[p] b=1) (clock : p≤M)
    (displaced : 0<t) : tariff*child b M L t<parent b M L t ↔ 51≤L := by
  have room : b≤2^M*t := ((hitting_size hit).trans
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) clock)).trans (Nat.le_mul_of_pos_right _ displaced)
  constructor
  · intro paid
    by_contra! tooShort
    exact paid.not_gt (expensive b M tooShort displaced)
  · intro enough
    have cap : child b M L t≤(3^L+1)*(2^M*t) := calc
      _ ≤ 2^M*t+(2^M*3^L)*t := Nat.add_le_add_right room _
      _ = _ := by ring
    calc tariff*child b M L t ≤ tariff*((3^L+1)*(2^M*t)) := Nat.mul_le_mul_left _ cap
         _ = (tariff*(3^L+1))*(2^M*t) := by ring
         _ < 4^L*(2^M*t) := Nat.mul_lt_mul_of_pos_right (high_gain enough) (by positivity)
         _ ≤ parent b M L t := by
           unfold parent
           rw [show 4^L*(2^M*t)=2^M*4^L*t by ring]
           exact Nat.le_add_left _ _

/-- The weak tariff used by the original callback has the same cutoff. -/
theorem tariff_le_iff {b p M L t : ℕ} (hit : T^[p] b=1) (clock : p≤M) (displaced : 0<t) :
    tariff*child b M L t≤parent b M L t ↔ 51≤L := by
  constructor
  · intro paid
    by_contra! short
    exact paid.not_gt (expensive b M short displaced)
  · exact fun enough => ((tariff_iff hit clock displaced).mpr enough).le

theorem child_phase {b M L t : ℕ} (admitted : b%9=1) (enough : 2≤L) :
    child b M L t%9=1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le enough
  simp [child,pow_add,Nat.add_mod,Nat.mul_mod,admitted]

private theorem rank_bounds (x : ℕ) : x≤V x ∧ V x≤tariff*x := by
  unfold V TriplingOneFamilySparseRequests.rank
  split <;> dsimp [tariff] <;> omega

/-- The actual child of each positive sufficiently deep lift is eligible
under the original parent rank, irrespective of either sparse flag. -/
theorem paid_child {b p q L t : ℕ} (pos : 0<b) (admitted : b%9=1)
    (lo : T^[p] b=1) (hi : T^[q] (upper b)=1) (lapsBound : 51≤L) (displaced : 0<t) :
    let M:=max p q; let B:=parent b M L t; let C:=child b M L t
    0<C ∧ C%9=1 ∧ C<B ∧ tariff*C<B ∧ V C<V B ∧ Coupled B C := by
  let M:=max p q; let B:=parent b M L t; let C:=child b M L t
  have cost : tariff*C<B := (tariff_iff lo (le_max_left p q) displaced).mpr lapsBound
  exact ⟨by dsimp [C,child];omega,child_phase admitted (by omega),
    smaller _ _ (by omega) displaced,cost,(rank_bounds C).2.trans_lt (cost.trans_le (rank_bounds B).1),
    coupled pos lo hi L t⟩

/-- The complete dyadic neighborhood, including its center. At positive
displacements the reduction uses one strictly cheaper original parent in
the original arm order. -/
theorem neighborhood {b p q B : ℕ} (pos : 0<b) (admitted : b%9=1)
    (lo : T^[p] b=1) (hi : T^[q] (upper b)=1)
    (address : B≡b [MOD 2^(max p q+102)]) :
    Meet B (upper B) ∨ ∃ C, 0<C ∧ C%9=1 ∧ C<B ∧ tariff*C<B ∧ V C<V B ∧ Coupled B C := by
  let M:=max p q
  have le : b≤2^M := (hitting_size lo).trans
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (le_max_left p q))
  have inside : b<2^(M+102) := le.trans_lt
    (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega))
  have modB : B%2^(M+102)=b := (show B%2^(M+102)=b%2^(M+102) from address).trans (Nat.mod_eq_of_lt inside)
  have base : b≤B := modB ▸ Nat.mod_le B (2^(M+102))
  by_cases eq : B=b
  · subst B; exact .inl ⟨p,q,lo.trans hi.symm⟩
  obtain ⟨t,form⟩ := (Nat.modEq_iff_exists_eq_add base).mp address.symm
  have width : 2^(M+102)=2^M*4^51 := by rw [pow_add];rfl
  have tp : 0<t := Nat.pos_of_ne_zero (fun z => eq (by simpa only [z,Nat.mul_zero,Nat.add_zero] using form))
  have form' : B=parent b M 51 t := form.trans (congrArg (fun A : ℕ => b+A*t) width)
  rw [form']
  exact .inr ⟨child b M 51 t,paid_child (L:=51) pos admitted lo hi (by decide) tp⟩

theorem callback {b p q B : ℕ} (pos : 0<b) (admitted : b%9=1)
    (lo : T^[p] b=1) (hi : T^[q] (upper b)=1)
    (address : B≡b [MOD 2^(max p q+102)]) {P : ℕ→Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P B) : Q P B := by
  rcases neighborhood pos admitted lo hi address with meeting|⟨C,cp,cn,_,_,price,relation⟩
  · obtain ⟨i,j,eq⟩ := meeting
    have l:=OneFamilyChainEndToEnd.label_iterate inv i B
    rw [eq] at l
    exact l.trans (OneFamilyChainEndToEnd.label_iterate inv j (upper B)).symm
  · exact (relation.agreement inv).mpr (below C cp cn price)

end CollatzConjecture.OriginalCycleCenterDescent
