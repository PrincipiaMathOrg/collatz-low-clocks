import Collatz.Community.Ledger.Row314RepeatedChargedMerger

namespace CollatzConjecture.Row314ChargedWordLanguage
open Row314RepeatedChargedMerger (hi hit)
set_option maxRecDepth 100000

structure Block where
  clock : ℕ
  residue : ℕ
  first : ℕ
  slope : ℕ
  reversed : Bool
  deriving DecidableEq, Repr

abbrev width (b : Block) := 2^b.clock
abbrev start (b : Block) (k : ℕ) := b.residue + width b*k
abbrev stop (b : Block) (k : ℕ) := b.first + b.slope*k

/-- A return supplies both old physical ports on the smaller comparison. -/
def Returns (b : Block) : Prop := b.residue < width b ∧ Nat.Coprime b.slope 2 ∧
  ∀ k, (shortcutStep^[b.clock] (start b k)=stop b k ∧ shortcutStep^[b.clock] (hi (start b k))=hi (stop b k)) ∨
    (shortcutStep^[b.clock] (start b k)=hi (stop b k) ∧ shortcutStep^[b.clock] (hi (start b k))=stop b k)

def Closes (b : Block) : Prop := b.residue < width b ∧ ∀ k,
  shortcutStep^[b.clock] (start b k)=shortcutStep^[b.clock] (hi (start b k))

def test (b : Block) (last : Bool) : Bool :=
  let img := (b.first,b.slope)
  let other := (hi b.first,2187*b.slope)
  let lo := if !last && b.reversed then other else img
  let up := if last || b.reversed then img else other
  decide (b.residue < width b ∧ 0 < b.residue ∧ 0 < b.first ∧ Nat.Coprime b.slope 2 ∧
    Row314AffineWordReplay.run b.clock b.residue (width b)=some lo ∧
    Row314AffineWordReplay.run b.clock (hi b.residue) (2187*width b)=some up)

private theorem distribute {r : ℕ} (pos : 0 < r) (m k : ℕ) :
    hi (r+m*k)=hi r+(2187*m)*k := by
  unfold hi
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

theorem return_of_test (b : Block) (ok : test b false = true) : Returns b := by
  unfold test at ok
  obtain ⟨small,rpos,apos,unit,lo,up⟩ := of_decide_eq_true ok
  refine ⟨small,unit,fun k => ?_⟩
  cases rev : b.reversed
  · left
    simp [rev] at lo up
    constructor
    · exact Row314AffineWordReplay.sound _ _ _ _ _ lo k
    · rw [show hi (start b k)=hi b.residue+(2187*width b)*k from distribute rpos _ _,
        show hi (stop b k)=hi b.first+(2187*b.slope)*k from distribute apos _ _]
      exact Row314AffineWordReplay.sound _ _ _ _ _ up k
  · right
    simp [rev] at lo up
    rw [show hi (start b k)=hi b.residue+(2187*width b)*k from distribute rpos _ _,
      show hi (stop b k)=hi b.first+(2187*b.slope)*k from distribute apos _ _]
    exact ⟨Row314AffineWordReplay.sound _ _ _ _ _ lo k,Row314AffineWordReplay.sound _ _ _ _ _ up k⟩

theorem close_of_test (b : Block) (ok : test b true = true) : Closes b := by
  unfold test at ok
  obtain ⟨small,rpos,_,_,lo,up⟩ := of_decide_eq_true ok
  refine ⟨small,fun k => ?_⟩
  rw [show hi (start b k)=hi b.residue+(2187*width b)*k from distribute rpos _ _]
  exact (Row314AffineWordReplay.sound _ _ _ _ _ lo k).trans
    (Row314AffineWordReplay.sound _ _ _ _ _ up k).symm

/-- The first residue is reduced to its least nonnegative representative. -/
theorem select {a d r M : ℕ} (unit : Nat.Coprime d M) (positive : 0<M) (small : r<M) :
    ∃ i<M, ∃ c, a+d*i=r+M*c := by
  obtain ⟨i,c,eq⟩ := hit (a:=a) unit positive small
  have compatible : (a+d*(i%M))%M=(a+d*i)%M := by
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small] at compatible
  refine ⟨i%M,Nat.mod_lt _ positive,(a+d*(i%M))/M,?_⟩
  have e := Nat.mod_add_div (a+d*(i%M)) M
  rwa [compatible,eq_comm] at e

def ticks (bs : List Block) (last : Block) : ℕ :=
  bs.foldr (fun b t => t+b.clock) last.clock

theorem language (bs : List Block) (last : Block) (closing : Closes last)
    (legal : ∀ b∈bs, Returns b) (a d : ℕ) (unit : Nat.Coprime d 2) :
    ∃ i<2^(ticks bs last), ∀ k, let x := a+d*(i+2^(ticks bs last)*k)
       shortcutStep^[ticks bs last] x=shortcutStep^[ticks bs last] (hi x) := by
  induction bs generalizing a d with
  | nil =>
    obtain ⟨i,bound,c,eq⟩ := select (a:=a) (unit.pow_right last.clock) (Nat.two_pow_pos _) closing.1
    refine ⟨i,bound,fun k => ?_⟩
    have addr : a+d*(i+width last*k)=start last (c+d*k) := by
      unfold start
      calc
        _ = (a+d*i)+width last*(d*k) := by ring
        _ = _ := by rw [eq];ring
    change shortcutStep^[last.clock] (a+d*(i+width last*k))=shortcutStep^[last.clock] (hi (a+d*(i+width last*k)))
    rw [addr]
    exact closing.2 _
  | cons b bs ih =>
    obtain ⟨small,odd,turn⟩ := legal b (List.mem_cons_self ..)
    obtain ⟨i,bound,c,eq⟩ := select (a:=a) (unit.pow_right b.clock) (Nat.two_pow_pos _) small
    obtain ⟨j,jbound,child⟩ := ih (fun x hx => legal x (List.mem_cons_of_mem _ hx))
      (b.first+b.slope*c) (b.slope*d) (Nat.Coprime.mul_left odd unit)
    let h := ticks bs last
    change i < width b at bound
    change j < 2^h at jbound
    have total : ticks (b::bs) last=h+b.clock := rfl
    refine ⟨i+width b*j,?_,fun k => ?_⟩
    · rw [total,pow_add,Nat.mul_comm (2^h)]
      calc
        _ < width b*(j+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt jbound)
    · let t := j+2^h*k
      have addr : a+d*(i+width b*j+2^(ticks (b::bs) last)*k)=start b (c+d*t) := by
        rw [total,pow_add]
        unfold start width
        calc
          _ = (a+d*i)+2^b.clock*(d*t) := by dsimp [t];ring
          _ = _ := by rw [eq];ring
      have target : stop b (c+d*t)=b.first+b.slope*c+(b.slope*d)*t := by unfold stop;ring
      dsimp only
      rw [addr,total]
      rcases turn (c+d*t) with ⟨lo,up⟩ | ⟨lo,up⟩
      · simp only [Function.iterate_add_apply shortcutStep h b.clock,lo,up,target]
        exact child k
      · simp only [Function.iterate_add_apply shortcutStep h b.clock,lo,up,target]
        exact (child k).symm

#print axioms return_of_test
#print axioms close_of_test
#print axioms select
#print axioms language
end CollatzConjecture.Row314ChargedWordLanguage
