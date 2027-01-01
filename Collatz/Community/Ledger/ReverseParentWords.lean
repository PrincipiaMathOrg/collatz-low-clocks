import Collatz.Community.Ledger.IndependentParentEndpoints

namespace CollatzConjecture.ReverseParentWords
open Function
open MixedNamedEvenHelper (a B)
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 10000

structure Word where
  phase : ℕ
  residue : ℕ
  seed : ℕ
  clock : ℕ
  stride : ℕ
  deriving DecidableEq

def words : List Word := [⟨5,130268,16063,16,1⟩,
  ⟨67,199523,24603,16,1⟩,
  ⟨229,140474,12991,14,3⟩,
  ⟨406,302312,37279,16,1⟩,
  ⟨472,317621,19583,15,1⟩,
  ⟨616,28937,3567,16,1⟩,
  ⟨688,416036,51303,16,1⟩,
  ⟨715,494768,45759,14,3⟩]

private theorem cases_word {w : Word} (hw : w∈words) : w=⟨5,130268,16063,16,1⟩ ∨ w=⟨67,199523,24603,16,1⟩ ∨ w=⟨229,140474,12991,14,3⟩ ∨ w=⟨406,302312,37279,16,1⟩ ∨ w=⟨472,317621,19583,15,1⟩ ∨ w=⟨616,28937,3567,16,1⟩ ∨ w=⟨688,416036,51303,16,1⟩ ∨ w=⟨715,494768,45759,14,3⟩ := by simpa [words] using hw

private theorem data {w : Word} (hw : w∈words) :
    0<w.seed ∧ w.seed≤65535 ∧ 2^w.clock*w.stride≤65536 ∧
    shortcutStep^[w.clock] w.seed=w.residue ∧ shortcutSlope w.clock w.seed*w.stride=531441 ∧
    (81*((2:ℕ)^(766+6*w.phase)%6561)+531441-61)%531441=w.residue := by
  rcases cases_word hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def point (w : Word) (x : ℕ) := w.seed+2^w.clock*(w.stride*(x/531441))

def option (w : Word) (x : ℕ) := if x%531441=w.residue then point w x else x

theorem return_of_hit {w : Word} (hw : w∈words) {x : ℕ} (hit : x%531441=w.residue) :
    0<point w x ∧ shortcutStep^[w.clock] (point w x)=x := by
  obtain ⟨pos,_,_,base,slope,_⟩:=data hw
  constructor
  · unfold point;omega
  unfold point;rw [shortcutIterate_add_pow,base,←Nat.mul_assoc,slope,←hit]
  omega

def best : List Word→ℕ→ℕ
  | [],x => x
  | w::ws,x => min (option w x) (best ws x)

theorem achieves (x : ℕ) (pos : 0<x) :
    0<best words x ∧ ∃ j,shortcutStep^[j] (best words x)=x := by
  suffices ∀ ws : List Word, ws⊆words → 0<best ws x ∧ ∃ j,shortcutStep^[j] (best ws x)=x by
    exact this words (by intro u hu;exact hu)
  intro ws
  induction ws with
  | nil => intro _;exact ⟨pos,0,rfl⟩
  | cons w ws ih =>
    intro sub
    have tail:=ih (fun _ hu => sub (List.mem_cons_of_mem _ hu))
    by_cases chosen : option w x≤best ws x
    · simp only [best,min_eq_left chosen]
      unfold option
      split
      · next hit =>
        obtain ⟨p,r⟩:=return_of_hit (sub (by simp)) hit
        exact ⟨p,w.clock,r⟩
      · exact ⟨pos,0,rfl⟩
    · simpa only [best,min_eq_right (Nat.le_of_not_ge chosen)] using tail

theorem best_le {ws : List Word} {w : Word} (mem : w∈ws) (x : ℕ) : best ws x ≤ option w x := by
  induction ws with
  | nil => simp at mem
  | cons a tail ih =>
    rcases List.mem_cons.mp mem with rfl|hm
    · apply min_le_left
    exact (min_le_right ..).trans (ih hm)

private theorem upper (t : ℕ) : shortcutStep^[4] (9*B t-1)=81*2^(766+6*t)-61 := by
  let u:=(2:ℕ)^(766+6*t)
  have pu : 0<u := Nat.two_pow_pos _
  have e : (2:ℕ)^(a t)=16*u := by
    rw [show a t=4+(766+6*t) by unfold a;omega,pow_add];rfl
  have u8 : 8≤u := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤766+6*t)
  have f : 9*B t-1=3+2^4*(9*u-7) := by unfold B;omega
  rw [f,shortcutIterate_add_pow,show shortcutStep^[4] 3=2 by decide,show shortcutSlope 4 3=9 by decide]
  change 2+9*(9*u-7)=81*u-61
  omega

theorem phase_hit {w : Word} (hw : w∈words) {t : ℕ} (phase : t%729=w.phase) :
    (shortcutStep^[4] (9*B t-1))%531441=w.residue := by
  have ff : t=w.phase+729*(t/729) := by omega
  have power : (2:ℕ)^(766+6*t) ≡ 2^(766+6*w.phase) [MOD 6561] := by
    rw [show 766+6*t=(766+6*w.phase)+4374*(t/729) by omega,pow_add,pow_mul]
    have per : (2:ℕ)^4374 ≡ 1 [MOD 6561] := by decide +kernel
    simpa using (per.pow (t/729)).mul_left (2^(766+6*w.phase))
  have rem : (2:ℕ)^(766+6*t)%6561=2^(766+6*w.phase)%6561 := power
  have p:=Nat.two_pow_pos (766+6*t)
  have value:= (data hw).2.2.2.2.2
  rw [upper]
  omega

theorem cheap {w : Word} (hw : w∈words) {t : ℕ} (phase : t%729=w.phase) :
    8*best words (shortcutStep^[4] (9*B t-1)) < 5*B t := by
  let x:=shortcutStep^[4] (9*B t-1)
  have bound:=best_le hw x
  have hit : x%531441=w.residue:=phase_hit hw phase
  rw [option,ite_eq_left hit] at bound
  obtain ⟨_,seed,coef,_⟩:=data hw
  have mul:=Nat.mul_le_mul_right (x/531441) coef
  unfold point at bound
  rw [←Nat.mul_assoc] at bound
  have exp : (2:ℕ)^(a t)=16*2^(766+6*t) := by
    rw [show a t=4+(766+6*t) by unfold a;omega,pow_add];rfl
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 30≤766+6*t by omega)
  have sizes : x=81*2^(766+6*t)-61 := upper t
  change 8*best words x < 5*(2^(a t)-12)
  omega

theorem primary (s : ℕ) :
    let t:=5+729*s
    let x:=shortcutStep^[4] (9*B t-1)
    x%531441=130268 ∧ shortcutStep^[16] (16063+65536*(x/531441))=x ∧
      8*(16063+65536*(x/531441))<5*B t := by
  dsimp only
  let w : Word := ⟨5,130268,16063,16,1⟩
  have mem : w∈words := by decide +kernel
  have t : (5+729*s)%729=w.phase := by dsimp [w];omega
  have eq:=phase_hit mem t
  have ret:=(return_of_hit mem eq).2
  have h:=upper (5+729*s)
  have exp : (2:ℕ)^(a (5+729*s))=16*2^(766+6*(5+729*s)) := by
    rw [show a (5+729*s)=4+(766+6*(5+729*s)) by unfold a;omega,pow_add];rfl
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 30≤766+6*(5+729*s) by omega)
  refine ⟨eq,?_,?_⟩
  · simpa [point,w] using ret
  · unfold B at *
    omega

#print axioms return_of_hit
#print axioms achieves
#print axioms cheap
#print axioms primary
end CollatzConjecture.ReverseParentWords
